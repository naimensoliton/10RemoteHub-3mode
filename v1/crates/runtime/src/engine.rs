//! Central desktop runtime orchestrator connecting `InputSource` -> Gestures/Holds/Overlays/Voice -> `PlatformBackend`.

use crate::overlays::{HudSnapshot, OverlayEffect, OverlayManager};
use crate::platform::{ChatFocusConfig, LearnTarget, PlatformBackend, WindowOp};
use crate::voice_session::{VoiceEvent, VoiceSession};
use remotehub_core::diagnostics::{CollectorStage, DiagnosticEvent, DiagnosticRing};
use remotehub_core::gestures::{
    DEFAULT_HOLD_TIMEOUT_MS, GestureEvent, HoldTracker, KeyGesture, REPEAT_INITIAL_DELAY_MS,
};
use remotehub_core::model::{
    Action, AppLayer, Button, HoldMode, MacroStep, MicSource, MouseAction, MouseMoveSpec, Profile,
    RECEIVER_0416_VOICE_TRIGGER, RawKeyPacket, RecordMode, Remote, RemoteLibrary, effective_button,
};
use remotehub_core::nine_key::PinyinDictionary;
use remotehub_core::protocols::{
    RECEIVER_0416_0601, RECEIVER_0416_0602, VoiceProtocolId, is_usb_0416_receiver,
};

fn is_usb_0416_source_id(sid: &str) -> bool {
    matches!(sid, "usb:0416:0602" | "usb:0416:0601")
}
use remotehub_core::source::{ChannelHealth, HealthCode, SourceEvent, SourceStatus, TransportKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::path::PathBuf;
use std::sync::Arc;

fn learned_key_default_down() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum UiNotification {
    Toast {
        message: String,
        is_error: bool,
    },
    HudChanged(HudSnapshot),
    StatusChanged(SourceStatus),
    LearnedKey {
        trigger: String,
        /// Press (`true`) or release (`false`). Releases let the add dialog's 「试按一次」
        /// tell a complete press/release pair from down-only or missing-release keys.
        #[serde(default = "learned_key_default_down")]
        down: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        raw_packet: Option<RawKeyPacket>,
    },
    KeyPressed {
        button_id: String,
        button_name: String,
        down: bool,
        configured: bool,
        layer_name: Option<String>,
    },
    LibraryChanged,
    /// A remote on the computer's own Bluetooth sent keys the OS dropped (seen below its HID
    /// stack): the add dialog offers the 补键组件 or the dongle.
    KeysDropped {
        vendor: u16,
        product: u16,
    },
    VoiceActive {
        active: bool,
    },
    VoiceLevel {
        level: u8,
    },
    /// Battery level of a saved remote (`None` once its link is gone).
    Battery {
        remote_id: String,
        percent: Option<u8>,
    },
}

/// At or below this a remote's battery counts as low: one reminder per connection.
pub const LOW_BATTERY_PERCENT: u8 = 20;

const REPEAT_INTERVAL_MS: u64 = 80;
/// 「按住不放」: a real keyboard starts auto-repeating a held key after about half a second.
const HELD_KEY_REPEAT_DELAY_MS: u64 = 500;
const HELD_KEY_REPEAT_INTERVAL_MS: u64 = 40;
/// How long a receiver-opened USB voice stream waits for the voice key's HID press.
const UNCLAIMED_USB_STREAM_MS: u64 = 1_500;
/// A receiver voice key press this soon after the receiver reported a release is a bounce or a
/// repeat of the same press (`XFDA400_B`), not a new press.
const RECEIVER_VOICE_KEY_BOUNCE_MS: u64 = 600;
/// The HID code of a press the receiver already reported arrives within this time.
const RECEIVER_VOICE_KEY_PAIR_MS: u64 = 1_000;
/// Held this long with no remote audio, a 「按住说话」 press shows the 「按一下」 hint.
const RECEIVER_HOLD_HINT_MIN_MS: u64 = 800;
/// 「录一段给开发者」 stops taking lines after this long or this many lines.
const SIGNAL_RECORDING_MAX_MS: u64 = 120_000;
const SIGNAL_RECORDING_MAX_LINES: usize = 4_000;

/// Immediate micro-step (px) on each direction key press in Mouse Move Mode.
const MOUSE_MOVE_TAP_PX: i32 = 8;
/// Grace delay (ms) after key-down before continuous accelerated movement starts.
const MOUSE_MOVE_HOLD_DELAY_MS: u64 = 120;
/// Duration (ms) over which continuous movement ramps from min to max speed.
const MOUSE_MOVE_RAMP_MS: f64 = 1_100.0;
/// Initial continuous speed (px/s) right after the hold grace delay.
const MOUSE_MOVE_MIN_SPEED: f64 = 180.0;
/// Peak continuous speed (px/s) at full acceleration.
const MOUSE_MOVE_MAX_SPEED: f64 = 1_400.0;
/// Safety ceiling (ms) in case a remote key-up packet is dropped while moving.
const MOUSE_MOVE_MAX_HOLD_MS: u64 = 30_000;

#[derive(Debug, Clone)]
struct MouseMoveState {
    opener_id: String,
    opener_closes_on_tap: bool,
    up_id: String,
    down_id: String,
    left_id: String,
    right_id: String,
    ok_id: String,
    back_id: Option<String>,
    opener_label: String,
    ok_label: String,
    back_label: String,
    dir_up: bool,
    dir_down: bool,
    dir_left: bool,
    dir_right: bool,
    left_held: bool,
    move_started_ms: u64,
    last_step_ms: u64,
    rem_x: f64,
    rem_y: f64,
}

impl MouseMoveState {
    fn any_direction_held(&self) -> bool {
        self.dir_up || self.dir_down || self.dir_left || self.dir_right
    }

    fn active_dir_label(&self) -> String {
        let mut parts = Vec::with_capacity(2);
        if self.dir_up && !self.dir_down {
            parts.push("up");
        } else if self.dir_down && !self.dir_up {
            parts.push("down");
        }
        if self.dir_left && !self.dir_right {
            parts.push("left");
        } else if self.dir_right && !self.dir_left {
            parts.push("right");
        }
        parts.join("_")
    }

    fn to_hud_snapshot(&self) -> HudSnapshot {
        HudSnapshot::MouseMove {
            active_dir: self.active_dir_label(),
            left_held: self.left_held,
            opener_label: self.opener_label.clone(),
            ok_label: self.ok_label.clone(),
            back_label: self.back_label.clone(),
        }
    }
}

const KNOWN_CHAT_APPS: &[&str] = &[
    "com.tencent.xinwechat",
    "com.electron.lark",
    "com.alibaba.dingtalkmac",
    "com.tencent.qq",
    "com.tinyspeck.slackmacgap",
    "com.hnc.discord",
    "ru.keepcoder.telegram",
    "com.apple.mobilesms",
    "exe:wechat.exe",
    "exe:weixin.exe",
    "exe:feishu.exe",
    "exe:lark.exe",
    "exe:dingtalk.exe",
    "exe:qq.exe",
    "exe:tim.exe",
    "exe:slack.exe",
    "exe:discord.exe",
    "exe:telegram.exe",
    "exe:wxwork.exe",
];

/// Match Windows `exe:` app IDs across Electron / auto-updating launcher vs window-process
/// naming (`exe:workbuddy.exe` <-> `exe:workbuddy-app.exe`) and known WeChat renames
/// (`exe:wechat.exe` <-> `exe:weixin.exe`), used only as a fallback when no exact app ID matches.
pub fn exe_app_id_alias_matches(configured: &str, live_fg: &str) -> bool {
    let parse_exe = |raw: &str| -> Option<String> {
        let trimmed = raw.trim();
        if trimmed.len() < 8 || !trimmed[..4].eq_ignore_ascii_case("exe:") {
            return None;
        }
        let name = trimmed[4..].trim().to_ascii_lowercase();
        (name.ends_with(".exe") && name.len() > 4).then_some(name)
    };
    let (Some(a), Some(b)) = (parse_exe(configured), parse_exe(live_fg)) else {
        return false;
    };
    if a == b {
        return true;
    }
    if matches!(
        (a.as_str(), b.as_str()),
        ("wechat.exe", "weixin.exe") | ("weixin.exe", "wechat.exe")
    ) {
        return true;
    }
    fn strip_app(name: &str) -> Option<&str> {
        let stem = name.strip_suffix(".exe")?;
        let base = stem.strip_suffix("-app").unwrap_or(stem);
        if base.is_empty()
            || matches!(
                base,
                "app"
                    | "helper"
                    | "launcher"
                    | "update"
                    | "updater"
                    | "setup"
                    | "electron"
                    | "chrome"
                    | "runtime"
                    | "service"
                    | "client"
                    | "desktop"
                    | "main"
            )
        {
            return None;
        }
        Some(base)
    }
    (a.ends_with("-app.exe") || b.ends_with("-app.exe"))
        && strip_app(&a).zip(strip_app(&b)).is_some_and(|(x, y)| x == y)
}

pub fn is_known_chat_app(app_id: &str) -> bool {
    let low = app_id.trim().to_ascii_lowercase();
    KNOWN_CHAT_APPS.iter().any(|&c| c == low)
}

#[derive(Debug, Clone)]
struct RepeatState {
    owner_id: String,
    action: Action,
    next_fire_ms: u64,
    expires_at_ms: u64,
}

/// Auto-repeat for a key held down by 「按住不放」; it stops once `mod_holds` no longer owns it.
#[derive(Debug, Clone)]
struct HeldKeyRepeat {
    owner_id: String,
    keys: Vec<String>,
    next_fire_ms: u64,
}

/// The keys 「按住不放」 keeps pressed: the tap shortcut, when no double-tap competes for the press.
fn hold_single_keys(btn: &Button) -> Option<&Vec<String>> {
    if !matches!(btn.long_action, Action::HoldSingle) || !btn.double_action.is_none() {
        return None;
    }
    match &btn.action {
        Action::Shortcut { keys } if !keys.is_empty() => Some(keys),
        _ => None,
    }
}

#[derive(Debug, Clone)]
struct PendingMacro {
    owner_id: String,
    remaining: VecDeque<MacroStep>,
    next_step_at_ms: u64,
}

/// Default auto-repeatable single actions when no double/long gesture is assigned
/// (directional keys, page up/down, scroll, volume, backspace/delete).
pub fn is_repeatable_action(action: &Action) -> bool {
    match action {
        Action::Common { target } => matches!(
            target.as_str(),
            "scroll_up" | "scroll_down" | "page_up" | "page_down" | "volume_up" | "volume_down"
        ),
        Action::Shortcut { keys } => {
            let main: Vec<&str> = keys
                .iter()
                .map(String::as_str)
                .filter(|k| !remotehub_core::model::MODIFIERS.contains(k))
                .collect();
            main.len() == 1
                && matches!(
                    main[0],
                    "up" | "down" | "left" | "right" | "pageup" | "pagedown" | "backspace" | "delete"
                )
        }
        _ => false,
    }
}

/// Common operations that stay harmless when fired over and over: they step through something
/// (scroll, pages, volume, tracks, tabs, windows, desktops) or undo. Locking the screen,
/// screenshots, launching tools, toggles and switchers are left out. Mirrors
/// `REPEATABLE_COMMON` in the desktop app's `presentation.ts`.
pub const REPEATABLE_COMMON: [&str; 17] = [
    "scroll_up",
    "scroll_down",
    "page_up",
    "page_down",
    "volume_up",
    "volume_down",
    "previous_track",
    "next_track",
    "next_tab",
    "previous_tab",
    "next_window",
    "previous_window",
    "space_left",
    "space_right",
    "win_desktop_left",
    "win_desktop_right",
    "undo",
];

/// Actions eligible for explicit user-configured `Action::RepeatSingle` on long-press.
/// Excludes stateful overlays, modifier holds, mouse buttons, macros, window/app quits and
/// common operations outside [`REPEATABLE_COMMON`].
pub fn can_repeat_single_action(action: &Action) -> bool {
    match action {
        Action::Shortcut { .. }
        | Action::Text { .. }
        | Action::UiElement { .. }
        | Action::AppMenu { .. }
        | Action::MacShortcut { .. } => true,
        Action::Common { target } => REPEATABLE_COMMON.contains(&target.as_str()),
        _ => false,
    }
}

const GOOGLE_REMOTE_PAIR: (u16, u16) = (0x18D1, 0x9450);

/// Common system-level HID usages (Consumer media/dictation/search/home/back/lock + navigation/
/// editing keyboard keys) suppressed strictly on the targeted remote `(VID, PID)` during learn
/// mode so pressing keys to enroll a remote never changes volume, plays media, opens Spotlight /
/// macOS Dictation (`hid:12:207`), or locks the screen — while leaving the PC keyboard untouched.
const LEARN_MODE_SYSTEM_HID_TRIGGERS: [&str; 38] = [
    // Consumer Control (Page 12)
    "hid:12:65",  // Menu Pick
    "hid:12:66",  // Menu Up
    "hid:12:67",  // Menu Down
    "hid:12:68",  // Menu Left
    "hid:12:69",  // Menu Right
    "hid:12:119",
    "hid:12:120",
    "hid:12:121",
    "hid:12:137",
    "hid:12:181", // Next Track
    "hid:12:182", // Previous Track
    "hid:12:183", // Stop
    "hid:12:205", // Play / Pause
    "hid:12:207", // Voice Command (macOS Dictation prompt!)
    "hid:12:226", // Mute
    "hid:12:233", // Volume Up
    "hid:12:234", // Volume Down
    "hid:12:414", // AL Terminal Lock / Screensaver
    "hid:12:545", // AC Search
    "hid:12:547", // AC Home
    "hid:12:548", // AC Back
    "hid:12:549", // AC Forward
    "hid:12:550", // AC Stop
    "hid:12:551", // AC Refresh
    // Keyboard (Page 7) — navigation / confirm / delete that disturb modal enrollment UI
    "hid:7:40",  // Enter
    "hid:7:41",  // Esc
    "hid:7:42",  // Backspace
    "hid:7:43",  // Tab
    "hid:7:44",  // Space
    "hid:7:74",  // Home
    "hid:7:75",  // Page Up
    "hid:7:76",  // Delete Forward
    "hid:7:77",  // End
    "hid:7:78",  // Page Down
    "hid:7:79",  // Right
    "hid:7:80",  // Left
    "hid:7:81",  // Down
    "hid:7:82",  // Up
];

/// 「录一段给开发者」: every hardware event in a short window and what the engine made of it.
#[derive(Debug, Default)]
struct SignalRecording {
    started_ms: u64,
    lines: Vec<String>,
    /// Audio frames since the last line, written as one summary line.
    pcm_frames: u32,
    pcm_bytes: usize,
}

impl SignalRecording {
    fn push(&mut self, now_ms: u64, text: &str) {
        if self.pcm_frames > 0 {
            let line = format!("{:>7} ms  audio frames={} bytes={}", now_ms.saturating_sub(self.started_ms), self.pcm_frames, self.pcm_bytes);
            self.pcm_frames = 0;
            self.pcm_bytes = 0;
            self.lines.push(line);
        }
        if self.lines.len() < SIGNAL_RECORDING_MAX_LINES {
            self.lines.push(format!("{:>7} ms  {text}", now_ms.saturating_sub(self.started_ms)));
        }
    }

    fn open(&self, now_ms: u64) -> bool {
        now_ms.saturating_sub(self.started_ms) <= SIGNAL_RECORDING_MAX_MS && self.lines.len() < SIGNAL_RECORDING_MAX_LINES
    }
}

/// One line for an incoming hardware event (`None` for audio, which is only counted).
fn describe_source_event(source_id: Option<&str>, event: &SourceEvent) -> Option<String> {
    let src = source_id.unwrap_or("os");
    let ud = |down: bool| if down { "down" } else { "up" };
    let text = match event {
        SourceEvent::Key { trigger, down, raw_packet } => {
            let mut t = format!("{src} key {trigger} {}", ud(*down));
            if let Some(p) = raw_packet {
                let hex = if *down { &p.press_hex } else { &p.release_hex };
                t.push_str(&format!(" via={} {:04x}:{:04x}", p.transport, p.vendor, p.product));
                if let Some(i) = p.interface {
                    t.push_str(&format!(" if={i}"));
                }
                if !hex.is_empty() {
                    t.push_str(&format!(" hex={hex}"));
                }
            }
            t
        }
        SourceEvent::ReceiverVoiceKey { down } => format!("{src} receiver voice key {}", ud(*down)),
        SourceEvent::VoiceStart => format!("{src} voice stream start"),
        SourceEvent::VoicePcm16k(_) => return None,
        SourceEvent::VoiceDropped(n) => format!("{src} voice dropped {n}"),
        SourceEvent::VoiceEnd => format!("{src} voice stream end"),
        SourceEvent::StatusChanged(st) => {
            format!("{src} status {} keys={:?} voice={:?}", st.source_id, st.keys, st.voice)
        }
        SourceEvent::Battery(p) => format!("{src} battery {p}%"),
        SourceEvent::CollectorDiagnostic { stage, interface, errno } => {
            format!("{src} collector {stage:?} interface={interface:?} errno={errno:?}")
        }
        SourceEvent::CancelKeys(t) => format!("{src} cancel keys {t:?}"),
        SourceEvent::Disconnected => format!("{src} disconnected"),
    };
    Some(text)
}

/// See `RuntimeEngine::receiver_voice_key`.
#[derive(Debug, Default)]
struct ReceiverVoiceKeyMerge {
    down: bool,
    pressed_at_ms: u64,
    /// The press came from the receiver's own report, not the HID code.
    pressed_by_receiver: bool,
    /// The receiver's report is being handled as the voice key (already merged).
    forwarding: bool,
    /// Last release the receiver itself reported, for `RECEIVER_VOICE_KEY_BOUNCE_MS`.
    receiver_up_at_ms: Option<u64>,
    hold_hint_shown: bool,
}

pub struct RuntimeEngine {
    pub config_dir: PathBuf,
    pub library: RemoteLibrary,
    /// Dedicated chat-input auto-focus whitelist & per-app manual locator preferences (`chat-focus.json`).
    pub chat_focus: ChatFocusConfig,
    /// Non-empty when an existing `chat-focus.json` failed to read or parse on startup.
    /// Prevents edits from overwriting the user's unreadable file before explicit recovery!
    pub chat_focus_load_error: Option<String>,
    /// Non-empty when an existing `remotes.json` failed to read/parse/validate on startup.
    /// Prevents any subsequent save from silently overwriting the user's real file!
    pub load_error: Option<String>,
    pub status: SourceStatus,
    pub diagnostics: DiagnosticRing,
    pub foreground_app: Option<String>,
    pub learn_mode: bool,
    learn_target: Option<LearnTarget>,
    pub paused: bool,
    source_statuses: HashMap<String, SourceStatus>,
    gestures: HashMap<String, KeyGesture>,
    mod_holds: HoldTracker<Vec<String>>,
    /// Tracks owners currently holding a non-latched `HoldMode::Hold` modifier so physical key-up
    /// ALWAYS releases them even across app-layer switches or open HUD overlays (without releasing `Latch`).
    mod_hold_release_on_up: BTreeSet<String>,
    mouse_holds: HoldTracker<MouseAction>,
    active_repeat: Option<RepeatState>,
    held_key_repeat: Option<HeldKeyRepeat>,
    pending_macro: Option<PendingMacro>,
    voice: VoiceSession,
    voice_generation: u64,
    pending_collector_voice_stop: bool,
    active_voice_trigger: Option<String>,
    /// A USB `0416:0602` stream the receiver opened on its own before the voice key's HID press
    /// reached us: `(deadline_ms, source)`. Claimed by that press within the window, closed after.
    unclaimed_usb_stream: Option<(u64, Option<String>)>,
    /// The `0416:0602` voice key as one press: the receiver's own report and `hid:7:62`, whichever
    /// comes first, and the release likewise.
    receiver_voice_key: ReceiverVoiceKeyMerge,
    signal_recording: Option<SignalRecording>,
    disk_fingerprint: Option<String>,
    chat_focus_disk_fingerprint: Option<String>,
    voice_frames_sent: u32,
    voice_last_pcm_ms: Option<u64>,
    voice_gaps: u32,
    voice_decode_drops: u32,
    voice_output_drops: u32,
    overlays: OverlayManager,
    mouse_move: Option<MouseMoveState>,
    app_switcher_holding_mod: Option<Vec<String>>,
    app_switcher_seen_open: bool,
    suppressed_devices: BTreeSet<(u16, u16)>,
    /// Battery per source: (remote id, percent).
    batteries: HashMap<String, (String, u8)>,
    /// Remotes already reminded of a low battery during this connection.
    battery_low_warned: BTreeSet<String>,
}

fn parse_chat_focus_result(raw_opt: Option<String>, read_err: Option<String>) -> (ChatFocusConfig, Option<String>) {
    if let Some(err) = read_err {
        return (
            ChatFocusConfig {
                enabled: false,
                voice_auto_focus: false,
                apps: BTreeMap::new(),
            },
            Some(format!(
                "无法读取 chat-focus.json（已保护原文件未被覆盖）：{err}"
            )),
        );
    }
    match raw_opt {
        Some(raw) => match crate::platform::parse_persisted_chat_focus_json(&raw) {
            Ok(cfg) => (cfg, None),
            Err(err) => (
                ChatFocusConfig {
                    enabled: false,
                    voice_auto_focus: false,
                    apps: BTreeMap::new(),
                },
                Some(format!(
                    "读取 chat-focus.json 失败（已保护原文件未被覆盖）：{err}"
                )),
            ),
        },
        None => (ChatFocusConfig::default(), None),
    }
}

fn load_chat_focus_from_dir(
    config_dir: &std::path::Path,
) -> (ChatFocusConfig, Option<String>, Option<String>) {
    match remotehub_core::model::load_chat_focus_raw_with_fingerprint(config_dir) {
        Ok((raw_opt, fp)) => {
            let (cfg, err) = parse_chat_focus_result(raw_opt, None);
            (cfg, err, Some(fp))
        }
        Err(err) => {
            let (cfg, err) = parse_chat_focus_result(None, Some(err.to_string()));
            (cfg, err, None)
        }
    }
}

impl RuntimeEngine {
    pub fn new(config_dir: PathBuf, dict: Option<Arc<PinyinDictionary>>) -> Self {
        let ((lib_res, cf_res), disk_fingerprint, chat_focus_disk_fingerprint) =
            remotehub_core::model::load_library_and_chat_focus_with_fingerprints(&config_dir);
        let (library, load_error) = match lib_res {
            Ok((lib, _)) => (lib, None),
            Err(err) => (
                RemoteLibrary::default(),
                Some(format!(
                    "读取现有配置文件失败（已保护原文件未被覆盖）：{err}"
                )),
            ),
        };
        let (chat_focus, chat_focus_load_error) = match cf_res {
            Ok(raw_opt) => parse_chat_focus_result(raw_opt, None),
            Err(err) => parse_chat_focus_result(None, Some(err.to_string())),
        };
        Self {
            config_dir,
            library,
            chat_focus,
            chat_focus_load_error,
            load_error,
            status: SourceStatus {
                source_id: "waiting".to_string(),
                transport: TransportKind::OsHid,
                keys: ChannelHealth::Unavailable {
                    code: HealthCode::WaitingForDevice,
                    hint: "等待遥控器接入，请插入接收器或连接蓝牙后点「重新检测」。".to_string(),
                },
                voice: ChannelHealth::NotApplicable,
                exclusive_keys: false,
            },
            diagnostics: DiagnosticRing::new(128),
            foreground_app: None,
            learn_mode: false,
            learn_target: None,
            paused: false,
            source_statuses: HashMap::new(),
            gestures: HashMap::new(),
            mod_holds: HoldTracker::new(),
            mod_hold_release_on_up: BTreeSet::new(),
            mouse_holds: HoldTracker::new(),
            active_repeat: None,
            held_key_repeat: None,
            pending_macro: None,
            voice: VoiceSession::new(),
            voice_generation: 0,
            pending_collector_voice_stop: false,
            active_voice_trigger: None,
            unclaimed_usb_stream: None,
            receiver_voice_key: ReceiverVoiceKeyMerge::default(),
            signal_recording: None,
            disk_fingerprint,
            chat_focus_disk_fingerprint,
            voice_frames_sent: 0,
            voice_last_pcm_ms: None,
            voice_gaps: 0,
            voice_decode_drops: 0,
            voice_output_drops: 0,
            overlays: OverlayManager::new(dict),
            mouse_move: None,
            app_switcher_holding_mod: None,
            app_switcher_seen_open: false,
            suppressed_devices: BTreeSet::new(),
            batteries: HashMap::new(),
            battery_low_warned: BTreeSet::new(),
        }
    }

    pub fn voice_generation(&self) -> u64 {
        self.voice_generation
    }

    pub fn disk_fingerprint(&self) -> Option<&str> {
        self.disk_fingerprint.as_deref()
    }

    pub fn chat_focus_disk_fingerprint(&self) -> Option<&str> {
        self.chat_focus_disk_fingerprint.as_deref()
    }

    /// Returns `true` (and clears the flag) if a prior `set_library`, `apply_committed_state`,
    /// or `release_all` cancelled a pending OR active remote voice session and requires collectors
    /// to receive `set_voice_active(false)` (R5-09).
    pub fn take_pending_collector_voice_stop(&mut self) -> bool {
        let was = self.pending_collector_voice_stop;
        self.pending_collector_voice_stop = false;
        was
    }

    pub fn reload_chat_focus_from_disk(&mut self) -> Result<(), String> {
        let (cfg, err, fp) = load_chat_focus_from_dir(&self.config_dir);
        self.chat_focus_load_error = err.clone();
        match err {
            Some(e) => {
                // Keep the previous valid whitelist/settings intact instead of widening auto-focus!
                Err(e)
            }
            None => {
                self.chat_focus = cfg;
                self.chat_focus_disk_fingerprint = fp;
                Ok(())
            }
        }
    }

    /// Apply an already disk-committed library (and optional chat_focus) along with BOTH file
    /// fingerprints without mutating disk. Used after transactional backup restore & IPC reload (R8-03).
    pub fn apply_committed_state_with_fingerprints(
        &mut self,
        lib: RemoteLibrary,
        chat_focus: Option<ChatFocusConfig>,
        new_lib_fingerprint: Option<String>,
        new_cf_fingerprint: Option<String>,
        platform: &dyn PlatformBackend,
    ) -> Vec<UiNotification> {
        let mut notes = Vec::new();
        self.release_all(platform, &mut notes);
        self.library = lib;
        self.load_error = None;
        self.disk_fingerprint = new_lib_fingerprint
            .or_else(|| remotehub_core::model::remotes_file_fingerprint_unlocked(&self.config_dir).ok());
        if let Some(cf) = chat_focus {
            self.chat_focus = cf;
            self.chat_focus_load_error = None;
            self.chat_focus_disk_fingerprint = new_cf_fingerprint
                .or_else(|| remotehub_core::model::chat_focus_file_fingerprint_unlocked(&self.config_dir).ok());
        } else if new_cf_fingerprint.is_some() {
            self.chat_focus_disk_fingerprint = new_cf_fingerprint;
        }
        self.sync_suppression(platform);
        let combined = self.recompute_status(platform);
        if self.status != combined {
            self.status = combined.clone();
            notes.push(UiNotification::StatusChanged(combined));
        }
        notes.push(UiNotification::LibraryChanged);
        notes
    }

    /// Re-evaluate current source/mic readiness (e.g. on startup or when user clicks Re-detect).
    pub fn refresh_status(&mut self, platform: &dyn PlatformBackend) -> Vec<UiNotification> {
        let mut notes = Vec::new();
        let combined = self.recompute_status(platform);
        if self.status != combined {
            self.status = combined.clone();
            notes.push(UiNotification::StatusChanged(combined));
        }
        notes
    }

    /// Apply an already disk-committed library (and optional chat_focus) to in-memory runtime state
    /// without mutating disk or merging prior settings. Used after transactional backup restore.
    pub fn apply_committed_state_with_fingerprint(
        &mut self,
        lib: RemoteLibrary,
        chat_focus: Option<ChatFocusConfig>,
        new_fingerprint: Option<String>,
        platform: &dyn PlatformBackend,
    ) -> Vec<UiNotification> {
        self.apply_committed_state_with_fingerprints(lib, chat_focus, new_fingerprint, None, platform)
    }

    pub fn apply_committed_state(
        &mut self,
        lib: RemoteLibrary,
        chat_focus: Option<ChatFocusConfig>,
        platform: &dyn PlatformBackend,
    ) -> Vec<UiNotification> {
        self.apply_committed_state_with_fingerprints(lib, chat_focus, None, None, platform)
    }

    pub fn save_chat_focus_config_checked(
        &mut self,
        cfg: ChatFocusConfig,
        expected_cf_revision: Option<&str>,
        platform_name: &str,
    ) -> Result<(Vec<UiNotification>, Option<String>), String> {
        if let Some(ref err) = self.chat_focus_load_error {
            return Err(format!(
                "{err}。为避免覆盖原文件，已阻止保存；请先备份或修复 chat-focus.json。"
            ));
        }
        if let (Some(want), Some(cur)) = (expected_cf_revision, self.chat_focus_disk_fingerprint.as_deref()) {
            if want != cur {
                return Err(
                    "聊天输入框配置已被其他操作或外部进程修改，请刷新后再保存以避免覆盖外部更改"
                        .to_string(),
                );
            }
        }
        crate::platform::validate_chat_focus_config(&cfg)?;
        let text = serde_json::to_string_pretty(&cfg)
            .map_err(|e| format!("序列化聊天输入框设置失败：{e}"))?;

        let mut notes = Vec::new();
        let needs_lib_sync = self.load_error.is_none()
            && self
                .library
                .active_remote()
                .is_some_and(|r| r.voice.auto_focus != cfg.voice_auto_focus);

        let expected_cf = expected_cf_revision.or(self.chat_focus_disk_fingerprint.as_deref());
        if needs_lib_sync {
            let mut next_lib = self.library.clone();
            if let Some(remote) = next_lib.active_remote_mut() {
                remote.voice.auto_focus = cfg.voice_auto_focus;
            }
            // Enforce optimistic concurrency check on BOTH `remotes.json` AND `chat-focus.json` (R7-01, R8-03)!
            let (new_lib_fp, new_cf_fp) =
                remotehub_core::model::commit_library_and_chat_focus_checked(
                    &self.config_dir,
                    &next_lib,
                    Some(platform_name),
                    Some(&text),
                    self.disk_fingerprint.as_deref(),
                    expected_cf,
                )
                .map_err(|e| format!("保存聊天输入框设置失败：{e}"))?;
            self.library = next_lib;
            self.disk_fingerprint = Some(new_lib_fp);
            self.chat_focus_disk_fingerprint = new_cf_fp;
            self.chat_focus = cfg;
            notes.push(UiNotification::LibraryChanged);
        } else {
            // Also verify `remotes.json` fingerprint on chat-only saves (when remotes.json is valid)
            // so an external CLI change to `voice.auto_focus` never leaves both files out of sync (R9-02)!
            let expected_lib = if self.load_error.is_none() {
                self.disk_fingerprint.as_deref()
            } else {
                None
            };
            let new_cf_fp = remotehub_core::model::commit_chat_focus_only_checked(
                &self.config_dir,
                &text,
                expected_cf,
                expected_lib,
            )
            .map_err(|e| format!("保存聊天输入框设置失败：{e}"))?;
            self.chat_focus_disk_fingerprint = Some(new_cf_fp);
            self.chat_focus = cfg;
        }
        Ok((notes, self.chat_focus_disk_fingerprint.clone()))
    }

    pub fn save_chat_focus_config(
        &mut self,
        cfg: ChatFocusConfig,
        platform_name: &str,
    ) -> Result<Vec<UiNotification>, String> {
        Ok(self.save_chat_focus_config_checked(cfg, None, platform_name)?.0)
    }

    /// Back up an unreadable `remotes.json` into `backups/remotes-corrupt-<ts>.json` and clear
    /// the write-protection lock so the user can consciously recover or import a backup.
    pub fn backup_and_clear_load_error(&mut self) -> Result<Option<PathBuf>, String> {
        let primary = self.config_dir.join("remotes.json");
        let mut backed_up = None;
        if primary.exists() {
            let backups = self.config_dir.join("backups");
            std::fs::create_dir_all(&backups).map_err(|e| format!("无法创建备份目录：{e}"))?;
            let ts = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0);
            let dst = backups.join(format!("remotes-corrupt-{ts}.json"));
            std::fs::copy(&primary, &dst).map_err(|e| format!("备份原配置失败：{e}"))?;
            backed_up = Some(dst);
        }
        self.load_error = None;
        self.disk_fingerprint =
            remotehub_core::model::remotes_file_fingerprint_unlocked(&self.config_dir).ok();
        Ok(backed_up)
    }

    fn active_ble_address(&self) -> Option<String> {
        let remote = self.library.active_remote()?;
        for conn in &remote.connections {
            if conn.transport == remotehub_core::model::ConnectionTransport::Bluetooth {
                for unit in &conn.units {
                    let u = unit.trim();
                    if u.len() == 17 && u.chars().filter(|&c| c == ':').count() == 5 {
                        return Some(u.to_ascii_uppercase());
                    }
                }
            }
        }
        None
    }

    fn active_remote_uses_0416(&self) -> bool {
        self.library.active_remote().is_some_and(|remote| {
            remote.voice_protocol == Some(VoiceProtocolId::Usb04160602)
                || remote
                    .connections
                    .iter()
                    .any(remotehub_core::model::Connection::is_bundled_receiver)
        })
    }

    fn active_remote_uses_ble(&self) -> bool {
        self.library.active_remote().is_some_and(|remote| {
            matches!(
                remote.voice_protocol,
                Some(
                    VoiceProtocolId::Fiber0d
                        | VoiceProtocolId::AtvVoice
                        | VoiceProtocolId::HidMsbc
                        | VoiceProtocolId::ThreeModeSbc
                )
            ) || remote
                .connections
                .iter()
                .any(|c| c.transport == remotehub_core::model::ConnectionTransport::Bluetooth)
        })
    }

    fn source_relevant_to_active_remote(&self, st: &SourceStatus) -> bool {
        let Some(_remote) = self.library.active_remote() else {
            return true;
        };
        let uses_0416 = self.active_remote_uses_0416();
        let uses_ble_direct = self.active_remote_uses_ble();
        match st.transport {
            TransportKind::UsbDirect => uses_0416,
            TransportKind::BleDirect => {
                if !uses_ble_direct {
                    return false;
                }
                if let (Some(want), Some(peer)) =
                    (self.active_ble_address(), st.source_id.strip_prefix("ble:"))
                {
                    if peer != "dongle" && !peer.eq_ignore_ascii_case(&want) {
                        return false;
                    }
                }
                true
            }
            TransportKind::OsHid => true,
            _ => true,
        }
    }

    fn expected_voice_source_id(&self) -> Option<&'static str> {
        let remote = self.library.active_remote()?;
        match remote.voice_protocol {
            Some(VoiceProtocolId::Usb04160602) => Some("usb:0416:0602"),
            Some(VoiceProtocolId::Fiber0d | VoiceProtocolId::AtvVoice | VoiceProtocolId::HidMsbc | VoiceProtocolId::ThreeModeSbc) => Some("ble:dongle"),
            Some(VoiceProtocolId::UsbAudioMic) | None => None,
        }
    }

    /// Returns `(vendor, product)` when the remote uses a standard USB Audio Class (UAC)
    /// microphone (either explicitly configured as `UsbAudioMic` or auto-detected via an active
    /// system USB microphone sharing the remote's VID:PID).
    fn active_usb_audio_mic_pair(
        &self,
        remote: &Remote,
        platform: &dyn PlatformBackend,
    ) -> Option<(u16, u16)> {
        if let Some(vp) = remote.voice_protocol {
            if vp != VoiceProtocolId::UsbAudioMic {
                return None;
            }
            return remote
                .connections
                .iter()
                .find(|c| {
                    c.transport == remotehub_core::model::ConnectionTransport::Usb
                        && !is_usb_0416_receiver(c.vendor, c.product)
                        && (c.vendor != 0 || c.product != 0)
                })
                .map(|c| (c.vendor, c.product));
        }
        remote
            .connections
            .iter()
            .find(|c| {
                c.transport == remotehub_core::model::ConnectionTransport::Usb
                    && !is_usb_0416_receiver(c.vendor, c.product)
                    && (c.vendor != 0 || c.product != 0)
                    && platform.has_usb_audio_mic(c.vendor, c.product)
            })
            .map(|c| (c.vendor, c.product))
    }

    fn source_matches_voice(&self, source_id: Option<&str>) -> bool {
        let Some(sid) = source_id else {
            return true;
        };
        let Some(expected) = self.expected_voice_source_id() else {
            return false;
        };
        if expected == "usb:0416:0602" {
            return is_usb_0416_source_id(sid);
        }
        if expected == "ble:dongle" {
            if sid == "ble:dongle" {
                return true;
            }
            if let Some(peer) = sid.strip_prefix("ble:") {
                if let Some(want) = self.active_ble_address() {
                    return peer.eq_ignore_ascii_case(&want);
                }
                return true;
            }
        }
        false
    }

    fn source_matches_key(&self, source_id: Option<&str>) -> bool {
        let Some(sid) = source_id else {
            return true;
        };
        if self.library.active_remote().is_none() {
            return true;
        }
        if is_usb_0416_source_id(sid) {
            return self.active_remote_uses_0416();
        }
        if sid == "ble:dongle" || sid.starts_with("ble:") {
            if !self.active_remote_uses_ble() {
                return false;
            }
            if let (Some(want), Some(peer)) =
                (self.active_ble_address(), sid.strip_prefix("ble:"))
            {
                if peer != "dongle" && !peer.eq_ignore_ascii_case(&want) {
                    return false;
                }
            }
            return true;
        }
        true
    }

    fn voice_hardware_channel_ready(
        &self,
        remote: &Remote,
        platform: &dyn PlatformBackend,
    ) -> bool {
        if self.status.voice_ready() {
            return true;
        }
        let explicit_dev = remote.voice.output_device.trim();
        !explicit_dev.is_empty()
            && matches!(
                self.status.voice,
                ChannelHealth::Unavailable {
                    code: HealthCode::VirtualMicMissing,
                    ..
                }
            )
            && platform.is_audio_device_ready(Some(explicit_dev)).is_ok()
    }

    fn apply_usb_audio_mic_health(
        &self,
        status: &mut SourceStatus,
        platform: &dyn PlatformBackend,
    ) {
        let Some(remote) = self.library.active_remote() else {
            return;
        };
        if remote.voice_protocol != Some(VoiceProtocolId::UsbAudioMic) {
            return;
        }
        if !matches!(status.voice, ChannelHealth::NotApplicable) {
            return;
        }
        let mic_found = remote.connections.iter().any(|c| {
            c.transport == remotehub_core::model::ConnectionTransport::Usb
                && !is_usb_0416_receiver(c.vendor, c.product)
                && (c.vendor != 0 || c.product != 0)
                && platform.has_usb_audio_mic(c.vendor, c.product)
        });
        status.voice = if mic_found {
            ChannelHealth::Ready
        } else {
            ChannelHealth::Unavailable {
                code: HealthCode::WaitingForDevice,
                hint: "未检测到遥控器自带 USB 麦克风，请检查接收器是否插好后点「重新检测」。"
                    .to_string(),
            }
        };
    }

    fn recompute_status(&mut self, platform: &dyn PlatformBackend) -> SourceStatus {
        let mut status = self.recompute_source_pool_status();
        self.apply_usb_audio_mic_health(&mut status, platform);
        status
    }

    fn recompute_source_pool_status(&self) -> SourceStatus {
        let pool: Vec<&SourceStatus> = self
            .source_statuses
            .values()
            .filter(|st| self.source_relevant_to_active_remote(st))
            .collect();

        // V0.3.2 parity (`test_issue_fixes_032.py:97`): if 0416:0602's exclusive key interface
        // (MI_04) is taken over / inactive and unclaimed, NEVER let shared OS HID / Raw Input
        // mask it with a fake green `keys=Ready`! Preserve the truthful MI_04 unavailable state
        // while keeping voice health decoupled.
        let mi04_unclaimed = self.active_remote_uses_0416()
            && pool.iter().any(|st| {
                is_usb_0416_source_id(&st.source_id)
                    && matches!(
                        st.keys,
                        ChannelHealth::Unavailable {
                            code: HealthCode::DriverInterfaceInactive,
                            ..
                        }
                    )
            });

        let mut best_keys: Option<&SourceStatus> = None;
        let mut best_voice: Option<&SourceStatus> = None;
        for &st in &pool {
            if st.voice_ready() {
                best_voice = Some(st);
            }
            if mi04_unclaimed && st.transport == TransportKind::OsHid {
                continue;
            }
            if st.keys_ready() {
                let replace = match best_keys {
                    None => true,
                    Some(prev) => {
                        (st.exclusive_keys && !prev.exclusive_keys)
                            || (st.voice_ready() && !prev.voice_ready())
                    }
                };
                if replace {
                    best_keys = Some(st);
                }
            }
        }
        if mi04_unclaimed && best_keys.is_none() {
            if let Some(&usb_st) = pool.iter().find(|st| is_usb_0416_source_id(&st.source_id)) {
                let mut merged = usb_st.clone();
                if let ChannelHealth::Unavailable { ref mut hint, .. } = merged.keys {
                    let has_shared_hid = pool
                        .iter()
                        .any(|st| st.transport == TransportKind::OsHid && st.keys_ready());
                    if has_shared_hid && !hint.contains("部分按键") {
                        *hint = format!("仅部分按键可用，完整按键独占接口（MI_04）尚未就绪：{hint}");
                    }
                }
                if !merged.voice_ready() {
                    if let Some(v) = best_voice {
                        merged.voice = v.voice.clone();
                    }
                }
                return merged;
            }
        }
        if let Some(k) = best_keys {
            let mut merged = k.clone();
            if !merged.voice_ready() {
                if let Some(v) = best_voice {
                    merged.voice = v.voice.clone();
                } else if matches!(merged.voice, ChannelHealth::NotApplicable) {
                    if let Some(&v_unavail) = pool
                        .iter()
                        .find(|st| matches!(st.voice, ChannelHealth::Unavailable { .. }))
                    {
                        merged.voice = v_unavail.voice.clone();
                    }
                }
            }
            return merged;
        }
        if let Some(v) = best_voice {
            return v.clone();
        }
        if let Some(&err) = pool.iter().find(|s| {
            !matches!(
                s.keys,
                ChannelHealth::Unavailable {
                    code: HealthCode::WaitingForDevice,
                    ..
                }
            )
        }) {
            return err.clone();
        }
        pool.into_iter()
            .next()
            .cloned()
            .unwrap_or_else(|| SourceStatus {
                source_id: "waiting".to_string(),
                transport: TransportKind::OsHid,
                keys: ChannelHealth::Unavailable {
                    code: HealthCode::WaitingForDevice,
                    hint: "等待遥控器接入，请插入接收器或连接蓝牙后点「重新检测」。".to_string(),
                },
                voice: ChannelHealth::NotApplicable,
                exclusive_keys: false,
            })
    }

    pub fn set_dictionary(&mut self, dict: Arc<PinyinDictionary>) {
        self.overlays.set_dictionary(dict);
    }

    pub fn hud_snapshot(&self) -> HudSnapshot {
        let ov = self.overlays.snapshot();
        if !matches!(ov, HudSnapshot::Hidden) {
            return ov;
        }
        if let Some(mm) = &self.mouse_move {
            return mm.to_hud_snapshot();
        }
        HudSnapshot::Hidden
    }

    /// True while continuous cursor movement is active and needs ~60 Hz ticks.
    pub fn needs_fast_tick(&self) -> bool {
        !self.paused
            && !self.learn_mode
            && self
                .mouse_move
                .as_ref()
                .is_some_and(MouseMoveState::any_direction_held)
    }

    fn exit_mouse_move(
        &mut self,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) {
        if let Some(mm) = self.mouse_move.take() {
            if mm.left_held {
                let _ = platform.mouse_button(MouseAction::Left, false);
            }
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
        }
    }

    pub fn set_paused(
        &mut self,
        paused: bool,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let mut notes = Vec::new();
        let had_remote_voice = self.voice.owner()
            == Some(crate::voice_session::VoiceOwner::RemoteMic)
            || self.voice.has_pending_remote_start();
        self.paused = paused;
        if paused {
            self.release_all(platform, &mut notes);
        }
        (
            (paused && had_remote_voice).then_some(false),
            notes,
        )
    }

    pub fn force_stop_voice(
        &mut self,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let mut notes = Vec::new();
        let had_remote = self.voice.owner() == Some(crate::voice_session::VoiceOwner::RemoteMic)
            || self.voice.has_pending_remote_start();
        let vevs = self.voice.cancel(platform);
        self.active_voice_trigger = None;
        if had_remote {
            self.voice_generation = self.voice_generation.wrapping_add(1);
        }
        self.translate_voice_events(vevs, 0, &mut notes);
        (had_remote.then_some(false), notes)
    }

    pub fn click_grid_cell(
        &mut self,
        index: usize,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> Vec<UiNotification> {
        let mut notes = Vec::new();
        if let Some(action) = self.overlays.click_grid_cell(index) {
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
            let _ = self.execute_action_inner("grid-click", &action, now_ms, platform, &mut notes);
        }
        notes
    }

    pub fn cycle_profile_now(
        &mut self,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> Vec<UiNotification> {
        let mut notes = Vec::new();
        if let Err(err) = self.cycle_profile(now_ms, platform, &mut notes) {
            notes.push(UiNotification::Toast {
                message: err,
                is_error: true,
            });
        }
        notes
    }

    /// Whether the floating voice-status HUD pill should appear while voice input is active.
    pub fn show_voice_hud_enabled(&self) -> bool {
        self.library
            .settings
            .get("show_voice_hud")
            .and_then(|v| v.as_bool())
            .unwrap_or(true)
    }

    pub fn set_voice_hud_enabled(
        &mut self,
        enabled: bool,
        platform_name: &str,
    ) -> Result<Vec<UiNotification>, String> {
        if let Some(ref err) = self.load_error {
            return Err(format!(
                "{err}。为避免覆盖损坏的原配置，已阻止写入界面设置；请先备份或修复原 remotes.json。"
            ));
        }
        let prev = self
            .library
            .settings
            .insert("show_voice_hud".to_string(), serde_json::Value::Bool(enabled));
        if let Err(err) = self.save_library_guarded(platform_name) {
            match prev {
                Some(old) => {
                    self.library
                        .settings
                        .insert("show_voice_hud".to_string(), old);
                }
                None => {
                    self.library.settings.remove("show_voice_hud");
                }
            }
            return Err(err);
        }
        let mut notes = vec![UiNotification::LibraryChanged];
        if !enabled && self.overlays.hide_voice_status() {
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
        } else if enabled && self.voice.is_active() {
            let is_remote = self.voice.owner() == Some(crate::voice_session::VoiceOwner::RemoteMic);
            let label = if is_remote {
                "正在收音 · 遥控器麦克风".to_string()
            } else {
                "正在语音输入 · 电脑麦克风".to_string()
            };
            let show_meter = is_remote && !self.voice.is_usb_mic_session();
            if self.overlays.show_voice_status(label, is_remote, show_meter) {
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
            }
        }
        Ok(notes)
    }

    /// Enter or leave key-learning mode cleanly, cancelling any in-flight gestures, repeats,
    /// held modifiers, macros, or active voice sessions so entering learn mode can never fire a stale action.
    /// Returns `(voice_stop_cmd, notifications)` so callers can stop hardware voice streams and emit HUD/UI updates.
    pub fn set_learn_mode(
        &mut self,
        enabled: bool,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        self.set_learn_mode_for(enabled, None, platform)
    }

    /// Target `(vendor, product)` whose system-level HID actions should be temporarily suppressed
    /// during key learning (strictly scoped to that remote, never touching Apple built-in / PC keyboards).
    fn learn_suppression_target(&self) -> Option<(u16, u16)> {
        if !self.learn_mode {
            return None;
        }
        match self
            .learn_target
            .as_ref()
            .and_then(|target| target.vendor.zip(target.product))
        {
            Some((v, p))
                if (v != 0 || p != 0) && v != 0x05AC && !is_usb_0416_receiver(v, p) =>
            {
                Some((v, p))
            }
            Some(_) => None,
            None => self.active_remote_and_profile().and_then(|(remote, _)| {
                remote
                    .connections
                    .iter()
                    .find(|c| (c.vendor, c.product) == GOOGLE_REMOTE_PAIR)
                    .map(|c| (c.vendor, c.product))
            }),
        }
    }

    /// Enter or leave key-learning mode with an optional explicit enrollment target (e.g. when adding
    /// a second USB or BLE remote in the wizard while another remote is currently active).
    pub fn set_learn_mode_for(
        &mut self,
        enabled: bool,
        target: Option<LearnTarget>,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let mut notes = Vec::new();
        let had_remote_voice = self.voice.owner()
            == Some(crate::voice_session::VoiceOwner::RemoteMic)
            || self.voice.has_pending_remote_start();
        let was_learn_sup = self.learn_suppression_target();
        self.learn_mode = enabled;
        self.learn_target = if enabled { target } else { None };
        let now_learn_sup = self.learn_suppression_target();
        if enabled {
            self.release_all(platform, &mut notes);
        }
        if was_learn_sup != now_learn_sup {
            self.sync_suppression(platform);
        }
        ((enabled && had_remote_voice).then_some(false), notes)
    }

    fn source_matches_learn_target(
        &self,
        source_id: Option<&str>,
        raw_packet: Option<&RawKeyPacket>,
    ) -> bool {
        let Some(target) = self.learn_target.as_ref() else {
            return self.source_matches_key(source_id);
        };
        if let Some(want_sid) = target
            .source_id
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            return source_id.is_some_and(|s| s.eq_ignore_ascii_case(want_sid));
        }
        let is_ble_source = source_id.is_some_and(|s| s.starts_with("ble:"))
            || raw_packet.is_some_and(|p| {
                p.transport.eq_ignore_ascii_case("ble_direct")
                    || p.transport.eq_ignore_ascii_case("mobile_ble_gatt")
                    || p.transport.eq_ignore_ascii_case("os_hid_ble")
            });
        let is_explicit_usb_source = source_id.is_some_and(|s| s.starts_with("usb:"))
            || raw_packet.is_some_and(|p| {
                p.transport.eq_ignore_ascii_case("usb_direct")
                    || p.transport.eq_ignore_ascii_case("os_hid_usb")
            });
        if let Some(want_tr) = target
            .transport
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            let want_ble = want_tr.eq_ignore_ascii_case("ble")
                || want_tr.eq_ignore_ascii_case("bluetooth")
                || want_tr.eq_ignore_ascii_case("ble_direct");
            if want_ble {
                // Reject explicit USB sources; allow BLE direct or OS-paired BLE HID (or untagged generic os_hid when VID/PID matches).
                if is_explicit_usb_source || (!is_ble_source && raw_packet.is_some_and(|p| !p.transport.eq_ignore_ascii_case("os_hid"))) {
                    return false;
                }
            } else if is_ble_source {
                return false;
            }
        }
        if let Some(want_ble) = target
            .ble_address
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            return match source_id.and_then(|s| s.strip_prefix("ble:")) {
                Some(peer) => peer == "dongle" || peer.eq_ignore_ascii_case(want_ble),
                None => false,
            };
        }
        if let (Some(v), Some(p)) = (target.vendor, target.product) {
            if v != 0 || p != 0 {
                if is_usb_0416_receiver(v, p) {
                    if is_ble_source {
                        return false;
                    }
                } else if source_id.is_some_and(is_usb_0416_source_id) {
                    return false;
                }
                if let Some(pkt) = raw_packet {
                    if pkt.vendor != 0 || pkt.product != 0 {
                        return (pkt.vendor, pkt.product) == (v, p);
                    }
                }
                return true;
            }
        }
        self.source_matches_key(source_id)
    }

    /// Guarded save path shared by ALL persistence entrypoints (`set_library`, update prefs, onboarding, etc.).
    /// Guarantees an unreadable/corrupt `remotes.json` can NEVER be overwritten until explicitly backed up,
    /// AND rejects writes when an external writer (such as CLI) modified `remotes.json` on disk (R6-03)!
    pub fn save_library_guarded(&mut self, platform_name: &str) -> Result<PathBuf, String> {
        if let Some(ref err) = self.load_error {
            return Err(format!(
                "{err}。为避免覆盖原文件，已阻止写入；请先备份或修复原 remotes.json。"
            ));
        }
        let new_fp = self
            .library
            .save_to_dir_if_unchanged(
                &self.config_dir,
                Some(platform_name),
                self.disk_fingerprint.as_deref(),
            )
            .map_err(|e| e.to_string())?;
        self.disk_fingerprint = Some(new_fp);
        Ok(self.config_dir.join("remotes.json"))
    }

    pub fn set_library(
        &mut self,
        lib: RemoteLibrary,
        platform: &dyn PlatformBackend,
    ) -> Result<Vec<UiNotification>, String> {
        self.set_library_checked(lib, None, platform)
    }

    /// Optimistic-concurrency library save supporting BOTH frontend snapshot revision check
    /// (`expected_revision`, catching stale payloads after IPC reload) AND on-disk fingerprint CAS (R7-01).
    /// A voice session (remote mic or PC-mic trigger) is running.
    pub fn voice_busy(&self) -> bool {
        self.voice.is_active() || self.voice.has_pending_remote_start()
    }

    /// Read-only numeric PCM level summary of the last completed remote-mic take (for diagnostics).
    pub fn last_voice_take_stats(&self) -> Option<crate::voice_session::PcmTakeSummary> {
        self.voice.last_take_stats()
    }

    pub fn voice_started_at_ms(&self) -> u64 {
        self.voice.started_at_ms()
    }

    pub fn set_library_checked(
        &mut self,
        mut lib: RemoteLibrary,
        expected_revision: Option<&str>,
        platform: &dyn PlatformBackend,
    ) -> Result<Vec<UiNotification>, String> {
        if let Some(ref err) = self.load_error {
            return Err(format!(
                "{err}。为避免覆盖原文件，已阻止直接保存；请先修复或备份恢复原 remotes.json。"
            ));
        }
        if let (Some(want), Some(cur)) = (expected_revision, self.disk_fingerprint.as_deref()) {
            if want != cur {
                return Err(
                    "界面配置版本已过期（配置已被外部更新），请刷新后再保存以避免覆盖外部更改"
                        .to_string(),
                );
            }
        }

        // Preserve live-captured raw_packets on matching triggers if a frontend edit didn't echo them back.
        let mut captured_by_key: HashMap<(String, String, String), RawKeyPacket> = HashMap::new();
        for rem in &self.library.remotes {
            for prof in &rem.profiles {
                for btn in &prof.buttons {
                    if let Some(pkt) = &btn.raw_packet {
                        if pkt.is_captured() && !btn.trigger.is_empty() {
                            captured_by_key.insert(
                                (rem.id.clone(), btn.id.clone(), btn.trigger.clone()),
                                pkt.clone(),
                            );
                        }
                    }
                }
            }
        }
        if !captured_by_key.is_empty() {
            for rem in &mut lib.remotes {
                for prof in &mut rem.profiles {
                    for btn in &mut prof.buttons {
                        if btn.trigger.is_empty() {
                            continue;
                        }
                        let already_captured =
                            btn.raw_packet.as_ref().is_some_and(RawKeyPacket::is_captured);
                        if !already_captured {
                            if let Some(saved) = captured_by_key.get(&(
                                rem.id.clone(),
                                btn.id.clone(),
                                btn.trigger.clone(),
                            )) {
                                btn.raw_packet = Some(saved.clone());
                            }
                        }
                    }
                }
            }
        }

        // Preserve persisted engine-level settings (e.g. update preferences) if not echoed back by UI saves.
        for (k, v) in &self.library.settings {
            lib.settings.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for remote in &mut lib.remotes {
            remote.bind_protocol_voice_keys();
        }

        let new_fp = lib
            .save_to_dir_if_unchanged(
                &self.config_dir,
                Some(platform.platform_name()),
                self.disk_fingerprint.as_deref(),
            )
            .map_err(|e| e.to_string())?;
        self.disk_fingerprint = Some(new_fp);

        // Release any active held modifiers, mouse buttons, macros, overlays, or voice before swapping!
        // Keep `suppressed_stale_source` intact so any delayed BLE confirmation from the cancelled
        // pre-reload voice request is still suppressed instead of unexpectedly starting recording!
        let mut notes = Vec::new();
        self.release_all(platform, &mut notes);
        self.library = lib;
        self.sync_suppression(platform);
        let combined = self.recompute_status(platform);
        if self.status != combined {
            self.status = combined.clone();
            notes.push(UiNotification::StatusChanged(combined));
        }
        notes.push(UiNotification::LibraryChanged);
        Ok(notes)
    }

    /// Drop only idle gestures on foreground app / layer switch (parity with V0.3.2
    /// `controller_profiles.py:_drop_idle_gestures`), preserving any held button so physical
    /// release cleanly stops repeats or releases held modifiers.
    fn drop_idle_gestures(&mut self) {
        self.gestures.retain(|_, g| {
            if g.is_holding() {
                true
            } else {
                let _ = g.cancel();
                false
            }
        });
    }

    pub fn update_foreground_app(&mut self, app_id: Option<String>) {
        if self.foreground_app != app_id {
            self.foreground_app = app_id;
            self.drop_idle_gestures();
        }
    }

    /// Unified chat-input auto-focus decision shared by BOTH foreground app-switch and voice start.
    ///
    /// Resolves whether chat-input focus should run right now for the live foreground app, returning:
    /// - `None`: do not focus (feature disabled, app not in explicit whitelist, or unmigrated manual locator)
    /// - `Some((authorized_app, None))`: auto-detect chat composer in `authorized_app`
    /// - `Some((authorized_app, Some(spec)))`: focus user's explicit manually picked control spec in `authorized_app`
    fn resolve_chat_focus_target(
        &mut self,
        for_voice: bool,
        remote_voice_auto_focus: bool,
        platform: &dyn PlatformBackend,
    ) -> Option<(Option<String>, Option<remotehub_core::model::UiElementSpec>)> {
        let live_fg = platform
            .foreground_app_id()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        if let Some(ref f) = live_fg {
            self.foreground_app = Some(f.clone());
        }
        if for_voice {
            if !self.chat_focus.voice_auto_focus || !remote_voice_auto_focus {
                return None;
            }
        } else if !self.chat_focus.enabled {
            return None;
        }
        // When an explicit whitelist is configured, live foreground identity MUST be positively
        // confirmed (never fall back to a stale cached `self.foreground_app` when live query fails!).
        let fg = if !self.chat_focus.apps.is_empty() {
            live_fg?
        } else {
            match live_fg.or_else(|| {
                self.foreground_app
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
            }) {
                Some(f) => f,
                None => {
                    // Never invoke generic foreground focus when foreground identity is unknown
                    // (could be a blocked browser or 10RemoteHub itself, R9-04)!
                    return None;
                }
            }
        };
        // Runtime safety guard (R7-09, R8-06): NEVER focus browsers or self-app regardless of
        // whether an explicit allowlist is populated or empty!
        if crate::platform::validate_chat_focus_app_id(&fg).is_err() {
            return None;
        }
        if !self.chat_focus.apps.is_empty() {
            let entry = self.find_enabled_chat_focus_entry(&fg)?;
            if entry.mode == "manual" {
                return entry.spec.clone().map(|s| (Some(fg.clone()), Some(s)));
            }
            return Some((Some(fg), None));
        }
        if for_voice || is_known_chat_app(&fg) {
            Some((Some(fg), None))
        } else {
            None
        }
    }

    pub fn update_foreground_app_with_platform(
        &mut self,
        app_id: Option<String>,
        platform: &dyn PlatformBackend,
    ) {
        if self.foreground_app == app_id {
            return;
        }
        let was_passthrough = self.active_layer_is_passthrough();
        self.foreground_app = app_id;
        self.drop_idle_gestures();
        let now_passthrough = self.active_layer_is_passthrough();
        if was_passthrough != now_passthrough {
            if now_passthrough {
                let mut ignored = Vec::new();
                self.release_all(platform, &mut ignored);
            }
            self.sync_suppression(platform);
        }
        if self.paused || self.learn_mode || now_passthrough {
            return;
        }
        if let Some((Some(app), spec_opt)) = self.resolve_chat_focus_target(false, true, platform) {
            platform.chat_focus_on_switch(&app, spec_opt.as_ref());
        }
    }

    /// Resolve a `chat-focus` whitelist entry for live foreground `fg`:
    /// exact case-insensitive key always takes precedence (including an explicit `enabled=false`),
    /// falling back to Electron `exe:<name>.exe` <-> `exe:<name>-app.exe` / WeChat aliases only
    /// when no exact entry is configured.
    fn find_enabled_chat_focus_entry(
        &self,
        fg: &str,
    ) -> Option<&crate::ChatFocusAppEntry> {
        if let Some((_, exact)) = self
            .chat_focus
            .apps
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(fg))
        {
            return exact.enabled.then_some(exact);
        }
        self.chat_focus
            .apps
            .iter()
            .find(|(k, e)| e.enabled && exe_app_id_alias_matches(k, fg))
            .map(|(_, e)| e)
    }

    /// 「翻页键滚动聊天记录」 target: the front app when it is set up for chat focus with page
    /// scrolling on, with its learned history area and composer.
    fn chat_history_target(
        &self,
        platform: &dyn PlatformBackend,
    ) -> Option<(String, Option<remotehub_core::model::UiElementSpec>, Option<remotehub_core::model::UiElementSpec>)> {
        let fg = platform.foreground_app_id()?;
        let fg = fg.trim();
        let entry = self.find_enabled_chat_focus_entry(fg)?;
        if !entry.page_scroll {
            return None;
        }
        let composer = (entry.mode == "manual").then(|| entry.spec.clone()).flatten();
        Some((fg.to_string(), entry.history_spec.clone(), composer))
    }

    /// The voice key's trigger when the active remote uses a `0416:0602` receiver: the marked
    /// voice button's own code, else the receiver's fixed `hid:7:62`.
    fn receiver_voice_trigger(&self) -> Option<String> {
        let (remote, profile) = self.active_remote_and_profile()?;
        let receiver = remote.voice_protocol == Some(VoiceProtocolId::Usb04160602)
            || remote
                .connections
                .iter()
                .any(|c| (c.vendor, c.product) == RECEIVER_0416_0602);
        if !receiver {
            return None;
        }
        let learned = profile
            .buttons
            .iter()
            .find(|b| b.role == "voice")
            .map(|b| b.trigger.trim())
            .filter(|t| !t.is_empty());
        Some(learned.unwrap_or(RECEIVER_0416_VOICE_TRIGGER).to_string())
    }

    /// 「按住说话」 on a receiver that sends sound only once the key is let go (`XFDA400_B`, Issue
    /// #28): a long press ends without any audio. Say once how to use it instead of failing silently.
    fn hint_hold_without_audio(&mut self, now_ms: u64, notes: &mut Vec<UiNotification>) {
        let merge = &self.receiver_voice_key;
        if merge.hold_hint_shown
            || now_ms.saturating_sub(merge.pressed_at_ms) < RECEIVER_HOLD_HINT_MIN_MS
            || self.voice.is_active()
            || !self.voice.has_pending_remote_start()
        {
            return;
        }
        let Some(remote) = self.library.active_remote() else {
            return;
        };
        if remote.voice.record_mode != RecordMode::Hold || remote.voice.mic_source != MicSource::Remote {
            return;
        }
        self.receiver_voice_key.hold_hint_shown = true;
        notes.push(UiNotification::Toast {
            message: "按住语音键期间没有收到遥控器的声音。有一批接收器要松开语音键后才开始传声音，用不了「按住说话」：请到语音设置把录音方式改成「按一下开始，再按结束」再试。"
                .to_string(),
            is_error: false,
        });
    }

    pub fn sync_suppression(&mut self, platform: &dyn PlatformBackend) {
        let mut next_map: BTreeMap<(u16, u16), Vec<String>> = BTreeMap::new();
        if let Some((remote, profile)) = self.active_remote_and_profile() {
            let active_triggers: Vec<String> = if self.active_layer_is_passthrough() {
                Vec::new()
            } else {
                profile
                    .buttons
                    .iter()
                    .filter(|b| b.configurable())
                    .flat_map(|b| b.all_triggers().into_iter().map(str::to_string))
                    .collect()
            };
            for conn in &remote.connections {
                next_map.insert((conn.vendor, conn.product), active_triggers.clone());
            }
        }
        if let Some(pair) = self.learn_suppression_target() {
            let mut merged: BTreeSet<String> = next_map
                .remove(&pair)
                .unwrap_or_default()
                .into_iter()
                .collect();
            merged.extend(LEARN_MODE_SYSTEM_HID_TRIGGERS.iter().map(|t| t.to_string()));
            next_map.insert(pair, merged.into_iter().collect());
        }

        // Clear suppression on any previously suppressed device that is no longer active!
        for &(v, p) in &self.suppressed_devices {
            if !next_map.contains_key(&(v, p)) {
                let _ = platform.sync_suppressed_keys(v, p, &[]);
            }
        }
        for (&(v, p), triggers) in &next_map {
            let _ = platform.sync_suppressed_keys(v, p, triggers);
        }
        self.suppressed_devices = next_map.keys().copied().collect();
    }

    /// Process one hardware/source event and return `(voice_stream_cmd, ui_notifications)`.
    pub fn handle_source_event(
        &mut self,
        event: SourceEvent,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        self.handle_source_event_from(None, event, now_ms, platform)
    }

    /// Source-identified variant preventing cross-talk between simultaneous USB & BLE voice receivers.
    pub fn handle_source_event_from(
        &mut self,
        source_id: Option<&str>,
        event: SourceEvent,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let Some(rec) = self.signal_recording.as_mut().filter(|r| r.open(now_ms)) else {
            return self.handle_source_event_inner(source_id, event, now_ms, platform);
        };
        match describe_source_event(source_id, &event) {
            Some(line) => rec.push(now_ms, &line),
            None => {
                if let SourceEvent::VoicePcm16k(pcm) = &event {
                    rec.pcm_frames = rec.pcm_frames.saturating_add(1);
                    rec.pcm_bytes = rec.pcm_bytes.saturating_add(pcm.len());
                }
                return self.handle_source_event_inner(source_id, event, now_ms, platform);
            }
        }
        let (cmd, notes) = self.handle_source_event_inner(source_id, event, now_ms, platform);
        self.record_outcome(now_ms, cmd, &notes);
        (cmd, notes)
    }

    /// 「录一段给开发者」: start a fresh recording of hardware events (replacing any earlier one).
    pub fn start_signal_recording(&mut self, now_ms: u64) {
        let mut rec = SignalRecording {
            started_ms: now_ms,
            ..SignalRecording::default()
        };
        let remote = self.library.active_remote().map_or_else(
            || "none".to_string(),
            |r| format!("{} voice_protocol={:?} mic={:?} record_mode={:?}", r.name, r.voice_protocol, r.voice.mic_source, r.voice.record_mode),
        );
        rec.push(now_ms, &format!("start; active remote: {remote}"));
        self.signal_recording = Some(rec);
    }

    /// `(elapsed_ms, lines)` of the recording in progress.
    pub fn signal_recording_progress(&self, now_ms: u64) -> Option<(u64, usize)> {
        self.signal_recording
            .as_ref()
            .map(|r| (now_ms.saturating_sub(r.started_ms), r.lines.len()))
    }

    /// End the recording and hand back its lines (`None` when none was running).
    pub fn finish_signal_recording(&mut self, now_ms: u64) -> Option<Vec<String>> {
        let mut rec = self.signal_recording.take()?;
        rec.lines.truncate(SIGNAL_RECORDING_MAX_LINES - 1);
        rec.push(now_ms, "stop");
        Some(rec.lines)
    }

    /// What the engine did with a recorded event (or tick): stream commands and visible results.
    fn record_outcome(&mut self, now_ms: u64, cmd: Option<bool>, notes: &[UiNotification]) {
        let Some(rec) = self.signal_recording.as_mut().filter(|r| r.open(now_ms)) else {
            return;
        };
        let mut parts = Vec::new();
        if let Some(open) = cmd {
            parts.push(if open { "-> open voice stream".to_string() } else { "-> close voice stream".to_string() });
        }
        for n in notes {
            match n {
                UiNotification::VoiceActive { active } => parts.push(format!("-> voice {}", if *active { "on" } else { "off" })),
                UiNotification::KeyPressed { button_name, down, configured, .. } => {
                    parts.push(format!("-> button 「{button_name}」 {} configured={configured}", if *down { "down" } else { "up" }));
                }
                UiNotification::Toast { message, is_error } => parts.push(format!("-> notice error={is_error}: {message}")),
                _ => {}
            }
        }
        if !parts.is_empty() {
            rec.push(now_ms, &format!("   {}", parts.join("; ")));
        }
    }

    fn handle_source_event_inner(
        &mut self,
        source_id: Option<&str>,
        event: SourceEvent,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let mut notes = Vec::new();
        let mut voice_cmd = None;

        match event {
            SourceEvent::StatusChanged(st) => {
                let stage = if st.keys_ready() && st.voice_ready() {
                    CollectorStage::Ready
                } else if st.keys_ready() {
                    CollectorStage::KeysOnlyReady
                } else if matches!(
                    st.keys,
                    ChannelHealth::Unavailable {
                        code: HealthCode::WaitingForDevice,
                        ..
                    }
                ) {
                    CollectorStage::NoDevice
                } else if matches!(
                    st.keys,
                    ChannelHealth::Unavailable {
                        code: HealthCode::DriverInterfaceInactive
                            | HealthCode::DeviceBusy
                            | HealthCode::PermissionMissing,
                        ..
                    }
                ) {
                    CollectorStage::ClaimFailed
                } else {
                    CollectorStage::SessionError
                };
                // Detailed per-interface failures arrive via `SourceEvent::CollectorDiagnostic`;
                // do not synthesize a bogus `interface=4` on generic StatusChanged transitions.
                let diag_interface = if is_usb_0416_source_id(&st.source_id)
                    && st.keys_ready()
                    && !st.voice_ready()
                {
                    Some(3)
                } else {
                    None
                };
                self.diagnostics.push(DiagnosticEvent::Collector {
                    stage,
                    interface: diag_interface,
                    errno: None,
                });
                // The system Bluetooth voice link reports keys as not applicable while connected.
                if !st.keys_ready() && !st.voice_ready() {
                    self.forget_battery(&st.source_id, &mut notes);
                }
                self.source_statuses.insert(st.source_id.clone(), st);
                let combined = self.recompute_status(platform);
                if self.status != combined {
                    self.status = combined.clone();
                    notes.push(UiNotification::StatusChanged(combined));
                }
            }
            SourceEvent::Battery(percent) => {
                if let Some(sid) = source_id {
                    self.record_battery(sid, percent, now_ms, &mut notes);
                }
            }
            SourceEvent::CollectorDiagnostic {
                stage,
                interface,
                errno,
            } => {
                self.diagnostics.push(DiagnosticEvent::Collector {
                    stage,
                    interface,
                    errno,
                });
            }
            SourceEvent::CancelKeys(triggers) => {
                // Device-scoped removal cancellation (R5-18, R6-13): cancel pending gestures,
                // release held modifiers/mouse/repeat, AND end any voice session / push-to-talk
                // trigger key owned by the removed device WITHOUT executing mapped click actions!
                let cancel_set: BTreeSet<String> = triggers.into_iter().collect();
                let mut should_cancel_voice = self
                    .active_voice_trigger
                    .as_ref()
                    .is_some_and(|vt| cancel_set.contains(vt));
                if let Some((_, profile)) = self.active_remote_and_profile() {
                    let mut cancel_btn_ids = BTreeSet::new();
                    for b in &profile.buttons {
                        if b.all_triggers().iter().any(|t| cancel_set.contains(*t)) {
                            cancel_btn_ids.insert(b.id.clone());
                            if b.role == "voice" || matches!(b.action, Action::Voice) {
                                should_cancel_voice = true;
                            }
                        }
                    }
                    for btn_id in &cancel_btn_ids {
                        if let Some(mut g) = self.gestures.remove(btn_id) {
                            for ev in g.cancel() {
                                if let GestureEvent::Released(Action::Hold { keys, .. }) = ev {
                                    let _ = platform.send_keys(&keys, false);
                                }
                            }
                        }
                        if let Some(keys) = self.mod_holds.release(btn_id) {
                            let _ = platform.send_keys(&keys, false);
                        }
                        self.mod_hold_release_on_up.remove(btn_id);
                        if let Some(btn) = self.mouse_holds.release(btn_id) {
                            let _ = platform.mouse_button(btn, false);
                        }
                        if self
                            .active_repeat
                            .as_ref()
                            .is_some_and(|r| r.owner_id == *btn_id)
                        {
                            self.active_repeat = None;
                        }
                    }
                }
                // Also release any gesture/hold keyed directly by raw trigger string if any
                for trig in cancel_set {
                    if let Some(mut g) = self.gestures.remove(&trig) {
                        for ev in g.cancel() {
                            if let GestureEvent::Released(Action::Hold { keys, .. }) = ev {
                                let _ = platform.send_keys(&keys, false);
                            }
                        }
                    }
                }
                if should_cancel_voice
                    && (self.voice.is_active() || self.voice.has_pending_remote_start())
                {
                    let (need_collector_stop, vevs) = self.voice.cancel_with_collector_stop(platform);
                    self.active_voice_trigger = None;
                    if need_collector_stop {
                        self.pending_collector_voice_stop = true;
                        self.voice_generation = self.voice_generation.wrapping_add(1);
                        voice_cmd = Some(false);
                    }
                    self.translate_voice_events(vevs, now_ms, &mut notes);
                }
            }
            SourceEvent::Disconnected => {
                // Only release active runtime state if disconnect came from the active voice/key source or untagged.
                let ignore_inactive_source = source_id.is_some_and(|sid| {
                    self.source_statuses
                        .get(sid)
                        .is_some_and(|st| !self.source_relevant_to_active_remote(st))
                        || !self.source_matches_key(Some(sid))
                });
                self.diagnostics.push(DiagnosticEvent::Collector {
                    stage: CollectorStage::KeyReadStopped,
                    interface: None,
                    errno: None,
                });
                // Evict/downgrade any lingering Ready record for the disconnected source so stale Ready health never sticks!
                if let Some(sid) = source_id {
                    self.forget_battery(sid, &mut notes);
                    if let Some(prev) = self.source_statuses.get_mut(sid) {
                        if prev.keys_ready() || prev.voice_ready() {
                            prev.keys = ChannelHealth::Unavailable {
                                code: HealthCode::WaitingForDevice,
                                hint: "设备已断开连接，请唤醒或重新连接。".to_string(),
                            };
                            prev.voice = ChannelHealth::NotApplicable;
                            prev.exclusive_keys = false;
                        }
                    }
                    let combined = self.recompute_status(platform);
                    if self.status != combined {
                        self.status = combined.clone();
                        notes.push(UiNotification::StatusChanged(combined));
                    }
                }
                if !ignore_inactive_source {
                    self.release_all(platform, &mut notes);
                }
            }
            SourceEvent::ReceiverVoiceKey { down } => {
                if self.learn_mode || !self.source_matches_key(source_id) {
                    return (None, notes);
                }
                let Some(trigger) = self.receiver_voice_trigger() else {
                    return (None, notes);
                };
                let merge = &mut self.receiver_voice_key;
                if down {
                    // Repeats while held, and a bounce right after a release, are not new presses.
                    let bounce = merge
                        .receiver_up_at_ms
                        .is_some_and(|t| now_ms.saturating_sub(t) < RECEIVER_VOICE_KEY_BOUNCE_MS);
                    if merge.down || bounce {
                        return (None, notes);
                    }
                    merge.down = true;
                    merge.pressed_at_ms = now_ms;
                    merge.pressed_by_receiver = true;
                } else {
                    merge.receiver_up_at_ms = Some(now_ms);
                    if !merge.down {
                        return (None, notes);
                    }
                    merge.down = false;
                    if !self.paused {
                        self.hint_hold_without_audio(now_ms, &mut notes);
                    }
                }
                self.receiver_voice_key.forwarding = true;
                let (cmd, mut more) = self.handle_source_event_inner(
                    source_id,
                    SourceEvent::Key {
                        trigger,
                        down,
                        raw_packet: None,
                    },
                    now_ms,
                    platform,
                );
                self.receiver_voice_key.forwarding = false;
                notes.append(&mut more);
                return (cmd, notes);
            }
            SourceEvent::VoiceStart => {
                if !self.source_matches_voice(source_id) {
                    return (None, notes);
                }
                if self.paused || self.learn_mode {
                    let _ = self.voice.consume_suppressed_stale_start(source_id);
                    return (Some(false), notes);
                }
                if let Some(remote) = self.library.active_remote().cloned() {
                    let usb_receiver = remote.voice_protocol == Some(VoiceProtocolId::Usb04160602);
                    let is_0601 = source_id == Some("usb:0416:0601")
                        || remote
                            .connections
                            .iter()
                            .any(|c| (c.vendor, c.product) == RECEIVER_0416_0601);
                    if usb_receiver
                        && remote.supports_remote_mic()
                        && remote.voice.mic_source != MicSource::Remote
                    {
                        // The receiver opens its stream on the voice key by itself; nothing will
                        // use it, so close it now instead of leaving the remote's LED on.
                        voice_cmd = Some(false);
                    }
                    if usb_receiver
                        && !is_0601
                        && remote.voice.mic_source == MicSource::Remote
                        && remote.supports_remote_mic()
                        && !self.voice.is_active()
                        && !self.voice.is_awaiting_remote_start(now_ms)
                    {
                        // The receiver opened the stream before the voice key's HID press arrived
                        // (it answers the key itself): hold it for that press instead of dropping
                        // it, but never open the microphone without the press.
                        self.unclaimed_usb_stream =
                            Some((now_ms.saturating_add(UNCLAIMED_USB_STREAM_MS), source_id.map(str::to_string)));
                    } else if remote.voice.mic_source == MicSource::Remote && remote.supports_remote_mic()
                    {
                        // FIBER0D / ATV Voice / HID mSBC / 0416:0601 (XFRB303) send vendor
                        // voice-start directly when the physical voice key is pressed.
                        let hardware_key_direct = (is_0601
                            || matches!(
                                remote.voice_protocol,
                                Some(
                                    VoiceProtocolId::Fiber0d
                                        | VoiceProtocolId::AtvVoice
                                        | VoiceProtocolId::HidMsbc
                                        | VoiceProtocolId::ThreeModeSbc
                                )
                            ))
                            && self.voice_hardware_channel_ready(&remote, platform);
                        if !self.voice.is_active() {
                            self.voice_frames_sent = 0;
                            self.voice_last_pcm_ms = None;
                            self.voice_gaps = 0;
                            self.voice_decode_drops = 0;
                            self.voice_output_drops = 0;
                        }
                        let focus_target =
                            self.resolve_chat_focus_target(true, remote.voice.auto_focus, platform);
                        let (cmd, vevs) = self.voice.on_remote_stream_start_with_admission(
                            &remote.voice,
                            now_ms,
                            hardware_key_direct,
                            source_id,
                            focus_target
                                .as_ref()
                                .map(|(a, s)| (a.as_deref(), s.as_ref())),
                            platform,
                        );
                        voice_cmd = cmd;
                        self.translate_voice_events(vevs, now_ms, &mut notes);
                    }
                }
            }
            SourceEvent::VoiceDropped(count) => {
                if !self.source_matches_voice(source_id) {
                    return (None, notes);
                }
                if self.voice.is_active() {
                    self.voice_decode_drops = self.voice_decode_drops.saturating_add(count);
                }
            }
            SourceEvent::VoicePcm16k(pcm) => {
                if !self.source_matches_voice(source_id) {
                    return (None, notes);
                }
                if self.paused || self.learn_mode {
                    return (Some(false), notes);
                }
                let was_active = self.voice.is_active();
                if was_active {
                    if let Some(prev_ms) = self.voice_last_pcm_ms {
                        // Normal 20ms PCM frames arriving > 35ms apart indicate a missed arrival slot.
                        if now_ms.saturating_sub(prev_ms) > 35 {
                            self.voice_gaps = self.voice_gaps.saturating_add(1);
                        }
                    }
                    self.voice_last_pcm_ms = Some(now_ms);
                }
                let (delivered, vevs) = self.voice.on_remote_pcm(&pcm, now_ms, platform);
                if was_active {
                    if delivered {
                        self.voice_frames_sent = self.voice_frames_sent.saturating_add(1);
                    } else if !pcm.is_empty() && self.voice.is_active() {
                        self.voice_output_drops = self.voice_output_drops.saturating_add(1);
                    }
                }
                self.translate_voice_events(vevs, now_ms, &mut notes);
            }
            SourceEvent::VoiceEnd => {
                if !self.source_matches_voice(source_id) {
                    return (None, notes);
                }
                self.unclaimed_usb_stream = None;
                let vevs = self.voice.on_remote_stream_end(now_ms, platform);
                self.translate_voice_events(vevs, now_ms, &mut notes);
            }
            SourceEvent::Key {
                trigger,
                down,
                raw_packet,
            } => {
                if self.learn_mode {
                    if self.source_matches_learn_target(source_id, raw_packet.as_ref()) {
                        notes.push(UiNotification::LearnedKey {
                            trigger,
                            down,
                            raw_packet,
                        });
                    }
                    return (None, notes);
                }
                if !self.source_matches_key(source_id) {
                    return (None, notes);
                }
                if !self.receiver_voice_key.forwarding
                    && self.receiver_voice_trigger().as_deref() == Some(trigger.as_str())
                {
                    let merge = &mut self.receiver_voice_key;
                    if down {
                        let paired = merge.down
                            && merge.pressed_by_receiver
                            && now_ms.saturating_sub(merge.pressed_at_ms) <= RECEIVER_VOICE_KEY_PAIR_MS;
                        if paired {
                            // The receiver already reported this press.
                            return (None, notes);
                        }
                        merge.down = true;
                        merge.pressed_at_ms = now_ms;
                        merge.pressed_by_receiver = false;
                    } else {
                        if !merge.down {
                            // The receiver already reported this release.
                            return (None, notes);
                        }
                        merge.down = false;
                        if !self.paused {
                            self.hint_hold_without_audio(now_ms, &mut notes);
                        }
                    }
                }
                if self.paused {
                    // While paused, never fire new actions, but allow key-up to cleanly release any residual holds/repeats.
                    if !down {
                        self.active_repeat = None;
                    }
                    return (None, notes);
                }
                if let Some(pkt) = raw_packet.as_ref() {
                    if self.record_observed_packet(&trigger, down, pkt, platform) {
                        notes.push(UiNotification::LibraryChanged);
                    }
                }
                if down && self.uses_app_layers() {
                    // The tick only polls the front app every ~0.4 s: a key pressed right after
                    // switching apps must already get that app's layer.
                    if let Some(fg) = platform.foreground_app_id() {
                        self.update_foreground_app_with_platform(Some(fg), platform);
                    }
                }
                voice_cmd = self.handle_key_trigger(&trigger, down, now_ms, platform, &mut notes);
            }
        }

        (voice_cmd, notes)
    }

    /// Periodic 20–50ms timer tick for gesture timeouts, hold expiration, overlays, async macros, and voice 60s limit.
    pub fn tick(
        &mut self,
        now_ms: u64,
        platform: &dyn PlatformBackend,
    ) -> (Option<bool>, Vec<UiNotification>) {
        let mut notes = Vec::new();

        // 0. Overlay timeouts (CheatSheet 6s, AppSwitcher 1.2s idle / 15s cap, HUD toast 2.6s)
        let (hud_changed, ov_effect) = self.overlays.tick(now_ms);
        if hud_changed {
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
        }
        self.handle_overlay_effect(ov_effect, now_ms, platform, &mut notes);

        // 0a. If the OS native app switcher closed externally (e.g. mouse click or OS dismiss on
        // Windows), immediately release the held Alt/Cmd modifier and hide the HUD so it never sticks.
        if self.overlays.is_app_switcher() {
            match platform.is_app_switcher_open() {
                Some(true) => self.app_switcher_seen_open = true,
                Some(false) if self.app_switcher_seen_open => {
                    self.app_switcher_seen_open = false;
                    if let Some(mod_keys) = self.app_switcher_holding_mod.take() {
                        let _ = platform.send_keys(&mod_keys, false);
                    }
                    self.overlays.close();
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                }
                _ => {}
            }
        }

        // 0b. Continuous accelerated cursor motion while Mouse Move Mode holds a direction key.
        if !self.paused && !self.learn_mode {
            let mut move_delta: Option<(i32, i32)> = None;
            let mut hud_dirty = false;
            if let Some(mm) = self.mouse_move.as_mut() {
                if mm.any_direction_held() {
                    let held_ms = now_ms.saturating_sub(mm.move_started_ms);
                    if held_ms >= MOUSE_MOVE_MAX_HOLD_MS {
                        mm.dir_up = false;
                        mm.dir_down = false;
                        mm.dir_left = false;
                        mm.dir_right = false;
                        mm.rem_x = 0.0;
                        mm.rem_y = 0.0;
                        hud_dirty = true;
                    } else if held_ms < MOUSE_MOVE_HOLD_DELAY_MS {
                        mm.last_step_ms = now_ms;
                    } else {
                        let dt_ms = now_ms.saturating_sub(mm.last_step_ms).min(100);
                        if dt_ms > 0 {
                            mm.last_step_ms = now_ms;
                            let raw_x = (i32::from(mm.dir_right) - i32::from(mm.dir_left)) as f64;
                            let raw_y = (i32::from(mm.dir_down) - i32::from(mm.dir_up)) as f64;
                            let len = raw_x.hypot(raw_y);
                            if len > 0.0 {
                                let ramp = ((held_ms - MOUSE_MOVE_HOLD_DELAY_MS) as f64
                                    / MOUSE_MOVE_RAMP_MS)
                                    .clamp(0.0, 1.0);
                                let speed = MOUSE_MOVE_MIN_SPEED
                                    + (MOUSE_MOVE_MAX_SPEED - MOUSE_MOVE_MIN_SPEED) * (ramp * ramp);
                                let dist = speed * (dt_ms as f64 / 1000.0);
                                mm.rem_x += (raw_x / len) * dist;
                                mm.rem_y += (raw_y / len) * dist;
                                let dx = mm.rem_x.trunc() as i32;
                                let dy = mm.rem_y.trunc() as i32;
                                mm.rem_x -= f64::from(dx);
                                mm.rem_y -= f64::from(dy);
                                if dx != 0 || dy != 0 {
                                    move_delta = Some((dx, dy));
                                }
                            }
                        }
                    }
                }
            }
            if let Some((dx, dy)) = move_delta {
                let _ = platform.move_mouse_delta(dx, dy);
            }
            if hud_dirty {
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
            }
        }

        // 1. Gesture timers (never fire stale gestures while in learn mode or paused)
        if !self.learn_mode && !self.paused {
            let mut fired: Vec<(String, GestureEvent)> = Vec::new();
            for (btn_id, gesture) in &mut self.gestures {
                for ev in gesture.tick(now_ms) {
                    fired.push((btn_id.clone(), ev));
                }
            }
            for (btn_id, ev) in fired {
                self.dispatch_gesture_event(&btn_id, ev, now_ms, platform, &mut notes);
            }
        }

        // 2. Bounded modifier & mouse hold timeouts (60s)
        for (owner, keys) in self.mod_holds.expire_due(now_ms) {
            self.mod_hold_release_on_up.remove(&owner);
            let _ = platform.send_keys(&keys, false);
        }
        for (_, btn) in self.mouse_holds.expire_due(now_ms) {
            let _ = platform.mouse_button(btn, false);
        }

        // 2a. 「按住不放」 keyboard-style auto-repeat; ends with the hold (key-up, cancel, 60s cap)
        if self
            .held_key_repeat
            .as_ref()
            .is_some_and(|r| !self.mod_holds.owned(&r.owner_id))
        {
            self.held_key_repeat = None;
        }
        if !self.learn_mode && !self.paused {
            if let Some(r) = self.held_key_repeat.as_mut() {
                if now_ms >= r.next_fire_ms {
                    r.next_fire_ms = now_ms + HELD_KEY_REPEAT_INTERVAL_MS;
                    let _ = platform.repeat_keys(&r.keys);
                }
            }
        }

        // 2b. Repeatable held button auto-repeat (bounded by 60s safety ceiling)
        if !self.learn_mode && !self.paused {
            let expired = self
                .active_repeat
                .as_ref()
                .is_some_and(|r| now_ms >= r.expires_at_ms);
            if expired {
                self.active_repeat = None;
            }
            let due_repeat = self.active_repeat.as_mut().and_then(|r| {
                if now_ms >= r.next_fire_ms {
                    r.next_fire_ms = now_ms + REPEAT_INTERVAL_MS;
                    Some((r.owner_id.clone(), r.action.clone()))
                } else {
                    None
                }
            });
            if let Some((owner_id, action)) = due_repeat {
                self.execute_action(&owner_id, &action, now_ms, platform, &mut notes);
            }
        } else {
            self.active_repeat = None;
        }

        // 2c. Non-blocking async macro step progression (at most ONE step per tick so Back abort,
        // HID input, and HUD updates stay responsive even for zero-delay multi-step macros!)
        if !self.paused && !self.learn_mode {
            let ready_step = self.pending_macro.as_mut().and_then(|m| {
                if now_ms >= m.next_step_at_ms {
                    m.remaining.pop_front().map(|s| (m.owner_id.clone(), s))
                } else {
                    None
                }
            });
            if let Some((owner_id, step)) = ready_step {
                // v0.3.1: a failing step stops the rest of the chain (the error toast says why).
                if self
                    .execute_action_checked(&owner_id, &step.action, now_ms, platform, &mut notes)
                    .is_err()
                {
                    self.pending_macro = None;
                } else if let Some(m) = self.pending_macro.as_mut() {
                    if m.remaining.is_empty() {
                        self.pending_macro = None;
                    } else {
                        let delay = u64::from(step.delay_ms.min(10_000));
                        m.next_step_at_ms = now_ms.saturating_add(delay);
                    }
                }
            }
        }

        // 3. Voice 60s expiration
        let (need_stop_stream, vevs) = self.voice.tick(now_ms, platform);
        self.translate_voice_events(vevs, now_ms, &mut notes);
        // A receiver-opened USB stream no voice key press claimed is closed again.
        let unclaimed_expired = self
            .unclaimed_usb_stream
            .as_ref()
            .is_some_and(|(until, _)| now_ms > *until);
        if unclaimed_expired {
            self.unclaimed_usb_stream = None;
        }
        let voice_cmd = (need_stop_stream || unclaimed_expired).then_some(false);
        if voice_cmd.is_some() && self.signal_recording.is_some() {
            let why = if unclaimed_expired { "tick: receiver stream unclaimed" } else { "tick: voice time limit" };
            if let Some(rec) = self.signal_recording.as_mut().filter(|r| r.open(now_ms)) {
                rec.push(now_ms, why);
            }
            self.record_outcome(now_ms, voice_cmd, &notes);
        }

        (voice_cmd, notes)
    }

    /// Safe shutdown releasing every held modifier, mouse button, voice chord, and suppression.
    pub fn shutdown(&mut self, platform: &dyn PlatformBackend) -> Vec<UiNotification> {
        let mut notes = Vec::new();
        self.release_all(platform, &mut notes);
        let devs: Vec<(u16, u16)> = self.suppressed_devices.iter().copied().collect();
        self.suppressed_devices.clear();
        for (v, p) in devs {
            let _ = platform.sync_suppressed_keys(v, p, &[]);
        }
        notes
    }

    fn release_all(&mut self, platform: &dyn PlatformBackend, notes: &mut Vec<UiNotification>) {
        self.receiver_voice_key.down = false;
        self.active_repeat = None;
        self.held_key_repeat = None;
        self.pending_macro = None;
        for (_, g) in self.gestures.drain() {
            let mut g = g;
            for ev in g.cancel() {
                if let GestureEvent::Released(Action::Hold { keys, .. }) = ev {
                    let _ = platform.send_keys(&keys, false);
                }
            }
        }
        for (_, keys) in self.mod_holds.release_all() {
            let _ = platform.send_keys(&keys, false);
        }
        self.mod_hold_release_on_up.clear();
        for (_, btn) in self.mouse_holds.release_all() {
            let _ = platform.mouse_button(btn, false);
        }
        if let Some(mod_keys) = self.app_switcher_holding_mod.take() {
            let _ = platform.send_keys(&mod_keys, false);
        }
        self.app_switcher_seen_open = false;
        let had_mouse_move = if let Some(mm) = self.mouse_move.take() {
            if mm.left_held {
                let _ = platform.mouse_button(MouseAction::Left, false);
            }
            true
        } else {
            false
        };
        if self.overlays.is_visible() || had_mouse_move {
            self.overlays.close();
            notes.push(UiNotification::HudChanged(HudSnapshot::Hidden));
        }
        let (need_collector_stop, vevs) = self.voice.cancel_with_collector_stop(platform);
        self.active_voice_trigger = None;
        if need_collector_stop {
            self.pending_collector_voice_stop = true;
            self.voice_generation = self.voice_generation.wrapping_add(1);
        }
        self.translate_voice_events(vevs, 0, notes);
    }

    fn active_remote_and_profile(&self) -> Option<(&Remote, &Profile)> {
        let remote = self.library.active_remote()?;
        let profile = remote.active_profile()?;
        Some((remote, profile))
    }

    /// Opportunistically captures the first live press/release hardware packet onto matching buttons.
    /// Applies the capture to a candidate clone FIRST and publishes into `self.library` ONLY after
    /// `save_to_dir_if_unchanged` succeeds so a disk conflict never poisons memory or blocks retries (R9-03).
    fn record_observed_packet(
        &mut self,
        trigger: &str,
        down: bool,
        incoming: &RawKeyPacket,
        platform: &dyn PlatformBackend,
    ) -> bool {
        if incoming.is_empty() || self.load_error.is_some() {
            return false;
        }
        let mut candidate = self.library.clone();
        let mut updated = false;
        if let Some(remote) = candidate.active_remote_mut() {
            for profile in &mut remote.profiles {
                for btn in &mut profile.buttons {
                    if !btn.matches_trigger(trigger) {
                        continue;
                    }
                    match &mut btn.raw_packet {
                        Some(existing) => {
                            if existing.merge_observed(incoming, down) {
                                updated = true;
                            }
                        }
                        None => {
                            btn.raw_packet = Some(incoming.clone());
                            updated = true;
                        }
                    }
                }
            }
        }
        if !updated {
            return false;
        }
        match candidate.save_to_dir_if_unchanged(
            &self.config_dir,
            Some(platform.platform_name()),
            self.disk_fingerprint.as_deref(),
        ) {
            Ok(new_fp) => {
                self.library = candidate;
                self.disk_fingerprint = Some(new_fp);
                true
            }
            Err(_) => false,
        }
    }

    /// The saved remote a battery reading belongs to: the remote paired with that dongle
    /// address, or for the computer's own Bluetooth link the active remote that uses it.
    fn remote_for_battery_source(&self, source_id: &str) -> Option<&Remote> {
        if source_id == remotehub_core::system_ble_voice::SYSTEM_BLE_SOURCE_ID {
            return self.library.active_remote().filter(|r| {
                r.connections
                    .iter()
                    .any(remotehub_core::model::Connection::is_system_bluetooth)
            });
        }
        let addr = source_id.strip_prefix("ble:")?;
        self.library.remotes.iter().find(|r| {
            r.connections
                .iter()
                .any(|c| c.units.iter().any(|u| u.eq_ignore_ascii_case(addr)))
        })
    }

    fn record_battery(
        &mut self,
        source_id: &str,
        percent: u8,
        now_ms: u64,
        notes: &mut Vec<UiNotification>,
    ) {
        // Remotes answer 0 while they have not measured yet (2026-11-30: `2717:32B8` and
        // `0416:0300` read 0 right after connecting, 81–94 % otherwise); a remote that talks to
        // us is never really empty.
        if percent == 0 {
            return;
        }
        let percent = percent.min(100);
        let Some(remote) = self.remote_for_battery_source(source_id) else {
            return;
        };
        let (remote_id, name) = (remote.id.clone(), remote.name.clone());
        self.batteries
            .insert(source_id.to_string(), (remote_id.clone(), percent));
        notes.push(UiNotification::Battery {
            remote_id: remote_id.clone(),
            percent: Some(percent),
        });
        if percent <= LOW_BATTERY_PERCENT {
            if self.battery_low_warned.insert(remote_id) {
                let message = format!("「{name}」电量低（{percent}%），请及时更换电池或充电");
                notes.push(UiNotification::Toast {
                    message: message.clone(),
                    is_error: true,
                });
                self.overlays.show_toast(message, true, now_ms);
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
            }
        } else if percent > LOW_BATTERY_PERCENT.saturating_add(5) {
            // New batteries: remind again if it runs low later.
            self.battery_low_warned.remove(&remote_id);
        }
    }

    /// The link behind `source_id` is gone: its reading is stale, and the next connection
    /// reminds again when still low.
    fn forget_battery(&mut self, source_id: &str, notes: &mut Vec<UiNotification>) {
        if let Some((remote_id, _)) = self.batteries.remove(source_id) {
            self.battery_low_warned.remove(&remote_id);
            notes.push(UiNotification::Battery {
                remote_id,
                percent: None,
            });
        }
    }

    /// Latest battery level per saved remote id (only remotes connected right now).
    pub fn battery_levels(&self) -> BTreeMap<String, u8> {
        self.batteries.values().cloned().collect()
    }

    fn uses_app_layers(&self) -> bool {
        self.active_remote_and_profile().is_some_and(|(remote, profile)| {
            remote.voice.app_layers_enabled && profile.app_layers.iter().any(|l| l.enabled)
        })
    }

    fn active_app_layer<'a>(&self, remote: &Remote, profile: &'a Profile) -> Option<&'a AppLayer> {
        if !remote.voice.app_layers_enabled {
            return None;
        }
        let fg = self.foreground_app.as_deref()?;
        if let Some(exact) = profile
            .app_layers
            .iter()
            .find(|l| l.app_id.eq_ignore_ascii_case(fg))
        {
            return exact.enabled.then_some(exact);
        }
        profile
            .app_layers
            .iter()
            .find(|l| l.enabled && exe_app_id_alias_matches(&l.app_id, fg))
    }

    fn active_layer_is_passthrough(&self) -> bool {
        self.active_remote_and_profile()
            .and_then(|(remote, profile)| self.active_app_layer(remote, profile))
            .is_some_and(|l| l.passthrough)
    }

    fn handle_key_trigger(
        &mut self,
        trigger: &str,
        down: bool,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) -> Option<bool> {
        let (remote_clone, eff_btn, layer_name, passthrough_layer) = {
            let (remote, profile) = self.active_remote_and_profile()?;
            let raw_btn = profile
                .buttons
                .iter()
                .find(|b| b.matches_trigger(trigger))
                .or_else(|| {
                    // Fallback for legacy/unmigrated 0416:0602 configs whose marked voice button
                    // kept an empty trigger while receiving the fixed `hid:7:62` voice code.
                    let is_0416 = remote.voice_protocol
                        == Some(remotehub_core::protocols::VoiceProtocolId::Usb04160602)
                        || remote.connections.iter().any(|c| {
                            (c.vendor, c.product) == remotehub_core::protocols::RECEIVER_0416_0602
                        });
                    if is_0416 && trigger == remotehub_core::model::RECEIVER_0416_VOICE_TRIGGER {
                        profile
                            .buttons
                            .iter()
                            .find(|b| b.role == "voice" && b.trigger.is_empty())
                    } else {
                        None
                    }
                })?;
            if !raw_btn.configurable() {
                return None;
            }
            let layer = self.active_app_layer(remote, profile);
            let is_passthrough = layer.is_some_and(|l| l.passthrough);
            let lname = layer
                .filter(|l| l.overrides.contains_key(&raw_btn.id))
                .map(|l| l.name.clone());
            (remote.clone(), effective_button(raw_btn, layer), lname, is_passthrough)
        };

        if passthrough_layer && down {
            return None;
        }

        let is_voice_btn = matches!(eff_btn.action, Action::Voice)
            || (eff_btn.role == "voice" && eff_btn.action.is_none());
        let configured = !eff_btn.action.is_none()
            || !eff_btn.double_action.is_none()
            || !eff_btn.long_action.is_none()
            || is_voice_btn;
        notes.push(UiNotification::KeyPressed {
            button_id: eff_btn.id.clone(),
            button_name: eff_btn.name.clone(),
            down,
            configured,
            layer_name,
        });

        // 0. Back key aborts any in-flight async multi-step macro cleanly
        if down && self.pending_macro.is_some() && eff_btn.role == "back" {
            self.pending_macro = None;
            let msg = "已中止正在执行的动作链".to_string();
            notes.push(UiNotification::Toast {
                message: msg.clone(),
                is_error: false,
            });
            self.overlays.show_toast(msg, false, now_ms);
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
            return None;
        }

        // 0b. Unconditional release cleanup BEFORE HUD interception or app-layer re-dispatch:
        // Releases any repeat, mouse hold, non-latched modifier hold, or held KeyGesture owned by
        // this physical button, even if the foreground app changed or a HUD overlay opened mid-hold.
        if !down {
            let mut cleaned_active_hold = false;
            if self
                .active_repeat
                .as_ref()
                .is_some_and(|r| r.owner_id == eff_btn.id)
            {
                self.active_repeat = None;
                cleaned_active_hold = true;
            }
            if let Some(released) = self.mouse_holds.release(&eff_btn.id) {
                let _ = platform.mouse_button(released, false);
                cleaned_active_hold = true;
            }
            if self.mod_hold_release_on_up.remove(&eff_btn.id) {
                if let Some(keys) = self.mod_holds.release(&eff_btn.id) {
                    let _ = platform.send_keys(&keys, false);
                    cleaned_active_hold = true;
                }
            }
            let has_held_gesture = self
                .gestures
                .get(&eff_btn.id)
                .is_some_and(KeyGesture::is_holding);
            if has_held_gesture {
                let gevs = self
                    .gestures
                    .get_mut(&eff_btn.id)
                    .map(|g| g.handle(false, now_ms))
                    .unwrap_or_default();
                for ev in gevs {
                    self.dispatch_gesture_event(&eff_btn.id, ev, now_ms, platform, notes);
                }
                let remove_gesture = !KeyGesture::needed(&eff_btn.double_action, &eff_btn.long_action)
                    || self.gestures.get(&eff_btn.id).is_some_and(|g| {
                        g.is_idle()
                            && !g.matches_actions(
                                &eff_btn.action,
                                &eff_btn.double_action,
                                &eff_btn.long_action,
                            )
                    });
                if remove_gesture {
                    self.gestures.remove(&eff_btn.id);
                }
                return None;
            }
            if cleaned_active_hold {
                return None;
            }
            if passthrough_layer {
                return None;
            }
        }

        // 0c. Unconditional release for any held direction or left-drag inside Mouse Move Mode,
        // even if a transient interactive HUD opened while a key was held.
        if !down {
            if let Some(mm) = self.mouse_move.as_mut() {
                let mut handled_release = false;
                let mut release_left = false;
                if eff_btn.id == mm.up_id && mm.dir_up {
                    mm.dir_up = false;
                    handled_release = true;
                } else if eff_btn.id == mm.down_id && mm.dir_down {
                    mm.dir_down = false;
                    handled_release = true;
                } else if eff_btn.id == mm.left_id && mm.dir_left {
                    mm.dir_left = false;
                    handled_release = true;
                } else if eff_btn.id == mm.right_id && mm.dir_right {
                    mm.dir_right = false;
                    handled_release = true;
                } else if eff_btn.id == mm.ok_id && mm.left_held {
                    mm.left_held = false;
                    release_left = true;
                    handled_release = true;
                }
                if handled_release {
                    if !mm.any_direction_held() {
                        mm.rem_x = 0.0;
                        mm.rem_y = 0.0;
                    }
                    if release_left {
                        if let Err(e) = platform.mouse_button(MouseAction::Left, false) {
                            notes.push(UiNotification::Toast {
                                message: e,
                                is_error: true,
                            });
                        }
                    }
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    return None;
                }
            }
        }

        // 1. If an interactive HUD overlay is open, let it intercept navigation & keypad buttons.
        if self.overlays.is_open() {
            let (consumed, effect) = self.overlays.handle_button(&eff_btn, down, now_ms);
            if consumed {
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                self.handle_overlay_effect(effect, now_ms, platform, notes);
                return None;
            }
        }

        // 1b. Mouse Move Mode intercepts its 5 control keys (up/down/left/right/ok), optional
        // Back exit key, and dedicated opener tap-to-exit. All other keys pass through normally.
        if self.mouse_move.is_some() {
            enum MmAction {
                Ignore,
                MoveTap(i32, i32),
                LeftDown,
                Exit,
                ExitOpener,
                PassThrough,
            }
            let act = {
                let mm = self.mouse_move.as_mut().unwrap();
                if eff_btn.id == mm.up_id
                    || eff_btn.id == mm.down_id
                    || eff_btn.id == mm.left_id
                    || eff_btn.id == mm.right_id
                {
                    if down {
                        let was_any = mm.any_direction_held();
                        let (already, step) = if eff_btn.id == mm.up_id {
                            let a = mm.dir_up;
                            mm.dir_up = true;
                            (a, (0, -MOUSE_MOVE_TAP_PX))
                        } else if eff_btn.id == mm.down_id {
                            let a = mm.dir_down;
                            mm.dir_down = true;
                            (a, (0, MOUSE_MOVE_TAP_PX))
                        } else if eff_btn.id == mm.left_id {
                            let a = mm.dir_left;
                            mm.dir_left = true;
                            (a, (-MOUSE_MOVE_TAP_PX, 0))
                        } else {
                            let a = mm.dir_right;
                            mm.dir_right = true;
                            (a, (MOUSE_MOVE_TAP_PX, 0))
                        };
                        if already {
                            MmAction::Ignore
                        } else {
                            if !was_any {
                                mm.move_started_ms = now_ms;
                                mm.last_step_ms = now_ms;
                                mm.rem_x = 0.0;
                                mm.rem_y = 0.0;
                            }
                            MmAction::MoveTap(step.0, step.1)
                        }
                    } else {
                        MmAction::Ignore
                    }
                } else if eff_btn.id == mm.ok_id {
                    if down {
                        if mm.left_held {
                            MmAction::Ignore
                        } else {
                            mm.left_held = true;
                            MmAction::LeftDown
                        }
                    } else {
                        MmAction::Ignore
                    }
                } else if mm.back_id.as_deref() == Some(eff_btn.id.as_str()) {
                    if down {
                        MmAction::Exit
                    } else {
                        MmAction::Ignore
                    }
                } else if mm.opener_closes_on_tap && eff_btn.id == mm.opener_id {
                    if down {
                        MmAction::ExitOpener
                    } else {
                        MmAction::Ignore
                    }
                } else {
                    MmAction::PassThrough
                }
            };
            match act {
                MmAction::Ignore => return None,
                MmAction::MoveTap(dx, dy) => {
                    if let Err(e) = platform.move_mouse_delta(dx, dy) {
                        notes.push(UiNotification::Toast {
                            message: e,
                            is_error: true,
                        });
                    }
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    return None;
                }
                MmAction::LeftDown => {
                    if let Err(e) = platform.mouse_button(MouseAction::Left, true) {
                        notes.push(UiNotification::Toast {
                            message: e,
                            is_error: true,
                        });
                    }
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    return None;
                }
                MmAction::Exit => {
                    self.exit_mouse_move(platform, notes);
                    return None;
                }
                MmAction::ExitOpener => {
                    self.gestures.remove(&eff_btn.id);
                    self.exit_mouse_move(platform, notes);
                    return None;
                }
                MmAction::PassThrough => {}
            }
        }

        // 2. Direct voice button
        if is_voice_btn {
            let focus_target =
                self.resolve_chat_focus_target(true, remote_clone.voice.auto_focus, platform);
            if remote_clone.voice.mic_source == remotehub_core::model::MicSource::Remote {
                if let Some((vid, pid)) = self.active_usb_audio_mic_pair(&remote_clone, platform) {
                    let vevs = self.voice.on_usb_audio_mic_voice_key(
                        down,
                        vid,
                        pid,
                        &remote_clone.voice,
                        focus_target
                            .as_ref()
                            .map(|(a, s)| (a.as_deref(), s.as_ref())),
                        now_ms,
                        platform,
                    );
                    self.translate_voice_events(vevs, now_ms, notes);
                    return None;
                }
            }
            let voice_channel_ready = self.voice_hardware_channel_ready(&remote_clone, platform);
            let expected_src = self.expected_voice_source_id();
            let (cmd, vevs) = self.voice.on_voice_key(
                down,
                &remote_clone.voice,
                remote_clone.supports_remote_mic(),
                voice_channel_ready,
                expected_src,
                focus_target
                    .as_ref()
                    .map(|(a, s)| (a.as_deref(), s.as_ref())),
                now_ms,
                platform,
            );
            let mut cmd = cmd;
            if cmd == Some(true) {
                if let Some((until, src)) = self.unclaimed_usb_stream.take() {
                    if now_ms <= until {
                        // The receiver's stream is already open: start the take on it now.
                        self.voice_frames_sent = 0;
                        self.voice_last_pcm_ms = None;
                        self.voice_gaps = 0;
                        self.voice_decode_drops = 0;
                        self.voice_output_drops = 0;
                        let focus_target = self.resolve_chat_focus_target(
                            true,
                            remote_clone.voice.auto_focus,
                            platform,
                        );
                        let (start_cmd, start_evs) = self.voice.on_remote_stream_start_with_admission(
                            &remote_clone.voice,
                            now_ms,
                            false,
                            src.as_deref(),
                            focus_target
                                .as_ref()
                                .map(|(a, s)| (a.as_deref(), s.as_ref())),
                            platform,
                        );
                        self.translate_voice_events(start_evs, now_ms, notes);
                        cmd = start_cmd;
                    }
                }
            }
            if down && (self.voice.is_active() || self.voice.has_pending_remote_start()) {
                self.active_voice_trigger = Some(trigger.to_string());
            } else if !self.voice.is_active() && !self.voice.has_pending_remote_start() {
                self.active_voice_trigger = None;
            }
            if cmd.is_some() {
                self.voice_generation = self.voice_generation.wrapping_add(1);
            }
            self.translate_voice_events(vevs, now_ms, notes);
            return cmd;
        }

        // 3. Direct mouse button (exclusive single-button hold/release)
        if let Action::Mouse { target } = eff_btn.action {
            if target == MouseAction::LeftDouble {
                if down {
                    if let Err(e) = platform.mouse_double_click() {
                        notes.push(UiNotification::Toast {
                            message: e,
                            is_error: true,
                        });
                    }
                }
            } else if down {
                self.mouse_holds
                    .hold(&eff_btn.id, target, now_ms, DEFAULT_HOLD_TIMEOUT_MS);
                if let Err(e) = platform.mouse_button(target, true) {
                    notes.push(UiNotification::Toast {
                        message: e,
                        is_error: true,
                    });
                }
            }
            return None;
        }

        // 4. Multi-gesture buttons use KeyGesture; simple single-action buttons fire immediately on down.
        if KeyGesture::needed(&eff_btn.double_action, &eff_btn.long_action) {
            if down {
                let stale = self.gestures.get(&eff_btn.id).is_some_and(|g| {
                    g.is_idle()
                        && !g.matches_actions(
                            &eff_btn.action,
                            &eff_btn.double_action,
                            &eff_btn.long_action,
                        )
                });
                if stale {
                    self.gestures.remove(&eff_btn.id);
                }
            }
            let g = self.gestures.entry(eff_btn.id.clone()).or_insert_with(|| {
                KeyGesture::new(
                    eff_btn.action.clone(),
                    eff_btn.double_action.clone(),
                    eff_btn.long_action.clone(),
                )
            });
            let gevs = g.handle(down, now_ms);
            for ev in gevs {
                self.dispatch_gesture_event(&eff_btn.id, ev, now_ms, platform, notes);
            }
        } else if let Some(keys) = hold_single_keys(&eff_btn) {
            // 「按住不放」: press on down, release on up (step 0b), like holding a real key.
            if down && !self.mod_holds.owned(&eff_btn.id) {
                let hold = Action::Hold {
                    keys: keys.clone(),
                    target: HoldMode::Hold,
                };
                self.execute_action(&eff_btn.id, &hold, now_ms, platform, notes);
                if self.mod_holds.owned(&eff_btn.id) {
                    let repeat: Vec<String> = keys
                        .iter()
                        .rev()
                        .find(|k| !remotehub_core::model::MODIFIERS.contains(&k.as_str()))
                        .cloned()
                        .into_iter()
                        .collect();
                    self.held_key_repeat = (!repeat.is_empty()).then(|| HeldKeyRepeat {
                        owner_id: eff_btn.id.clone(),
                        keys: repeat,
                        next_fire_ms: now_ms.saturating_add(HELD_KEY_REPEAT_DELAY_MS),
                    });
                }
            }
        } else if !eff_btn.action.is_none() {
            if down {
                self.execute_action(&eff_btn.id, &eff_btn.action, now_ms, platform, notes);
                let repeat_enabled = is_repeatable_action(&eff_btn.action)
                    || (matches!(eff_btn.long_action, Action::RepeatSingle)
                        && can_repeat_single_action(&eff_btn.action));
                if repeat_enabled {
                    self.active_repeat = Some(RepeatState {
                        owner_id: eff_btn.id.clone(),
                        action: eff_btn.action.clone(),
                        next_fire_ms: now_ms + REPEAT_INITIAL_DELAY_MS,
                        expires_at_ms: now_ms.saturating_add(DEFAULT_HOLD_TIMEOUT_MS),
                    });
                } else {
                    self.active_repeat = None;
                }
            } else {
                if let Action::Hold {
                    target: HoldMode::Hold,
                    ..
                } = &eff_btn.action
                {
                    if let Some(keys) = self.mod_holds.release(&eff_btn.id) {
                        let _ = platform.send_keys(&keys, false);
                    }
                }
            }
        } else if !down {
            // Release ONLY momentary Hold modifiers if app-layer muted this button to None;
            // NEVER release a HoldMode::Latch modifier on physical key-up!
            if self.mod_hold_release_on_up.remove(&eff_btn.id) {
                if let Some(keys) = self.mod_holds.release(&eff_btn.id) {
                    let _ = platform.send_keys(&keys, false);
                }
            }
        }
        None
    }

    fn dispatch_gesture_event(
        &mut self,
        owner_id: &str,
        ev: GestureEvent,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) {
        match ev {
            GestureEvent::Triggered(action) => {
                self.execute_action(owner_id, &action, now_ms, platform, notes);
            }
            GestureEvent::Released(action) => match action {
                Action::Hold { .. } => {
                    if let Some(keys) = self.mod_holds.release(owner_id) {
                        let _ = platform.send_keys(&keys, false);
                    }
                }
                Action::CheatSheet if self.overlays.is_cheat_sheet() => {
                    self.overlays.close();
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                }
                _ => {}
            },
            GestureEvent::RepeatStart(action) => {
                if can_repeat_single_action(&action) {
                    self.execute_action(owner_id, &action, now_ms, platform, notes);
                    self.active_repeat = Some(RepeatState {
                        owner_id: owner_id.to_string(),
                        action,
                        next_fire_ms: now_ms.saturating_add(REPEAT_INTERVAL_MS),
                        expires_at_ms: now_ms.saturating_add(DEFAULT_HOLD_TIMEOUT_MS),
                    });
                }
            }
            GestureEvent::RepeatStop => {
                if self
                    .active_repeat
                    .as_ref()
                    .is_some_and(|r| r.owner_id == owner_id)
                {
                    self.active_repeat = None;
                }
            }
        }
    }

    fn handle_overlay_effect(
        &mut self,
        effect: OverlayEffect,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) {
        match effect {
            OverlayEffect::None => {}
            OverlayEffect::RunAction(action) => {
                self.execute_action("overlay", &action, now_ms, platform, notes);
            }
            OverlayEffect::CommitText(text) => {
                if let Err(e) = platform.type_text(&text, false) {
                    notes.push(UiNotification::Toast {
                        message: e,
                        is_error: true,
                    });
                }
            }
            OverlayEffect::AppSwitcherStep { forward } => {
                let step_keys = if forward {
                    vec!["tab".to_string()]
                } else {
                    vec!["shift".to_string(), "tab".to_string()]
                };
                let _ = platform.tap_keys(&step_keys);
            }
            OverlayEffect::AppSwitcherCommit => {
                self.app_switcher_seen_open = false;
                if let Some(mod_keys) = self.app_switcher_holding_mod.take() {
                    let _ = platform.send_keys(&mod_keys, false);
                }
            }
            OverlayEffect::AppSwitcherCancel => {
                self.app_switcher_seen_open = false;
                let _ = platform.tap_keys(&["esc".to_string()]);
                if let Some(mod_keys) = self.app_switcher_holding_mod.take() {
                    let _ = platform.send_keys(&mod_keys, false);
                }
            }
            OverlayEffect::Toast(message) => {
                notes.push(UiNotification::Toast {
                    message,
                    is_error: false,
                });
            }
        }
    }

    pub fn execute_action(
        &mut self,
        owner_id: &str,
        action: &Action,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) {
        if let Err(err) = self.execute_action_inner(owner_id, action, now_ms, platform, notes) {
            notes.push(UiNotification::Toast {
                message: err.clone(),
                is_error: true,
            });
            self.overlays.show_toast(err, true, now_ms);
            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
        }
    }

    /// Execute an action and return any execution error directly (used by UI `test_action`).
    pub fn execute_action_checked(
        &mut self,
        owner_id: &str,
        action: &Action,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) -> Result<(), String> {
        let res = self.execute_action_inner(owner_id, action, now_ms, platform, notes);
        if let Err(ref err) = res {
            notes.push(UiNotification::Toast {
                message: err.clone(),
                is_error: true,
            });
        }
        res
    }

    fn execute_action_inner(
        &mut self,
        owner_id: &str,
        action: &Action,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) -> Result<(), String> {
        match action {
            Action::None | Action::Voice | Action::RepeatSingle | Action::HoldSingle => Ok(()),
            Action::Shortcut { keys } => platform.tap_keys(keys),
            Action::Common { target } => {
                if target == "app_switcher" {
                    let mod_key = if platform.platform_name() == "darwin" {
                        vec!["cmd".to_string()]
                    } else {
                        vec!["alt".to_string()]
                    };
                    platform.send_keys(&mod_key, true)?;
                    if let Err(err) = platform.tap_keys(&["tab".to_string()]) {
                        let _ = platform.send_keys(&mod_key, false);
                        return Err(err);
                    }
                    // On platforms that can probe the native switcher (Windows), verify it actually
                    // opened; poll briefly so fast PCs return immediately while busy Win11 PCs don't
                    // get a spurious 2nd Tab. Retry Tab once if still closed, and if UIPI blocked it
                    // (e.g. elevated foreground window), release Alt immediately instead of showing a fake HUD.
                    let mut seen_open = false;
                    if let Some(mut open) = platform.is_app_switcher_open() {
                        for _ in 0..4 {
                            if open {
                                break;
                            }
                            std::thread::sleep(std::time::Duration::from_millis(40));
                            open = platform.is_app_switcher_open().unwrap_or(false);
                        }
                        if !open {
                            let _ = platform.tap_keys(&["tab".to_string()]);
                            for _ in 0..4 {
                                open = platform.is_app_switcher_open().unwrap_or(false);
                                if open {
                                    break;
                                }
                                std::thread::sleep(std::time::Duration::from_millis(40));
                            }
                            if !open {
                                open = platform.is_app_switcher_open().unwrap_or(false);
                            }
                        }
                        if !open {
                            let _ = platform.send_keys(&mod_key, false);
                            return Err(
                                "系统未弹出应用切换器（当前前台窗口可能具有管理员权限，Windows 会拦截普通程序发送 Alt+Tab；请先切回普通窗口，或以管理员身份运行 10RemoteHub）"
                                    .to_string(),
                            );
                        }
                        seen_open = true;
                    }
                    self.app_switcher_holding_mod = Some(mod_key);
                    self.app_switcher_seen_open = seen_open;
                    self.overlays.open_app_switcher(owner_id.to_string(), now_ms);
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    Ok(())
                } else {
                    if matches!(target.as_str(), "page_up" | "page_down") {
                        if let Some((app, history, composer)) = self.chat_history_target(platform) {
                            if platform.scroll_chat_history(
                                &app,
                                history.as_ref(),
                                composer.as_ref(),
                                target == "page_up",
                            )? {
                                return Ok(());
                            }
                        }
                    }
                    platform.run_common(target)
                }
            }
            Action::Hold { keys, target } => match target {
                HoldMode::Hold => {
                    self.mod_holds
                        .hold(owner_id, keys.clone(), now_ms, DEFAULT_HOLD_TIMEOUT_MS);
                    self.mod_hold_release_on_up.insert(owner_id.to_string());
                    platform.send_keys(keys, true)
                }
                HoldMode::Latch => {
                    self.mod_hold_release_on_up.remove(owner_id);
                    if let Some(prev) =
                        self.mod_holds
                            .toggle(owner_id, keys.clone(), now_ms, DEFAULT_HOLD_TIMEOUT_MS)
                    {
                        platform.send_keys(&prev, false)
                    } else {
                        platform.send_keys(keys, true)
                    }
                }
            },
            Action::ToggleApp { target } => platform.toggle_app(target),
            Action::File {
                target,
                application,
            } => platform.open_file(
                target,
                (!application.is_empty()).then_some(application.as_str()),
            ),
            Action::MinimizeWindow => platform.window_op(WindowOp::Minimize),
            Action::CloseWindow => platform.window_op(WindowOp::Close),
            Action::QuitApp => platform.window_op(WindowOp::QuitApp),
            Action::Text { text, enter } => platform.type_text(text, *enter),
            Action::Grid { target, cells } => {
                self.overlays.open_grid(target.clone(), cells.clone());
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                Ok(())
            }
            Action::NineKey { spec } => {
                // v0.3.1 `_run_overlay_action`: an incomplete layout would leave keys that type
                // nothing; without a `back` key the opening key must be a real button so the
                // panel can be closed again.
                let missing = remotehub_core::nine_key::missing_required_bindings(&spec.bindings);
                if !spec.bindings.is_empty() && !missing.is_empty() {
                    return Err(format!(
                        "九键键位不完整（还缺 {}），请在「设置九键键位」里登记全部键位。",
                        missing.join("、")
                    ));
                }
                let opener = self.active_remote_and_profile().and_then(|(_, profile)| {
                    profile.buttons.iter().find(|b| b.id == owner_id).cloned()
                });
                let back_known = spec.bindings.contains_key("back")
                    || (spec.bindings.is_empty()
                        && self.active_remote_and_profile().is_some_and(|(_, p)| {
                            p.buttons.iter().any(|b| crate::overlays::is_back_role(b))
                        }));
                if !back_known && opener.is_none() {
                    return Err("请从实体遥控器上唤起九键输入".to_string());
                }
                let mut names = self
                    .active_remote_and_profile()
                    .map(|(_, profile)| crate::overlays::nine_key_slot_names(spec, profile))
                    .unwrap_or_default();
                let exit_key = if back_known { None } else { opener };
                if let Some(btn) = &exit_key {
                    let types_a_slot = crate::overlays::types_a_nine_key_slot(&spec.bindings, btn);
                    names.insert("exit".to_string(), btn.name.clone());
                    names.insert(
                        "exit_mode".to_string(),
                        if types_a_slot { "hold" } else { "tap" }.to_string(),
                    );
                }
                self.overlays.open_nine_key_from(
                    spec,
                    names,
                    exit_key.as_ref().map(|b| b.id.as_str()),
                );
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                Ok(())
            }
            Action::CheatSheet => {
                if let Some((remote, profile)) = self.active_remote_and_profile() {
                    let rid = remote.id.clone();
                    let rname = remote.name.clone();
                    let prof = profile.clone();
                    let layer = self.active_app_layer(remote, profile).cloned();
                    self.overlays
                        .open_cheat_sheet_for(rid, rname, &prof, layer.as_ref(), now_ms);
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                }
                Ok(())
            }
            Action::Macro { steps, .. } => {
                // Execute step 0 immediately and schedule any subsequent steps onto `pending_macro`
                // (even when `delay_ms == 0`, one step per tick) so long/multi-step macros NEVER
                // monopolize the engine lock and Back key cancellation stays responsive at every step!
                self.pending_macro = None;
                let mut queue: VecDeque<MacroStep> = steps.iter().cloned().collect();
                if let Some(first) = queue.pop_front() {
                    self.execute_action_inner(owner_id, &first.action, now_ms, platform, notes)?;
                    if !queue.is_empty() {
                        let delay = u64::from(first.delay_ms.min(10_000));
                        self.pending_macro = Some(PendingMacro {
                            owner_id: owner_id.to_string(),
                            remaining: queue,
                            next_step_at_ms: now_ms.saturating_add(delay),
                        });
                    }
                }
                Ok(())
            }
            Action::CycleProfile => self.cycle_profile(now_ms, platform, notes),
            Action::UiElement {
                application,
                target,
                spec,
            } => platform.run_ui_element(application, *target, spec),
            Action::AppMenu { application, spec } => platform.run_app_menu(application, &spec.path),
            Action::Mouse { target } => {
                if *target == MouseAction::LeftDouble {
                    platform.mouse_double_click()
                } else {
                    platform
                        .mouse_button(*target, true)
                        .and_then(|()| platform.mouse_button(*target, false))
                }
            }
            Action::MouseMove { spec } => {
                if self.mouse_move.is_some() {
                    self.exit_mouse_move(platform, notes);
                    return Ok(());
                }
                let state = self.resolve_mouse_move_state(owner_id, spec)?;
                self.mouse_move = Some(state);
                notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                Ok(())
            }
            Action::MacShortcut { target } => platform.run_mac_shortcut(target),
        }
    }

    fn resolve_mouse_move_state(
        &self,
        owner_id: &str,
        spec: &MouseMoveSpec,
    ) -> Result<MouseMoveState, String> {
        let Some((remote, profile)) = self.active_remote_and_profile() else {
            return Err("当前没有激活的遥控器配置，无法进入鼠标移动模式".to_string());
        };
        let layer = self.active_app_layer(remote, profile);
        let opener_btn = profile
            .buttons
            .iter()
            .find(|b| b.id == owner_id)
            .map(|raw| effective_button(raw, layer));
        let opener_closes_on_tap = opener_btn.as_ref().is_some_and(|b| {
            b.action.is_none() || matches!(b.action, Action::MouseMove { .. })
        });
        let opener_label = opener_btn
            .as_ref()
            .map(|b| b.name.clone())
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| "触发键".to_string());

        let resolve_required = |slot: &str, label: &str| -> Result<(String, String), String> {
            if let Some(id) = spec.bindings.get(slot).map(String::as_str).map(str::trim).filter(|s| !s.is_empty()) {
                if id == owner_id {
                    return Err(format!(
                        "鼠标移动模式的「{label}」不能与触发键相同，请先在设置中修改键位"
                    ));
                }
                let btn = profile.buttons.iter().find(|b| b.id == id).ok_or_else(|| {
                    format!("鼠标移动模式的「{label}」绑定按键不存在，请重新指定键位")
                })?;
                return Ok((btn.id.clone(), btn.name.clone()));
            }
            if !spec.bindings.is_empty() {
                return Err(format!(
                    "鼠标移动模式缺少「{label}」按键绑定，请先补全全部 5 个控制键"
                ));
            }
            let btn = profile
                .buttons
                .iter()
                .find(|b| b.configurable() && b.id != owner_id && b.role.eq_ignore_ascii_case(slot))
                .ok_or_else(|| {
                    format!("未自动识别到「{label}」按键，请在「设置鼠标控制键」里手动指定")
                })?;
            Ok((btn.id.clone(), btn.name.clone()))
        };

        let (up_id, _) = resolve_required("up", "上")?;
        let (down_id, _) = resolve_required("down", "下")?;
        let (left_id, _) = resolve_required("left", "左")?;
        let (right_id, _) = resolve_required("right", "右")?;
        let (ok_id, ok_name) = resolve_required("ok", "确定")?;

        let control_ids = [
            up_id.as_str(),
            down_id.as_str(),
            left_id.as_str(),
            right_id.as_str(),
            ok_id.as_str(),
        ];
        let mut seen = BTreeSet::new();
        for id in control_ids {
            if !seen.insert(id) {
                return Err("鼠标移动模式的 5 个控制键不能重复绑定同一个按键".to_string());
            }
        }

        let back_btn = spec
            .bindings
            .get("back")
            .map(String::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .and_then(|id| {
                if seen.contains(id) {
                    None
                } else {
                    profile.buttons.iter().find(|b| b.id == id)
                }
            })
            .or_else(|| {
                profile.buttons.iter().find(|b| {
                    b.configurable()
                        && b.id != owner_id
                        && !seen.contains(b.id.as_str())
                        && crate::overlays::is_back_role(b)
                })
            });

        Ok(MouseMoveState {
            opener_id: owner_id.to_string(),
            opener_closes_on_tap,
            up_id,
            down_id,
            left_id,
            right_id,
            ok_id,
            back_id: back_btn.map(|b| b.id.clone()),
            opener_label,
            ok_label: if ok_name.trim().is_empty() {
                "确定".to_string()
            } else {
                ok_name
            },
            back_label: back_btn
                .map(|b| b.name.clone())
                .filter(|s| !s.trim().is_empty())
                .unwrap_or_default(),
            dir_up: false,
            dir_down: false,
            dir_left: false,
            dir_right: false,
            left_held: false,
            move_started_ms: 0,
            last_step_ms: 0,
            rem_x: 0.0,
            rem_y: 0.0,
        })
    }

    fn cycle_profile(
        &mut self,
        now_ms: u64,
        platform: &dyn PlatformBackend,
        notes: &mut Vec<UiNotification>,
    ) -> Result<(), String> {
        let Some(remote) = self.library.active_remote() else {
            return Ok(());
        };
        if remote.profiles.len() < 2 {
            return Ok(());
        }
        let cur_idx = remote
            .profiles
            .iter()
            .position(|p| p.id == remote.active_profile_id)
            .unwrap_or(0);
        let next_idx = (cur_idx + 1) % remote.profiles.len();
        let next_id = remote.profiles[next_idx].id.clone();
        let next_name = remote.profiles[next_idx].name.clone();

        // Refuse profile cycling when `load_error` is active (e.g. malformed IPC reload, R8-19)
        // AND persist candidate BEFORE mutating in-memory state or emitting success toast (R7-02)!
        if let Some(ref err) = self.load_error {
            return Err(format!(
                "切换配置方案失败（原配置文件存在读取错误，请先修复或备份恢复）：{err}"
            ));
        }
        let mut candidate = self.library.clone();
        if let Some(remote_mut) = candidate.active_remote_mut() {
            remote_mut.active_profile_id = next_id.clone();
        }
        let new_fp = candidate
            .save_to_dir_if_unchanged(
                &self.config_dir,
                Some(platform.platform_name()),
                self.disk_fingerprint.as_deref(),
            )
            .map_err(|e| format!("切换配置方案失败（配置已被外部修改）：{e}"))?;
        self.release_all(platform, notes);
        self.library = candidate;
        self.disk_fingerprint = Some(new_fp);
        self.sync_suppression(platform);
        let msg = format!("已切换配置方案：{next_name}");
        notes.push(UiNotification::LibraryChanged);
        notes.push(UiNotification::Toast {
            message: msg.clone(),
            is_error: false,
        });
        self.overlays.show_toast(msg, false, now_ms);
        notes.push(UiNotification::HudChanged(self.hud_snapshot()));
        Ok(())
    }

    fn translate_voice_events(
        &mut self,
        vevs: Vec<VoiceEvent>,
        now_ms: u64,
        notes: &mut Vec<UiNotification>,
    ) {
        for ev in vevs {
            match ev {
                VoiceEvent::Started { owner } => {
                    self.diagnostics.push(DiagnosticEvent::VoiceSession {
                        active: true,
                        frames: 0,
                        gaps: 0,
                        decode_drops: 0,
                        output_drops: 0,
                    });
                    notes.push(UiNotification::VoiceActive { active: true });
                    if self.show_voice_hud_enabled() {
                        let remote_mic = matches!(owner, crate::voice_session::VoiceOwner::RemoteMic);
                        let label = if remote_mic {
                            "正在收音 · 遥控器麦克风".to_string()
                        } else {
                            "正在语音输入 · 电脑麦克风".to_string()
                        };
                        let show_meter = remote_mic && !self.voice.is_usb_mic_session();
                        if self.overlays.show_voice_status(label, remote_mic, show_meter) {
                            notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                        }
                    }
                }
                VoiceEvent::Level(level) => {
                    notes.push(UiNotification::VoiceLevel { level });
                    if self.show_voice_hud_enabled() && self.overlays.update_voice_level(level) {
                        notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    }
                }
                VoiceEvent::Stopped => {
                    self.diagnostics.push(DiagnosticEvent::VoiceSession {
                        active: false,
                        frames: self.voice_frames_sent,
                        gaps: self.voice_gaps,
                        decode_drops: self.voice_decode_drops,
                        output_drops: self.voice_output_drops,
                    });
                    self.voice_last_pcm_ms = None;
                    notes.push(UiNotification::VoiceLevel { level: 0 });
                    notes.push(UiNotification::VoiceActive { active: false });
                    if self.overlays.hide_voice_status() {
                        notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                    }
                }
                VoiceEvent::Notice(message) => {
                    notes.push(UiNotification::Toast {
                        message,
                        is_error: false,
                    });
                }
                VoiceEvent::Expired => {
                    self.diagnostics.push(DiagnosticEvent::VoiceSession {
                        active: false,
                        frames: self.voice_frames_sent,
                        gaps: self.voice_gaps,
                        decode_drops: self.voice_decode_drops,
                        output_drops: self.voice_output_drops,
                    });
                    self.voice_last_pcm_ms = None;
                    let msg = "已达到单次 60 秒录音上限，自动结束本次语音".to_string();
                    notes.push(UiNotification::VoiceLevel { level: 0 });
                    notes.push(UiNotification::VoiceActive { active: false });
                    notes.push(UiNotification::Toast {
                        message: msg.clone(),
                        is_error: false,
                    });
                    self.overlays.show_toast(msg, false, now_ms);
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                }
                VoiceEvent::Error { reason, message } => {
                    self.diagnostics.push(DiagnosticEvent::Error { reason });
                    notes.push(UiNotification::VoiceLevel { level: 0 });
                    notes.push(UiNotification::VoiceActive { active: false });
                    notes.push(UiNotification::Toast {
                        message: message.clone(),
                        is_error: true,
                    });
                    self.overlays.show_toast(message, true, now_ms);
                    notes.push(UiNotification::HudChanged(self.hud_snapshot()));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::platform::{DetectedDevice, PermissionsSnapshot, PickedUiElement};
    use remotehub_core::model::{
        Button, Connection, ConnectionTransport, Profile, UiElementOp, UiElementSpec, VoiceConfig,
    };
    use std::sync::Mutex;

    struct MockPlatform {
        calls: Mutex<Vec<String>>,
        name: &'static str,
    }

    impl Default for MockPlatform {
        fn default() -> Self {
            Self { calls: Mutex::default(), name: "darwin" }
        }
    }

    impl MockPlatform {
        fn record(&self, call: String) -> Result<(), String> {
            self.calls.lock().unwrap().push(call);
            Ok(())
        }
    }

    mod mapping_e2e_tests {
        include!("mapping_e2e_tests.rs");
    }


    impl PlatformBackend for MockPlatform {
        fn platform_name(&self) -> &'static str {
            self.name
        }
        fn send_keys(&self, keys: &[String], down: bool) -> Result<(), String> {
            self.calls.lock().unwrap().push(format!(
                "keys:{}:{}",
                keys.join("+"),
                if down { "down" } else { "up" }
            ));
            Ok(())
        }
        fn tap_keys(&self, keys: &[String]) -> Result<(), String> {
            self.calls
                .lock()
                .unwrap()
                .push(format!("tap:{}", keys.join("+")));
            Ok(())
        }
        fn send_media(&self, op: &str) -> Result<(), String> {
            self.calls.lock().unwrap().push(format!("media:{op}"));
            Ok(())
        }
        fn scroll(&self, up: bool) -> Result<(), String> {
            self.calls
                .lock()
                .unwrap()
                .push(if up { "scroll_up" } else { "scroll_down" }.into());
            Ok(())
        }
        fn mouse_button(&self, button: MouseAction, down: bool) -> Result<(), String> {
            self.record(format!("mouse:{button:?}:{down}"))
        }
        fn mouse_double_click(&self) -> Result<(), String> {
            self.record("mouse:double".into())
        }
        fn move_mouse_delta(&self, dx: i32, dy: i32) -> Result<(), String> {
            self.record(format!("move:{dx},{dy}"))
        }
        fn type_text(&self, text: &str, enter: bool) -> Result<(), String> {
            self.record(format!("text:{text}:{enter}"))
        }
        fn run_common(&self, target: &str) -> Result<(), String> {
            self.calls.lock().unwrap().push(format!("common:{target}"));
            Ok(())
        }
        fn toggle_app(&self, target: &str) -> Result<(), String> {
            self.record(format!("app:{target}"))
        }
        fn open_file(&self, target: &str, app: Option<&str>) -> Result<(), String> {
            self.record(format!("file:{target}:{}", app.unwrap_or("")))
        }
        fn window_op(&self, op: WindowOp) -> Result<(), String> {
            self.record(format!("window:{op:?}"))
        }
        fn run_mac_shortcut(&self, name: &str) -> Result<(), String> {
            self.record(format!("mac:{name}"))
        }
        fn list_mac_shortcuts(&self) -> Vec<String> {
            Vec::new()
        }
        fn run_ui_element(&self, app: &str, op: UiElementOp, spec: &UiElementSpec) -> Result<(), String> {
            self.record(format!("ui:{app}:{op:?}:{}", spec.signature))
        }
        fn pick_ui_element(&self) -> Result<PickedUiElement, String> {
            Err("n/a".into())
        }
        fn run_app_menu(&self, app: &str, path: &[String]) -> Result<(), String> {
            self.record(format!("menu:{app}:{}", path.join("/")))
        }
        fn foreground_app_id(&self) -> Option<String> {
            None
        }
        fn focus_chat_input(&self) -> Result<bool, String> {
            self.calls.lock().unwrap().push("focus_chat".into());
            Ok(true)
        }
        fn audio_start(&self, gain_db: f32, switch: bool) -> Result<(), String> {
            self.calls
                .lock()
                .unwrap()
                .push(format!("audio_start:{gain_db}:{switch}"));
            Ok(())
        }
        fn audio_feed_pcm16k(&self, _: &[u8]) -> Result<(), String> {
            Ok(())
        }
        fn audio_stop(&self) {
            self.calls.lock().unwrap().push("audio_stop".into());
        }
        fn is_virtual_mic_ready(&self) -> bool {
            true
        }
        fn autostart_enabled(&self) -> bool {
            false
        }
        fn set_autostart(&self, _: bool) -> Result<(), String> {
            Ok(())
        }
        fn permissions_status(&self) -> PermissionsSnapshot {
            PermissionsSnapshot {
                accessibility_granted: true,
                input_monitoring_granted: true,
                virtual_mic_installed: true,
                driver_service_installed: false,
                platform: "darwin".into(),
            }
        }
        fn open_permission_settings(&self, _: &str) -> Result<(), String> {
            Ok(())
        }
        fn list_detected_devices(&self) -> Vec<DetectedDevice> {
            Vec::new()
        }
        fn sync_suppressed_keys(&self, _: u16, _: u16, _: &[String]) -> Result<(), String> {
            Ok(())
        }
        fn trigger_exclusive_takeover(&self, _: bool) -> Result<String, String> {
            Ok("ok".into())
        }
    }

    #[test]
    fn hold_repeat_fires_for_repeatable_actions_and_stops_on_release() {
        assert!(is_repeatable_action(&Action::Common {
            target: "volume_up".into()
        }));
        assert!(is_repeatable_action(&Action::Shortcut {
            keys: vec!["down".into()]
        }));
        assert!(!is_repeatable_action(&Action::Common {
            target: "play_pause".into()
        }));

        let tmp = std::env::temp_dir().join(format!("rh-repeat-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let mut eng = RuntimeEngine::new(tmp.clone(), None);
        let plat = MockPlatform::default();
        let lib = RemoteLibrary {
            version: 2,
            active: "r1".into(),
            remotes: vec![Remote {
                id: "r1".into(),
                name: "测试遥控器".into(),
                connections: vec![Connection {
                    transport: ConnectionTransport::Bluetooth,
                    vendor: 0x620A,
                    product: 0x0407,
                    units: Vec::new(),
                    vendor_id_source: None,
                }],
                voice_protocol: None,
                active_profile_id: "p1".into(),
                voice: VoiceConfig::default(),
                profiles: vec![Profile {
                    id: "p1".into(),
                    name: "默认".into(),
                    vendor: 0x620A,
                    product: 0x0407,
                    image: String::new(),
                    version: 1,
                    buttons: vec![Button {
                        id: "b-up".into(),
                        name: "上".into(),
                        trigger: "hid:7:82".into(),
                        extra_triggers: Vec::new(),
                        role: "up".into(),
                        rect: [0.0, 0.0, 0.1, 0.1],
                        action: Action::Common {
                            target: "scroll_up".into(),
                        },
                        double_action: Action::None,
                        long_action: Action::None,
                        raw_packet: None,
                    }],
                    app_layers: Vec::new(),
                }],
            }],
            settings: Default::default(),
        };
        eng.set_library(lib, &plat).unwrap();

        eng.handle_source_event(
            SourceEvent::Key {
                trigger: "hid:7:82".into(),
                down: true,
                raw_packet: None,
            },
            1000,
            &plat,
        );
        assert_eq!(plat.calls.lock().unwrap().len(), 1);
        eng.tick(1300, &plat);
        assert_eq!(plat.calls.lock().unwrap().len(), 1);
        eng.tick(1360, &plat);
        assert_eq!(plat.calls.lock().unwrap().len(), 2);
        eng.tick(1440, &plat);
        assert_eq!(plat.calls.lock().unwrap().len(), 3);
        eng.handle_source_event(
            SourceEvent::Key {
                trigger: "hid:7:82".into(),
                down: false,
                raw_packet: None,
            },
            1460,
            &plat,
        );
        eng.tick(1600, &plat);
        assert_eq!(plat.calls.lock().unwrap().len(), 3);
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn multi_source_status_does_not_clobber_ready_hid_with_waiting_usb() {
        let tmp = std::env::temp_dir().join(format!("rh-status-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let mut eng = RuntimeEngine::new(tmp.clone(), None);
        let plat = MockPlatform::default();

        eng.handle_source_event(
            SourceEvent::StatusChanged(SourceStatus {
                source_id: "macos:iohid".into(),
                transport: TransportKind::OsHid,
                keys: ChannelHealth::Ready,
                voice: ChannelHealth::NotApplicable,
                exclusive_keys: false,
            }),
            100,
            &plat,
        );
        assert!(eng.status.keys_ready());

        eng.handle_source_event(
            SourceEvent::StatusChanged(SourceStatus {
                source_id: "usb:0416:0602".into(),
                transport: TransportKind::UsbDirect,
                keys: ChannelHealth::Unavailable {
                    code: HealthCode::WaitingForDevice,
                    hint: "waiting".into(),
                },
                voice: ChannelHealth::NotApplicable,
                exclusive_keys: false,
            }),
            200,
            &plat,
        );
        assert!(eng.status.keys_ready());
        assert_eq!(eng.status.source_id, "macos:iohid");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn electron_app_id_alias_matches_chat_focus_history_and_layers() {
        assert!(exe_app_id_alias_matches("exe:workbuddy.exe", "exe:workbuddy-app.exe"));
        assert!(exe_app_id_alias_matches("exe:WorkBuddy-app.exe", "exe:workbuddy.exe"));
        assert!(exe_app_id_alias_matches("exe:wechat.exe", "exe:Weixin.exe"));
        assert!(!exe_app_id_alias_matches("exe:workbuddy.exe", "exe:other-app.exe"));
        assert!(!exe_app_id_alias_matches("exe:app.exe", "exe:app-app.exe"));
        assert!(!exe_app_id_alias_matches("com.workbuddy.app", "exe:workbuddy-app.exe"));

        let tmp = std::env::temp_dir().join(format!("rh-electron-alias-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let mut eng = RuntimeEngine::new(tmp.clone(), None);
        eng.chat_focus.enabled = true;
        eng.chat_focus.apps.insert(
            "exe:workbuddy.exe".into(),
            crate::ChatFocusAppEntry {
                name: "WorkBuddy".into(),
                mode: "auto".into(),
                enabled: true,
                spec: None,
                locator: None,
                history_spec: None,
                page_scroll: true,
            },
        );
        // Live foreground is `exe:workbuddy-app.exe` -> matches launcher entry `exe:workbuddy.exe`.
        let matched = eng
            .find_enabled_chat_focus_entry("exe:workbuddy-app.exe")
            .expect("launcher whitelist entry should match Electron *-app.exe foreground");
        assert!(matched.page_scroll);

        // An explicit exact entry with `enabled = false` overrides alias fallback.
        eng.chat_focus.apps.insert(
            "exe:workbuddy-app.exe".into(),
            crate::ChatFocusAppEntry {
                name: "WorkBuddy".into(),
                mode: "auto".into(),
                enabled: false,
                spec: None,
                locator: None,
                history_spec: None,
                page_scroll: false,
            },
        );
        assert!(eng.find_enabled_chat_focus_entry("exe:workbuddy-app.exe").is_none());

        // AppLayer also falls back to Electron `-app.exe` when no exact layer exists.
        let mut voice = VoiceConfig::default();
        voice.app_layers_enabled = true;
        let profile = Profile {
            id: "p1".into(),
            name: "默认".into(),
            vendor: 0x620A,
            product: 0x0407,
            image: String::new(),
            version: 1,
            buttons: Vec::new(),
            app_layers: vec![AppLayer {
                id: "wb".into(),
                app_id: "exe:workbuddy.exe".into(),
                name: "WorkBuddy".into(),
                enabled: true,
                passthrough: false,
                overrides: BTreeMap::new(),
            }],
        };
        let remote = Remote {
            id: "r1".into(),
            name: "测试遥控器".into(),
            connections: Vec::new(),
            voice_protocol: None,
            active_profile_id: "p1".into(),
            voice,
            profiles: vec![profile.clone()],
        };
        eng.foreground_app = Some("exe:workbuddy-app.exe".into());
        let layer = eng
            .active_app_layer(&remote, &profile)
            .expect("app layer configured for launcher exe should activate on *-app.exe");
        assert_eq!(layer.id, "wb");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn usb_0416_0601_windows_status_merge_and_direct_voice_start() {
        use remotehub_core::model::{Connection, ConnectionTransport, VoiceConfig};

        let tmp = std::env::temp_dir().join(format!("rh-0601-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let mut eng = RuntimeEngine::new(tmp.clone(), None);
        let plat = MockPlatform::default();

        let mut voice = VoiceConfig::default();
        voice.mic_source = MicSource::Remote;
        let profile = Profile {
            id: "p0601".into(),
            name: "默认".into(),
            vendor: 0x0416,
            product: 0x0601,
            image: String::new(),
            version: 1,
            buttons: Vec::new(),
            app_layers: Vec::new(),
        };
        let remote = Remote {
            id: "r0601".into(),
            name: "0416:0601 测试".into(),
            connections: vec![Connection {
                transport: ConnectionTransport::Usb,
                vendor: 0x0416,
                product: 0x0601,
                units: Vec::new(),
                vendor_id_source: None,
            }],
            voice_protocol: Some(VoiceProtocolId::Usb04160602),
            active_profile_id: "p0601".into(),
            voice,
            profiles: vec![profile],
        };
        eng.library.remotes = vec![remote];
        eng.library.active = "r0601".into();

        // A receiver taken over by 1.1.x on Windows has only MI_03 on WinUSB: Raw Input still sees
        // the keyboard, but it must not mask the unclaimed MI_04 (Issue #25) with a green status.
        eng.handle_source_event(
            SourceEvent::StatusChanged(SourceStatus {
                source_id: "win:raw_input".into(),
                transport: TransportKind::OsHid,
                keys: ChannelHealth::Ready,
                voice: ChannelHealth::NotApplicable,
                exclusive_keys: false,
            }),
            100,
            &plat,
        );
        eng.handle_source_event_from(
            Some("usb:0416:0601"),
            SourceEvent::StatusChanged(SourceStatus {
                source_id: "usb:0416:0601".into(),
                transport: TransportKind::UsbDirect,
                keys: ChannelHealth::Unavailable {
                    code: HealthCode::DriverInterfaceInactive,
                    hint: "MI_04 needs WinUSB".into(),
                },
                voice: ChannelHealth::Ready,
                exclusive_keys: false,
            }),
            200,
            &plat,
        );
        assert!(!eng.status.keys_ready(), "unclaimed MI_04 must surface");
        assert!(
            matches!(&eng.status.keys, ChannelHealth::Unavailable { hint, .. } if hint.contains("部分按键")),
            "shared Raw Input keys are reported as partial"
        );
        assert!(eng.status.voice_ready());

        // Once MI_04 is claimed on WinUSB as well, keys are exclusive and Ready.
        eng.handle_source_event_from(
            Some("usb:0416:0601"),
            SourceEvent::StatusChanged(SourceStatus {
                source_id: "usb:0416:0601".into(),
                transport: TransportKind::UsbDirect,
                keys: ChannelHealth::Ready,
                voice: ChannelHealth::Ready,
                exclusive_keys: true,
            }),
            300,
            &plat,
        );
        assert!(eng.status.keys_ready());
        assert!(eng.status.exclusive_keys);
        assert!(eng.status.voice_ready());

        // Pressing the physical voice key emits `VoiceStart` directly without a separate HID key.
        let (_cmd, _notes) = eng.handle_source_event_from(
            Some("usb:0416:0601"),
            SourceEvent::VoiceStart,
            400,
            &plat,
        );
        assert!(
            eng.voice.is_active(),
            "0416:0601 VoiceStart must open remote dictation directly without waiting for hid:7:62"
        );
        let _ = eng.handle_source_event_from(
            Some("usb:0416:0601"),
            SourceEvent::VoiceEnd,
            900,
            &plat,
        );
        // Drain tail buffer so trailing syllables finish cleanly.
        let _ = eng.tick(2500, &plat);
        assert!(!eng.voice.is_active());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn passthrough_app_layer_suspends_mapping_and_suppression_until_switched_away() {
        use std::sync::Mutex;

        struct RecordingPlat {
            suppressed: Mutex<Vec<Vec<String>>>,
            taps: Mutex<Vec<Vec<String>>>,
        }
        impl PlatformBackend for RecordingPlat {
            fn platform_name(&self) -> &'static str { "windows" }
            fn send_keys(&self, _: &[String], _: bool) -> Result<(), String> { Ok(()) }
            fn tap_keys(&self, keys: &[String]) -> Result<(), String> {
                self.taps.lock().unwrap().push(keys.to_vec());
                Ok(())
            }
            fn send_media(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn scroll(&self, _: bool) -> Result<(), String> { Ok(()) }
            fn mouse_button(&self, _: MouseAction, _: bool) -> Result<(), String> { Ok(()) }
            fn mouse_double_click(&self) -> Result<(), String> { Ok(()) }
            fn type_text(&self, _: &str, _: bool) -> Result<(), String> { Ok(()) }
            fn run_common(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn toggle_app(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn open_file(&self, _: &str, _: Option<&str>) -> Result<(), String> { Ok(()) }
            fn window_op(&self, _: WindowOp) -> Result<(), String> { Ok(()) }
            fn run_mac_shortcut(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn list_mac_shortcuts(&self) -> Vec<String> { Vec::new() }
            fn run_ui_element(&self, _: &str, _: UiElementOp, _: &UiElementSpec) -> Result<(), String> { Ok(()) }
            fn pick_ui_element(&self) -> Result<PickedUiElement, String> { Err("n/a".into()) }
            fn run_app_menu(&self, _: &str, _: &[String]) -> Result<(), String> { Ok(()) }
            fn foreground_app_id(&self) -> Option<String> { None }
            fn focus_chat_input(&self) -> Result<bool, String> { Ok(true) }
            fn audio_start(&self, _: f32, _: bool) -> Result<(), String> { Ok(()) }
            fn audio_feed_pcm16k(&self, _: &[u8]) -> Result<(), String> { Ok(()) }
            fn audio_stop(&self) {}
            fn is_virtual_mic_ready(&self) -> bool { true }
            fn autostart_enabled(&self) -> bool { false }
            fn set_autostart(&self, _: bool) -> Result<(), String> { Ok(()) }
            fn permissions_status(&self) -> PermissionsSnapshot {
                PermissionsSnapshot {
                    accessibility_granted: true,
                    input_monitoring_granted: true,
                    virtual_mic_installed: true,
                    driver_service_installed: true,
                    platform: "windows".into(),
                }
            }
            fn open_permission_settings(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn list_detected_devices(&self) -> Vec<DetectedDevice> { Vec::new() }
            fn sync_suppressed_keys(&self, _: u16, _: u16, triggers: &[String]) -> Result<(), String> {
                self.suppressed.lock().unwrap().push(triggers.to_vec());
                Ok(())
            }
            fn trigger_exclusive_takeover(&self, _: bool) -> Result<String, String> { Ok("ok".into()) }
        }

        let tmp = std::env::temp_dir().join(format!("rh-pt-layer-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let plat = RecordingPlat {
            suppressed: Mutex::new(Vec::new()),
            taps: Mutex::new(Vec::new()),
        };
        let mut eng = RuntimeEngine::new(tmp.clone(), None);
        let btn = Button {
            id: "b-up".into(),
            name: "上".into(),
            trigger: "hid:7:82".into(),
            extra_triggers: Vec::new(),
            role: String::new(),
            rect: [0.0; 4],
            action: Action::Shortcut { keys: vec!["space".into()] },
            double_action: Action::None,
            long_action: Action::None,
            raw_packet: None,
        };
        let profile = Profile {
            id: "p1".into(),
            name: "默认".into(),
            vendor: 0x620A,
            product: 0x0407,
            image: String::new(),
            version: 1,
            buttons: vec![btn],
            app_layers: vec![AppLayer {
                id: "l-mydouyin".into(),
                app_id: "exe:mydouyin.exe".into(),
                name: "MyDouyin".into(),
                enabled: true,
                passthrough: true,
                overrides: BTreeMap::new(),
            }],
        };
        let remote = Remote {
            id: "r1".into(),
            name: "遥控器".into(),
            connections: vec![Connection {
                transport: ConnectionTransport::Bluetooth,
                vendor: 0x620A,
                product: 0x0407,
                units: Vec::new(),
                vendor_id_source: None,
            }],
            voice_protocol: None,
            voice: VoiceConfig::default(),
            active_profile_id: "p1".into(),
            profiles: vec![profile],
        };
        eng.library.remotes = vec![remote];
        eng.library.active = "r1".into();
        eng.sync_suppression(&plat);
        assert_eq!(plat.suppressed.lock().unwrap().last().cloned().unwrap(), vec!["hid:7:82"]);

        // Switch into passthrough app -> suppression cleared and key press ignored
        eng.update_foreground_app_with_platform(Some("exe:mydouyin.exe".into()), &plat);
        assert!(plat.suppressed.lock().unwrap().last().unwrap().is_empty());
        let _ = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:7:82".into(), down: true, raw_packet: None },
            100,
            &plat,
        );
        let _ = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:7:82".into(), down: false, raw_packet: None },
            150,
            &plat,
        );
        assert!(plat.taps.lock().unwrap().is_empty(), "No global action may fire inside a passthrough app layer");

        // Switch back to another app -> suppression restored and mapping fires normally
        eng.update_foreground_app_with_platform(Some("exe:notepad.exe".into()), &plat);
        assert_eq!(plat.suppressed.lock().unwrap().last().cloned().unwrap(), vec!["hid:7:82"]);
        let _ = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:7:82".into(), down: true, raw_packet: None },
            300,
            &plat,
        );
        let _ = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:7:82".into(), down: false, raw_packet: None },
            350,
            &plat,
        );
        assert_eq!(plat.taps.lock().unwrap().len(), 1);
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn usb_audio_mic_auto_switches_mic_and_learn_mode_suppresses_any_targeted_remote() {
        use std::sync::Mutex;

        struct UsbMicPlat {
            log: Mutex<Vec<String>>,
            suppressed: Mutex<Vec<(u16, u16, Vec<String>)>>,
        }
        impl PlatformBackend for UsbMicPlat {
            fn platform_name(&self) -> &'static str { "darwin" }
            fn send_keys(&self, keys: &[String], down: bool) -> Result<(), String> {
                self.log.lock().unwrap().push(format!("keys:{}:{down}", keys.join("+")));
                Ok(())
            }
            fn tap_keys(&self, keys: &[String]) -> Result<(), String> {
                self.log.lock().unwrap().push(format!("tap:{}", keys.join("+")));
                Ok(())
            }
            fn send_media(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn scroll(&self, _: bool) -> Result<(), String> { Ok(()) }
            fn mouse_button(&self, _: MouseAction, _: bool) -> Result<(), String> { Ok(()) }
            fn mouse_double_click(&self) -> Result<(), String> { Ok(()) }
            fn type_text(&self, _: &str, _: bool) -> Result<(), String> { Ok(()) }
            fn run_common(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn toggle_app(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn open_file(&self, _: &str, _: Option<&str>) -> Result<(), String> { Ok(()) }
            fn window_op(&self, _: WindowOp) -> Result<(), String> { Ok(()) }
            fn run_mac_shortcut(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn list_mac_shortcuts(&self) -> Vec<String> { Vec::new() }
            fn run_ui_element(&self, _: &str, _: UiElementOp, _: &UiElementSpec) -> Result<(), String> { Ok(()) }
            fn pick_ui_element(&self) -> Result<PickedUiElement, String> { Err("n/a".into()) }
            fn run_app_menu(&self, _: &str, _: &[String]) -> Result<(), String> { Ok(()) }
            fn foreground_app_id(&self) -> Option<String> { None }
            fn focus_chat_input(&self) -> Result<bool, String> { Ok(true) }
            fn audio_start(&self, _: f32, _: bool) -> Result<(), String> {
                Err("virtual mic must not be required for usb_audio_mic".into())
            }
            fn audio_start_usb_mic(&self, v: u16, p: u16, switch_def: bool) -> Result<(), String> {
                self.log.lock().unwrap().push(format!("usb_mic_start:{v:04X}:{p:04X}:{switch_def}"));
                Ok(())
            }
            fn has_usb_audio_mic(&self, v: u16, p: u16) -> bool {
                (v, p) == (0x1915, 0x1025)
            }
            fn audio_feed_pcm16k(&self, _: &[u8]) -> Result<(), String> { Ok(()) }
            fn audio_stop(&self) {
                self.log.lock().unwrap().push("usb_mic_stop".into());
            }
            fn is_virtual_mic_ready(&self) -> bool { false }
            fn autostart_enabled(&self) -> bool { false }
            fn set_autostart(&self, _: bool) -> Result<(), String> { Ok(()) }
            fn permissions_status(&self) -> PermissionsSnapshot {
                PermissionsSnapshot {
                    accessibility_granted: true,
                    input_monitoring_granted: true,
                    virtual_mic_installed: false,
                    driver_service_installed: true,
                    platform: "darwin".into(),
                }
            }
            fn open_permission_settings(&self, _: &str) -> Result<(), String> { Ok(()) }
            fn list_detected_devices(&self) -> Vec<DetectedDevice> { Vec::new() }
            fn sync_suppressed_keys(&self, v: u16, p: u16, triggers: &[String]) -> Result<(), String> {
                self.suppressed.lock().unwrap().push((v, p, triggers.to_vec()));
                Ok(())
            }
            fn trigger_exclusive_takeover(&self, _: bool) -> Result<String, String> { Ok("ok".into()) }
        }

        let tmp = std::env::temp_dir().join(format!("rh-usbmic-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let plat = UsbMicPlat {
            log: Mutex::new(Vec::new()),
            suppressed: Mutex::new(Vec::new()),
        };
        let mut eng = RuntimeEngine::new(tmp.clone(), None);

        // 1. Entering learn mode targeted at 1915:1025 MUST suppress dictation/volume/media keys
        let _ = eng.set_learn_mode_for(
            true,
            Some(LearnTarget {
                vendor: Some(0x1915),
                product: Some(0x1025),
                transport: Some("usb".into()),
                ble_address: None,
                source_id: None,
            }),
            &plat,
        );
        let sup = plat.suppressed.lock().unwrap().last().cloned().unwrap();
        assert_eq!((sup.0, sup.1), (0x1915, 0x1025));
        assert!(sup.2.iter().any(|t| t == "hid:12:207"), "macOS dictation key must be suppressed during learn");
        assert!(sup.2.iter().any(|t| t == "hid:12:233"), "volume up must be suppressed during learn");
        let _ = eng.set_learn_mode_for(false, None, &plat);

        // 2. Pressing the learned voice key on a 1915:1025 remote switches to USB mic without virtual mic
        let voice_btn = Button {
            id: "b-voice".into(),
            name: "语音".into(),
            trigger: "hid:12:207".into(),
            extra_triggers: Vec::new(),
            role: "voice".into(),
            rect: [0.0; 4],
            action: Action::Voice,
            double_action: Action::None,
            long_action: Action::None,
            raw_packet: None,
        };
        let mut voice_cfg = VoiceConfig::default();
        voice_cfg.mic_source = remotehub_core::model::MicSource::Remote;
        voice_cfg.trigger_keys = vec!["ralt".into()];
        voice_cfg.trigger_mode = remotehub_core::model::TriggerMode::Hold;
        voice_cfg.record_mode = RecordMode::Hold;
        let profile = Profile {
            id: "p1".into(),
            name: "默认".into(),
            vendor: 0x1915,
            product: 0x1025,
            image: String::new(),
            version: 1,
            buttons: vec![voice_btn],
            app_layers: Vec::new(),
        };
        let remote = Remote {
            id: "r-usbmic".into(),
            name: "USB Composite Device".into(),
            connections: vec![Connection {
                transport: ConnectionTransport::Usb,
                vendor: 0x1915,
                product: 0x1025,
                units: Vec::new(),
                vendor_id_source: None,
            }],
            voice_protocol: Some(VoiceProtocolId::UsbAudioMic),
            voice: voice_cfg,
            active_profile_id: "p1".into(),
            profiles: vec![profile],
        };
        eng.library.remotes = vec![remote];
        eng.library.active = "r-usbmic".into();
        let _ = eng.refresh_status(&plat);
        assert!(
            eng.status.voice_ready(),
            "standard USB-mic remote must report voice Ready when OS exposes its UAC mic"
        );

        let (_, start_notes) = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:12:207".into(), down: true, raw_packet: None },
            1000,
            &plat,
        );
        assert!(
            start_notes.iter().any(|n| matches!(
                n,
                UiNotification::HudChanged(crate::overlays::HudSnapshot::VoiceStatus {
                    remote_mic: true,
                    show_meter: false,
                    ..
                })
            )),
            "standard USB-mic HUD must hide the dead level meter since audio bypasses the app"
        );
        let _ = eng.handle_source_event(
            SourceEvent::Key { trigger: "hid:12:207".into(), down: false, raw_packet: None },
            2500,
            &plat,
        );
        assert_eq!(
            *plat.log.lock().unwrap(),
            vec![
                "usb_mic_start:1915:1025:true",
                "keys:ralt:true",
                "keys:ralt:false",
                "usb_mic_stop",
            ]
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
