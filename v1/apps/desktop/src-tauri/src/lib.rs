//! Live Tauri v2 desktop backend wiring `remotehub-runtime` + platform HALs + `nusb` + OS HID + CLI IPC.

mod phone_remote_cmds;
mod updater;

use remotehub_ble_hci_direct::{
    BleBondStore, BleDiscoveredPeer, BleDongleCollector, BlePeerInfo, DiscoveredBtDongle,
    scan_usb_bt_dongles_readonly,
};
use remotehub_core::diagnostics::DiagnosticEvent;
use remotehub_core::model::{
    Action, ImportSummary, Remote, RemoteBackupBundle, RemoteLibrary, all_common_actions,
    atomic_write, commit_library_and_chat_focus_checked, parse_import_json,
};
use remotehub_core::nine_key::PinyinDictionary;
use remotehub_core::photo::{Point2, rectify_rgba8};
use remotehub_core::protocols::{
    RECEIVER_0416_0601, RECEIVER_0416_0602, VoiceProtocolId, is_usb_0416_receiver,
};
use remotehub_core::source::{ChannelHealth, SourceEvent, TransportKind};
#[cfg(any(target_os = "macos", target_os = "windows"))]
use remotehub_core::system_ble_voice::{SYSTEM_BLE_SOURCE_ID, SystemBleVoiceEvent};
use remotehub_core::updater::{
    MAX_PRE_UPDATE_BACKUPS, ReleaseInfo, UpdatePreferences, build_pre_update_backup_filename,
    prune_old_backups, validate_update_url,
};
use remotehub_runtime::{
    AppMenuEntry, AudioOutputDeviceInfo, ChatFocusConfig, CliIpcResponse, CliIpcServer,
    DetectedDevice, HudSnapshot, LaunchableAppInfo, LearnTarget, PermissionsSnapshot,
    PickedUiElement, PlatformBackend, RunningAppInfo, RuntimeEngine, UiNotification,
    Usb0416Collector,
};
use serde::Serialize;
use serde_json::json;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU16, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

/// Lock that survives a panic elsewhere: a thread that panicked while holding the engine lock
/// must not take every later key press and window command down with it (std poisons the mutex
/// and each `lock().unwrap()` would panic in turn). The panic itself is in `logs/panic.log`.
trait LockOk<T> {
    fn lock_ok(&self) -> MutexGuard<'_, T>;
}

impl<T> LockOk<T> for Mutex<T> {
    fn lock_ok(&self) -> MutexGuard<'_, T> {
        self.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

/// Append every panic (thread, message, source location) to `<config>/logs/panic.log`, capped
/// at 256 KiB, then run the default hook. Panic messages carry no key or voice content.
fn install_panic_log(config_dir: &std::path::Path) {
    let dir = config_dir.join("logs");
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        let thread = std::thread::current().name().unwrap_or("unnamed").to_string();
        let path = dir.join("panic.log");
        let _ = std::fs::create_dir_all(&dir);
        if std::fs::metadata(&path).is_ok_and(|m| m.len() >= 256 * 1024) {
            let _ = std::fs::rename(&path, path.with_extension("log.1"));
        }
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
            use std::io::Write;
            let _ = f.write_all(
                format!("{ts} v{} thread={thread} {info}\n", env!("CARGO_PKG_VERSION")).as_bytes(),
            );
        }
        default_hook(info);
    }));
}
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tauri::menu::{CheckMenuItem, Menu, MenuItem, PredefinedMenuItem, Submenu};
use tauri::tray::{MouseButton, MouseButtonState, TrayIconBuilder, TrayIconEvent};
use tauri::{AppHandle, Emitter, LogicalSize, Manager, RunEvent, State, WebviewWindowBuilder, WindowEvent};
use updater::{
    DownloadedUpdate, UpdateCheckResult, UpdateProgressEvent, UpdateSettingsSnapshot,
    fetch_update_check, launch_installer, make_settings_snapshot, open_folder_or_url,
    sha256_of_file, stream_download_and_verify,
};

#[cfg(target_os = "macos")]
type SystemBleVoice = remotehub_hal_macos::MacBleVoice;
#[cfg(target_os = "macos")]
type SystemBleVoiceHandle = remotehub_hal_macos::MacBleVoiceHandle;
#[cfg(target_os = "windows")]
type SystemBleVoice = remotehub_hal_windows::WinBleVoice;
#[cfg(target_os = "windows")]
type SystemBleVoiceHandle = remotehub_hal_windows::WinBleVoiceHandle;

const BUILTIN_REMOTE_PHOTO_PNG: &[u8] = include_bytes!("../../src/assets/remote-tv.png");

struct LiveRuntime {
    engine: Arc<Mutex<RuntimeEngine>>,
    platform: Arc<dyn PlatformBackend>,
    phone_remote: Arc<remotehub_phone_remote::Server>,
    usb_collector: Mutex<Option<Arc<Usb0416Collector>>>,
    #[cfg(target_os = "macos")]
    mac_helper: Mutex<Option<Arc<remotehub_hal_macos::MacHelperCollector>>>,
    ble_collector: Mutex<Option<Arc<BleDongleCollector>>>,
    /// Voice of a remote paired to the computer's own Bluetooth (ATV Voice over CoreBluetooth
    /// or WinRT GATT).
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    system_ble_voice: Mutex<Option<Arc<SystemBleVoice>>>,
    /// 补键组件 client (Windows): keys Windows drops, recovered by the BthPort ETW service.
    #[cfg(target_os = "windows")]
    win_etw_keys: Mutex<Option<Arc<remotehub_hal_windows::EtwKeys>>>,
    /// 补键组件: keys macOS drops, recovered from the Bluetooth log.
    #[cfg(target_os = "macos")]
    mac_btle_keys: Mutex<Option<Arc<remotehub_hal_macos::BtleLogKeys>>>,
    #[cfg(target_os = "macos")]
    mac_hid: Mutex<Option<remotehub_hal_macos::MacHidSharedReader>>,
    #[cfg(target_os = "windows")]
    win_hid: Mutex<Option<Arc<remotehub_hal_windows::WinRawInputReader>>>,
    #[cfg(target_os = "linux")]
    linux_hid: Mutex<Option<Arc<remotehub_hal_linux::LinuxEvdevReader>>>,
    voice_dispatch_gate: Arc<Mutex<u64>>,
    stop_flag: Arc<AtomicBool>,
    quitting: Arc<AtomicBool>,
    paused: Arc<AtomicBool>,
    update_cancel: Arc<AtomicBool>,
    update_in_flight: Arc<AtomicBool>,
    checked_release: Mutex<Option<ReleaseInfo>>,
    downloaded_update: Mutex<Option<DownloadedUpdate>>,
    /// Resolved UI locale hint sent by the WebView (`0` = unknown/auto, `1` = zh-CN, `2` = en).
    ui_locale_hint: AtomicU8,
    /// Deferred navigation target (`settings`, `phone`, `onboarding`, `update`) queued when the
    /// main WebView is being lazily recreated from hibernated/low-memory state.
    pending_navigate: Mutex<Option<String>>,
    /// Monotonic generation guarding the HUD idle-release timer so rapid voice/HUD reuse cancels
    /// any pending WebView destruction.
    hud_idle_gen: Arc<AtomicU64>,
    epoch: Instant,
}

const HUD_IDLE_RELEASE_SECS: u64 = 30;
const RELEASE_WEBVIEW_SETTING_KEY: &str = "release_webview_on_close";

/// Low-memory mode (cross-platform Windows / macOS / Linux): release WebView windows when closed
/// or idle to drop resident RAM (~350 MB -> ~50 MB on Windows, ~150+ MB saved on macOS/Linux).
/// Enabled by default unless the user explicitly sets `settings.release_webview_on_close = false`.
fn release_webview_on_close_from_settings(
    settings: &serde_json::Map<String, serde_json::Value>,
) -> bool {
    settings
        .get(RELEASE_WEBVIEW_SETTING_KEY)
        .and_then(|v| v.as_bool())
        .unwrap_or(true)
}

fn should_release_webview_on_close(rt: &LiveRuntime) -> bool {
    let eng = rt.engine.lock_ok();
    release_webview_on_close_from_settings(&eng.library.settings)
}

fn window_theme_from_settings(
    settings: &serde_json::Map<String, serde_json::Value>,
) -> Option<tauri::Theme> {
    match settings
        .get("theme")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_ascii_lowercase())
        .as_deref()
    {
        Some("dark") => Some(tauri::Theme::Dark),
        Some("light") => Some(tauri::Theme::Light),
        _ => None,
    }
}

fn main_window_title(en: bool) -> &'static str {
    if en {
        "10RemoteHub · Remotes & Voice"
    } else {
        "10RemoteHub · 遥控器与语音"
    }
}

/// Queue a closure onto the Tauri main event loop via a worker hop so it NEVER re-enters a
/// currently executing `on_window_event` / `on_tray_icon_event` / `on_menu_event` callback
/// (prevents WebView2 COM/message-loop reentrancy on Windows).
fn post_to_main_thread<F>(app: &AppHandle, f: F)
where
    F: FnOnce(AppHandle) + Send + 'static,
{
    let app = app.clone();
    thread::spawn(move || {
        let app_inner = app.clone();
        let _ = app.run_on_main_thread(move || f(app_inner));
    });
}

/// Atomically gate AND enqueue collector voice commands under a single mutex ordered by monotonic
/// `RuntimeEngine::voice_generation` (R6-08): rejects BOTH stale `start` and stale `stop` from
/// older generations and prevents any reordering between generation check and channel enqueue!
fn dispatch_voice_command<F: FnOnce()>(
    gate: &Mutex<u64>,
    vgen: u64,
    active: bool,
    send: F,
) -> bool {
    let mut cur = gate.lock_ok();
    if vgen < *cur || (vgen == *cur && active) {
        return false;
    }
    *cur = vgen;
    send();
    true
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VoiceTarget {
    Usb0416,
    Ble,
    None,
}

fn active_voice_target(eng: &RuntimeEngine) -> VoiceTarget {
    match eng.library.active_remote().and_then(|r| r.voice_protocol) {
        Some(VoiceProtocolId::Usb04160602) => VoiceTarget::Usb0416,
        Some(
            VoiceProtocolId::Fiber0d
            | VoiceProtocolId::AtvVoice
            | VoiceProtocolId::HidMsbc
            | VoiceProtocolId::ThreeModeSbc,
        ) => VoiceTarget::Ble,
        Some(VoiceProtocolId::UsbAudioMic) | None => VoiceTarget::None,
    }
}

/// A BLE remote added before its voice protocol was built in learns it on the next connect: the
/// dongle collector records the recognized protocol in `ble-bonds.json`, and remotes on that peer
/// without a protocol adopt it here (saved like a UI edit, which also binds a fixed voice key).
fn adopt_bonded_ble_voice_protocol(
    eng: &mut RuntimeEngine,
    cfg_dir: &std::path::Path,
    address: &str,
    platform: &dyn PlatformBackend,
) -> Vec<UiNotification> {
    let Ok(store) = BleBondStore::load(&cfg_dir.join("ble-bonds.json")) else {
        return Vec::new();
    };
    let Some(protocol) = store
        .bonds
        .get(&address.to_ascii_uppercase())
        .and_then(|b| b.voice_protocol.as_deref())
        .and_then(VoiceProtocolId::parse)
    else {
        return Vec::new();
    };
    let mut lib = eng.library.clone();
    if !lib.adopt_ble_voice_protocol(address, protocol) {
        return Vec::new();
    }
    eng.set_library_checked(lib, None, platform).unwrap_or_default()
}

#[derive(Debug, Serialize)]
pub struct DiagnosticsBundle {
    pub version: String,
    pub platform: String,
    pub source_status: remotehub_core::source::SourceStatus,
    pub permissions: PermissionsSnapshot,
    pub recent_events: Vec<DiagnosticEvent>,
}

#[derive(Debug, Serialize)]
pub struct CommonActionEntry {
    pub target: String,
    pub name: String,
}

#[derive(Debug, Serialize)]
pub struct RectifyResponse {
    pub width: u32,
    pub height: u32,
    pub rgba: Vec<u8>,
}

#[derive(Debug, Serialize)]
pub struct LibrarySnapshot {
    pub library: RemoteLibrary,
    pub revision: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct ChatFocusSnapshot {
    pub config: ChatFocusConfig,
    pub revision: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct ImportBackupResponse {
    pub library: RemoteLibrary,
    pub summary: ImportSummary,
    pub revision: Option<String>,
}

fn encode_base64(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = if chunk.len() > 1 { u32::from(chunk[1]) } else { 0 };
        let b2 = if chunk.len() > 2 { u32::from(chunk[2]) } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((triple >> 6) & 0x3F) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(triple & 0x3F) as usize] as char
        } else {
            '='
        });
    }
    out
}

fn embed_builtin_photo_if_missing(remotes: &mut [Remote]) {
    let mut cached_b64: Option<String> = None;
    for remote in remotes {
        let uses_receiver = remote
            .connections
            .iter()
            .any(|c| (c.vendor, c.product) == RECEIVER_0416_0602);
        for profile in &mut remote.profiles {
            if profile.image.trim().is_empty()
                && (uses_receiver || (profile.vendor, profile.product) == RECEIVER_0416_0602)
            {
                let b64 = cached_b64
                    .get_or_insert_with(|| encode_base64(BUILTIN_REMOTE_PHOTO_PNG));
                profile.image = b64.clone();
            }
        }
    }
}

fn unix_timestamp_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn default_config_dir() -> PathBuf {
    #[cfg(target_os = "macos")]
    {
        if let Some(home) = std::env::var_os("HOME") {
            return PathBuf::from(home)
                .join("Library")
                .join("Application Support")
                .join("RemoteHub");
        }
    }
    #[cfg(target_os = "windows")]
    {
        if let Some(appdata) = std::env::var_os("LOCALAPPDATA") {
            return PathBuf::from(appdata).join("RemoteHub");
        }
    }
    #[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
    {
        if let Some(xdg) = std::env::var_os("XDG_CONFIG_HOME") {
            return PathBuf::from(xdg).join("RemoteHub");
        }
        if let Some(home) = std::env::var_os("HOME") {
            return PathBuf::from(home).join(".config").join("RemoteHub");
        }
    }
    PathBuf::from(".remotehub")
}

fn create_platform_backend() -> Arc<dyn PlatformBackend> {
    #[cfg(target_os = "macos")]
    {
        Arc::new(remotehub_hal_macos::MacPlatformBackend::new())
    }
    #[cfg(target_os = "windows")]
    {
        Arc::new(remotehub_hal_windows::WinPlatformBackend::new())
    }
    #[cfg(target_os = "linux")]
    {
        Arc::new(remotehub_hal_linux::LinuxPlatformBackend::new())
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
    {
        Arc::new(FallbackPlatform)
    }
}

#[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
struct FallbackPlatform;

#[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
impl PlatformBackend for FallbackPlatform {
    fn platform_name(&self) -> &'static str { "linux" }
    fn send_keys(&self, _: &[String], _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持系统按键注入，请在 macOS / Windows 桌面端运行".into())
    }
    fn tap_keys(&self, _: &[String]) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持系统按键注入，请在 macOS / Windows 桌面端运行".into())
    }
    fn send_media(&self, _: &str) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持媒体键注入".into())
    }
    fn scroll(&self, _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持滚轮注入".into())
    }
    fn mouse_button(&self, _: remotehub_core::model::MouseAction, _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持鼠标注入".into())
    }
    fn mouse_double_click(&self) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持鼠标双击注入".into())
    }
    fn type_text(&self, _: &str, _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持文本输入注入".into())
    }
    fn run_common(&self, _: &str) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持系统常用快捷键动作".into())
    }
    fn toggle_app(&self, _: &str) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持应用切换".into())
    }
    fn open_file(&self, _: &str, _: Option<&str>) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持打开文件动作".into())
    }
    fn window_op(&self, _: remotehub_runtime::WindowOp) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持窗口控制".into())
    }
    fn run_mac_shortcut(&self, _: &str) -> Result<(), String> { Err("仅支持 macOS".into()) }
    fn list_mac_shortcuts(&self) -> Vec<String> { Vec::new() }
    fn run_ui_element(&self, _: &str, _: remotehub_core::model::UiElementOp, _: &remotehub_core::model::UiElementSpec) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持界面控件动作".into())
    }
    fn pick_ui_element(&self) -> Result<remotehub_runtime::PickedUiElement, String> { Err("当前 Linux 桌面端暂不支持界面控件拾取".into()) }
    fn run_app_menu(&self, _: &str, _: &[String]) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持应用菜单命令".into())
    }
    fn foreground_app_id(&self) -> Option<String> { None }
    fn focus_chat_input(&self) -> Result<bool, String> { Ok(false) }
    fn audio_start(&self, _: f32, _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持虚拟麦克风音频输出".into())
    }
    fn audio_feed_pcm16k(&self, _: &[u8]) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持虚拟麦克风音频输出".into())
    }
    fn audio_stop(&self) {}
    fn is_virtual_mic_ready(&self) -> bool { false }
    fn autostart_enabled(&self) -> bool { false }
    fn set_autostart(&self, _: bool) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持自动设置开机自启".into())
    }
    fn permissions_status(&self) -> PermissionsSnapshot {
        PermissionsSnapshot {
            accessibility_granted: false,
            input_monitoring_granted: false,
            virtual_mic_installed: false,
            driver_service_installed: false,
            platform: "linux".into(),
        }
    }
    fn open_permission_settings(&self, _: &str) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持跳转系统权限面板".into())
    }
    fn list_detected_devices(&self) -> Vec<DetectedDevice> { remotehub_runtime::scan_usb_devices_readonly() }
    fn sync_suppressed_keys(&self, _: u16, _: u16, _: &[String]) -> Result<(), String> {
        Err("当前 Linux 桌面端暂不支持系统按键屏蔽".into())
    }
    fn trigger_exclusive_takeover(&self, _: bool) -> Result<String, String> {
        Err("当前 Linux 桌面端暂不支持驱动接管".into())
    }
}

fn load_bundled_dictionary(app: &AppHandle) -> Option<Arc<PinyinDictionary>> {
    if let Ok(res_dir) = app.path().resource_dir() {
        let p = res_dir.join("resources").join("pinyin-simp-dictionary.txt");
        if let Ok(dict) = PinyinDictionary::from_path(&p) {
            return Some(Arc::new(dict));
        }
        let p2 = res_dir.join("pinyin-simp-dictionary.txt");
        if let Ok(dict) = PinyinDictionary::from_path(&p2) {
            return Some(Arc::new(dict));
        }
    }
    #[cfg(debug_assertions)]
    {
        let dev_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("resources")
            .join("pinyin-simp-dictionary.txt");
        PinyinDictionary::from_path(&dev_path).ok().map(Arc::new)
    }
    #[cfg(not(debug_assertions))]
    {
        None
    }
}

fn active_preferred_ble_address(lib: &RemoteLibrary) -> Option<String> {
    let remote = lib.active_remote()?;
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

fn active_ble_toggle_mode(lib: &RemoteLibrary) -> bool {
    lib.active_remote().is_some_and(|r| {
        r.voice.record_mode == remotehub_core::model::RecordMode::Toggle
    })
}

fn active_ble_use_remote_mic(lib: &RemoteLibrary) -> bool {
    lib.active_remote().is_some_and(|r| {
        r.voice.mic_source == remotehub_core::model::MicSource::Remote && r.supports_remote_mic()
    })
}

fn sync_preferred_ble_remote(lib: &RemoteLibrary, ble_slot: &Mutex<Option<Arc<BleDongleCollector>>>) {
    if let Some(ble) = ble_slot.lock_ok().as_ref() {
        // Always propagate Option (including None when switching to a non-BLE or unpinned remote)
        // and keep BLE protocol Toggle/Hold mode AND mic_source synced with active remote settings.
        ble.set_preferred_address(active_preferred_ble_address(lib));
        ble.set_toggle_mode(active_ble_toggle_mode(lib));
        ble.set_use_remote_mic(active_ble_use_remote_mic(lib));
    }
}

/// Feed a key recovered by the 补键组件 to the engine like any OS HID key.
#[cfg(any(target_os = "macos", target_os = "windows"))]
fn feed_recovered_key(app: &AppHandle, ev: SourceEvent) {
    let rt = app.state::<LiveRuntime>();
    let now_ms = rt.epoch.elapsed().as_millis() as u64;
    let (voice_cmd, vgen, notes) = {
        let mut eng = rt.engine.lock_ok();
        let (vc, ns) = eng.handle_source_event(ev, now_ms, rt.platform.as_ref());
        let force_stop = eng.take_pending_collector_voice_stop();
        let cmd = if force_stop { Some(false) } else { vc };
        (cmd, eng.voice_generation(), ns)
    };
    if let Some(active) = voice_cmd {
        dispatch_voice_to_collectors(&rt, vgen, active);
    }
    emit_notifications(app, notes);
}

#[cfg(any(target_os = "macos", target_os = "windows"))]
enum VoiceTraceKind {
    Start,
    End,
    Pcm(usize),
    Other,
}

/// Per-take counters of the computer's own Bluetooth voice link for `logs/voice.log`.
#[cfg(any(target_os = "macos", target_os = "windows"))]
#[derive(Default)]
struct VoiceTrace {
    start_ms: u64,
    chunks: u32,
    bytes: usize,
    /// Chunks that arrived while the engine had no take (their audio goes nowhere).
    idle_chunks: u32,
    first_idle_ms: Option<u64>,
}

#[cfg(any(target_os = "macos", target_os = "windows"))]
static VOICE_TRACE: Mutex<Option<VoiceTrace>> = Mutex::new(None);

/// Local voice log (`<config>/logs/voice.log`, capped at 512 KiB): when a take of the system
/// Bluetooth link starts and ends, how much audio arrived, how much of it found no take, and
/// the engine's output counters. Counts and times only, never audio.
#[cfg(any(target_os = "macos", target_os = "windows"))]
fn trace_system_ble_voice(
    now_ms: u64,
    kind: VoiceTraceKind,
    busy: bool,
    voice_cmd: Option<bool>,
    stopped_session: Option<String>,
    take_duration_ms: u64,
) {
    let mut lines = Vec::new();
    {
        let mut guard = VOICE_TRACE.lock_ok();
        match kind {
            VoiceTraceKind::Start => {
                if let Some(t) = guard.take() {
                    lines.push(format!("start while previous take open (chunks={})", t.chunks));
                }
                *guard = Some(VoiceTrace {
                    start_ms: now_ms,
                    ..VoiceTrace::default()
                });
                lines.push(format!("ble start busy={busy}"));
            }
            VoiceTraceKind::Pcm(len) => {
                let t = guard.get_or_insert_with(|| VoiceTrace {
                    start_ms: now_ms,
                    ..VoiceTrace::default()
                });
                t.chunks += 1;
                t.bytes += len;
                if !busy {
                    t.idle_chunks += 1;
                    if t.first_idle_ms.is_none() {
                        t.first_idle_ms = Some(now_ms.saturating_sub(t.start_ms));
                        lines.push(format!("audio without a take after {} ms (chunk {})", now_ms.saturating_sub(t.start_ms), t.chunks));
                    }
                }
            }
            VoiceTraceKind::End => {
                let t = guard.take().unwrap_or_default();
                lines.push(format!(
                    "ble end after {} ms chunks={} audio_ms={} idle_chunks={} busy={busy}",
                    now_ms.saturating_sub(t.start_ms),
                    t.chunks,
                    t.bytes / 32,
                    t.idle_chunks
                ));
            }
            VoiceTraceKind::Other => {}
        }
        if let Some(active) = voice_cmd {
            let at = guard.as_ref().map_or(0, |t| now_ms.saturating_sub(t.start_ms));
            lines.push(format!("link command active={active} at {at} ms"));
        }
        if let Some(session) = stopped_session {
            let at = guard
                .as_ref()
                .map_or(take_duration_ms, |t| now_ms.saturating_sub(t.start_ms));
            lines.push(format!("take stopped at {at} ms {session}"));
        }
    }
    if lines.is_empty() {
        return;
    }
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs_f64())
        .unwrap_or(0.0);
    let dir = default_config_dir().join("logs");
    let path = dir.join("voice.log");
    let _ = std::fs::create_dir_all(&dir);
    if std::fs::metadata(&path).is_ok_and(|m| m.len() >= 512 * 1024) {
        let _ = std::fs::rename(&path, path.with_extension("log.1"));
    }
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
        use std::io::Write;
        let text: String = lines.iter().map(|l| format!("{ts:.3} {l}\n")).collect();
        let _ = f.write_all(text.as_bytes());
    }
}

/// Runtime side of the computer's own Bluetooth voice link (both platforms).
#[cfg(any(target_os = "macos", target_os = "windows"))]
fn on_system_ble_voice_event(
    app: &AppHandle,
    ev: SystemBleVoiceEvent,
    voice: Option<&SystemBleVoiceHandle>,
) {
    let rt = app.state::<LiveRuntime>();
    match ev {
        SystemBleVoiceEvent::Source(ev) => {
            let now_ms = rt.epoch.elapsed().as_millis() as u64;
            let kind = match &ev {
                SourceEvent::VoiceStart => VoiceTraceKind::Start,
                SourceEvent::VoiceEnd => VoiceTraceKind::End,
                SourceEvent::VoicePcm16k(pcm) => VoiceTraceKind::Pcm(pcm.len()),
                _ => VoiceTraceKind::Other,
            };
            let (voice_cmd, vgen, target, notes, busy, last_session, started_at_ms) = {
                let mut eng = rt.engine.lock_ok();
                let (vc, ns) =
                    eng.handle_source_event_from(Some(SYSTEM_BLE_SOURCE_ID), ev, now_ms, rt.platform.as_ref());
                let force_stop = eng.take_pending_collector_voice_stop();
                let cmd = if force_stop { Some(false) } else { vc };
                let last_session = eng.diagnostics.snapshot().into_iter().rev().find_map(|d| match d {
                    DiagnosticEvent::VoiceSession { frames, gaps, decode_drops, output_drops, .. } => {
                        Some(format!("frames={frames} gaps={gaps} decode_drops={decode_drops} output_drops={output_drops}"))
                    }
                    _ => None,
                });
                (cmd, eng.voice_generation(), active_voice_target(&eng), ns, eng.voice_busy(), last_session, eng.voice_started_at_ms())
            };
            let stopped = notes
                .iter()
                .any(|n| matches!(n, UiNotification::VoiceActive { active: false }));
            let dur_ms = if started_at_ms > 0 { now_ms.saturating_sub(started_at_ms) } else { 0 };
            trace_system_ble_voice(now_ms, kind, busy, voice_cmd, stopped.then_some(last_session).flatten(), dur_ms);
            if let (Some(active), Some(vh)) = (voice_cmd, voice) {
                if !active || target == VoiceTarget::Ble {
                    dispatch_voice_command(&rt.voice_dispatch_gate, vgen, active, || {
                        vh.set_voice_active(active);
                    });
                }
            }
            emit_notifications(app, notes);
        }
        // A saved remote paired to the system with this PnP ID speaks ATV Voice: record it (like
        // the dongle does) and re-sync the link to its settings.
        SystemBleVoiceEvent::Pnp { vendor, product } => {
            SYSTEM_ATV_SEEN.lock_ok().insert((vendor, product));
            let notes = {
                let mut eng = rt.engine.lock_ok();
                let mut lib = eng.library.clone();
                if lib.adopt_system_ble_voice_protocol(vendor, product, VoiceProtocolId::AtvVoice) {
                    let notes = eng
                        .set_library_checked(lib, None, rt.platform.as_ref())
                        .unwrap_or_default();
                    sync_system_ble_voice(&eng.library, &rt);
                    notes
                } else {
                    Vec::new()
                }
            };
            emit_notifications(app, notes);
        }
        SystemBleVoiceEvent::VoiceKey => {
            if SYSTEM_BLE_LEARN.load(Ordering::SeqCst) {
                log_learn("learned atv:voice (built-in Bluetooth)".into());
                // A press and its release, apart, so the add dialog sees both.
                for down in [true, false] {
                    if !down {
                        thread::sleep(Duration::from_millis(150));
                    }
                    emit_notifications(
                        app,
                        vec![UiNotification::LearnedKey {
                            trigger: ATV_VOICE_KEY_TRIGGER.into(),
                            down,
                            raw_packet: None,
                        }],
                    );
                }
            }
        }
        SystemBleVoiceEvent::Peripheral(_) => {}
        SystemBleVoiceEvent::Notice(message) => {
            emit_notifications(app, vec![UiNotification::Toast { message, is_error: true }]);
        }
    }
}

/// The remote the computer's own Bluetooth link is connected to: identifier and PnP VID:PID.
/// The 补键组件 follows it once both are known; its native key presses silence recovered twins.
#[cfg(any(target_os = "macos", target_os = "windows"))]
static SYSTEM_BLE_PEER: Mutex<(Option<String>, Option<(u16, u16)>)> = Mutex::new((None, None));

#[cfg(target_os = "macos")]
fn update_system_ble_peer(
    keys: &remotehub_hal_macos::BtleLogKeysHandle,
    f: impl FnOnce(&mut (Option<String>, Option<(u16, u16)>)),
) {
    let target = {
        let mut peer = SYSTEM_BLE_PEER.lock_ok();
        f(&mut peer);
        match &*peer {
            (Some(id), Some((vendor, product))) => Some(remotehub_hal_macos::BtleLogTarget {
                peripheral: id.clone(),
                vendor: *vendor,
                product: *product,
            }),
            _ => None,
        }
    };
    keys.set_target(target);
}

/// Learned trigger for an ATV Voice remote's voice key heard over the computer's own Bluetooth.
#[cfg(any(target_os = "macos", target_os = "windows"))]
const ATV_VOICE_KEY_TRIGGER: &str = "atv:voice";

/// An add flow is testing a remote paired to the Mac's own Bluetooth: its voice key may be the
/// only signal that arrives (the OS drops every key report of some remotes).
#[cfg(any(target_os = "macos", target_os = "windows"))]
static SYSTEM_BLE_LEARN: AtomicBool = AtomicBool::new(false);
/// VID:PID of the Bluetooth remote an add flow is testing.
#[cfg(any(target_os = "macos", target_os = "windows"))]
static SYSTEM_BLE_LEARN_PAIR: Mutex<Option<(u16, u16)>> = Mutex::new(None);
/// VID:PIDs whose built-in Bluetooth connection exposed the ATV Voice service this run. One
/// `2717:32B8` batch (system name `RC001`) speaks ATV Voice instead of HID mSBC and needs no dongle.
#[cfg(any(target_os = "macos", target_os = "windows"))]
static SYSTEM_ATV_SEEN: Mutex<std::collections::BTreeSet<(u16, u16)>> =
    Mutex::new(std::collections::BTreeSet::new());

/// Open the Mac's own Bluetooth voice link only while the remote in use needs it (or an add flow
/// tests a Bluetooth remote), so other remotes never trigger the Bluetooth permission prompt.
#[cfg(any(target_os = "macos", target_os = "windows"))]
fn sync_system_ble_voice(lib: &RemoteLibrary, state: &LiveRuntime) {
    if let Some(v) = state.system_ble_voice.lock_ok().as_ref() {
        // Several connected remotes may expose the voice service: keep the one under test, or
        // else the one in use.
        let wanted = SYSTEM_BLE_LEARN_PAIR.lock_ok().or_else(|| {
            lib.active_remote().and_then(|r| {
                r.connections
                    .iter()
                    .find(|c| c.is_system_bluetooth())
                    .map(|c| (c.vendor, c.product))
            })
        });
        v.set_wanted(wanted);
        v.set_modes(active_ble_toggle_mode(lib), active_ble_use_remote_mic(lib));
        v.set_enabled(
            SYSTEM_BLE_LEARN.load(Ordering::SeqCst)
                || lib.active_remote().is_some_and(|r| r.wants_system_ble_voice()),
        );
    }
}

/// An add flow is testing the `0416:0602` receiver (learn mode aimed at it, or at any device).
static RECEIVER_LEARN_WANTED: AtomicBool = AtomicBool::new(false);

/// Only the remote in use is talked to: the USB receiver is opened while the active remote uses
/// it, or while an add flow tests it, and released otherwise.
fn receiver_wanted(lib: &RemoteLibrary) -> bool {
    RECEIVER_LEARN_WANTED.load(Ordering::SeqCst)
        || lib.active_remote().is_some_and(|r| {
            r.connections.iter().any(|c| {
                c.transport == remotehub_core::model::ConnectionTransport::Usb
                    && is_usb_0416_receiver(c.vendor, c.product)
            })
        })
}

#[cfg(target_os = "macos")]
fn sync_receiver_wanted(lib: &RemoteLibrary, state: &LiveRuntime) {
    if let Some(mh) = state.mac_helper.lock_ok().as_ref() {
        mh.set_wanted(receiver_wanted(lib));
    }
}

fn active_hid_connections(lib: &RemoteLibrary) -> Vec<remotehub_core::model::Connection> {
    lib.active_remote()
        .map(|r| r.connections.clone())
        .unwrap_or_default()
}

// ---------------------------------------------------------------------------
// HUD window layout (v0.3.1 input_overlays placement): the window always takes the size the HUD
// page measures for its content (no clipping) and is placed by `hud_placement` on the screen
// that holds the focused input — voice status top-right, nine-key under the caret, panels
// centred. The input anchor is read once when a HUD kind opens, so typing never makes it jump.
// ---------------------------------------------------------------------------

#[derive(Default)]
struct HudLayoutState {
    kind: &'static str,
    anchor: remotehub_runtime::InputAnchor,
    prefs: Option<serde_json::Value>,
    sizes: std::collections::HashMap<&'static str, (f64, f64)>,
    config_dir: Option<PathBuf>,
}

fn hud_layout_state() -> &'static Mutex<HudLayoutState> {
    static STATE: OnceLock<Mutex<HudLayoutState>> = OnceLock::new();
    STATE.get_or_init(|| Mutex::new(HudLayoutState::default()))
}

fn hud_kind(snap: &HudSnapshot) -> &'static str {
    match snap {
        HudSnapshot::Hidden => "",
        HudSnapshot::Grid { .. } => "grid",
        HudSnapshot::NineKey { .. } => "nine_key",
        HudSnapshot::CheatSheet { .. } => "cheat_sheet",
        HudSnapshot::AppSwitcher => "app_switcher",
        HudSnapshot::VoiceStatus { .. } => "voice_status",
        HudSnapshot::MouseMove { .. } => "mouse_move",
        HudSnapshot::Toast { .. } => "toast",
    }
}

fn hud_kind_from_str(kind: &str) -> &'static str {
    match kind {
        "grid" => "grid",
        "nine_key" => "nine_key",
        "cheat_sheet" => "cheat_sheet",
        "app_switcher" => "app_switcher",
        "voice_status" => "voice_status",
        "mouse_move" => "mouse_move",
        "toast" => "toast",
        _ => "",
    }
}

/// First-frame estimate until the HUD page reports its measured size.
fn default_hud_size(kind: &str) -> (f64, f64) {
    match kind {
        "grid" | "cheat_sheet" => (560.0, 480.0),
        "nine_key" => (480.0, 180.0),
        "app_switcher" => (460.0, 120.0),
        "voice_status" => (300.0, 96.0),
        "mouse_move" => (340.0, 118.0),
        _ => (460.0, 90.0),
    }
}

/// Logical work area (`[x, y, w, h]`, menu bar / Dock excluded) of the screen holding the
/// input anchor, else the mouse pointer, else the primary screen.
fn hud_work_area(app: &AppHandle, anchor: &remotehub_runtime::InputAnchor) -> Option<[f64; 4]> {
    let monitors = app.available_monitors().ok()?;
    let logical = |m: &tauri::Monitor| {
        let sf = m.scale_factor();
        let p = m.position();
        let sz = m.size();
        [p.x as f64 / sf, p.y as f64 / sf, sz.width as f64 / sf, sz.height as f64 / sf]
    };
    let work = |m: &tauri::Monitor| {
        let sf = m.scale_factor();
        let wa = m.work_area();
        [
            wa.position.x as f64 / sf,
            wa.position.y as f64 / sf,
            wa.size.width as f64 / sf,
            wa.size.height as f64 / sf,
        ]
    };
    let contains = |r: [f64; 4], x: f64, y: f64| x >= r[0] && x < r[0] + r[2] && y >= r[1] && y < r[1] + r[3];
    if let Some(r) = anchor.caret.or(anchor.field).or(anchor.window) {
        let (cx, cy) = (r[0] + r[2] / 2.0, r[1] + r[3] / 2.0);
        if let Some(m) = monitors.iter().find(|m| contains(logical(m), cx, cy)) {
            return Some(work(m));
        }
    }
    if let Ok(cursor) = app.cursor_position() {
        if let Some(m) = monitors.iter().find(|m| {
            let p = m.position();
            let sz = m.size();
            contains(
                [p.x as f64, p.y as f64, sz.width as f64, sz.height as f64],
                cursor.x,
                cursor.y,
            )
        }) {
            return Some(work(m));
        }
    }
    app.primary_monitor().ok().flatten().map(|m| work(&m))
}

/// Size and place the HUD; returns the chosen top-left point (logical) when a screen was found.
fn place_hud(app: &AppHandle, hud: &tauri::WebviewWindow, st: &HudLayoutState) -> Option<(f64, f64)> {
    let (w, h) = st.sizes.get(st.kind).copied().unwrap_or_else(|| default_hud_size(st.kind));
    let _ = hud.set_size(LogicalSize::new(w, h));
    let Some(area) = hud_work_area(app, &st.anchor) else {
        let _ = hud.center();
        return None;
    };
    let (position, fallback) =
        remotehub_runtime::overlays::hud_placement_with(st.kind, st.prefs.as_ref());
    let (x, y) = remotehub_runtime::overlays::hud_position(
        area,
        w,
        h,
        position,
        fallback,
        st.anchor.field,
        st.anchor.caret,
    );
    let _ = hud.set_position(tauri::LogicalPosition::new(x, y));
    Some((x, y))
}

/// Local add-flow log (`<config>/logs/learn.log`, capped at 512 KiB): when learn mode turns on
/// and off and every key event it delivered, so "I had to press several times before the test
/// press was recognised" (2026-11-27, `620A:0407`) shows whether presses arrived at all.
fn log_learn(line: String) {
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs_f64())
        .unwrap_or(0.0);
    let dir = default_config_dir().join("logs");
    let path = dir.join("learn.log");
    let _ = std::fs::create_dir_all(&dir);
    if std::fs::metadata(&path).is_ok_and(|m| m.len() >= 512 * 1024) {
        let _ = std::fs::rename(&path, path.with_extension("log.1"));
    }
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
        use std::io::Write;
        // One write per line: learn mode is toggled from several threads at once, and a
        // multi-part `writeln!` let their lines interleave and lose each other.
        let _ = f.write_all(format!("{ts:.3} {line}\n").as_bytes());
    }
}

/// Local HUD placement log (`<config>/logs/hud.log`, capped at 512 KiB): what the caret lookup
/// saw and where an input-anchored HUD went, so "it always shows in the corner" can be traced.
fn log_hud_placement(
    config_dir: PathBuf,
    kind: &'static str,
    anchor: remotehub_runtime::InputAnchor,
    placed: Option<(f64, f64)>,
) {
    std::thread::spawn(move || {
        #[cfg(target_os = "macos")]
        let seen = remotehub_hal_macos::mac_ax::mac_focused_input_debug();
        #[cfg(not(target_os = "macos"))]
        let seen = String::new();
        let fmt = |r: Option<[f64; 4]>| {
            r.map_or_else(|| "-".to_string(), |r| format!("{:.0},{:.0},{:.0}x{:.0}", r[0], r[1], r[2], r[3]))
        };
        let ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs_f64())
            .unwrap_or(0.0);
        let line = format!(
            "{ts:.3} {kind} field={} caret={} window={} placed={} {seen}\n",
            fmt(anchor.field),
            fmt(anchor.caret),
            fmt(anchor.window),
            placed.map_or_else(|| "center".to_string(), |(x, y)| format!("{x:.0},{y:.0}")),
        );
        let dir = config_dir.join("logs");
        let path = dir.join("hud.log");
        let _ = std::fs::create_dir_all(&dir);
        if std::fs::metadata(&path).is_ok_and(|m| m.len() >= 512 * 1024) {
            let _ = std::fs::rename(&path, path.with_extension("log.1"));
        }
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
            use std::io::Write;
            let _ = f.write_all(line.as_bytes());
        }
    });
}

fn ensure_hud_window_on_main(app: &AppHandle) -> Option<tauri::WebviewWindow> {
    if let Some(hud) = app.get_webview_window("hud") {
        return Some(hud);
    }
    let mut cfg = app
        .config()
        .app
        .windows
        .iter()
        .find(|w| w.label == "hud")?
        .clone();
    cfg.create = true;
    cfg.visible = false;
    match WebviewWindowBuilder::from_config(app, &cfg).and_then(|b| b.build()) {
        Ok(hud) => {
            let _ = hud.set_ignore_cursor_events(true);
            #[cfg(target_os = "macos")]
            let _ = hud.set_visible_on_all_workspaces(true);
            refresh_tray_menu(app);
            Some(hud)
        }
        Err(e) => {
            eprintln!("[10RemoteHub] lazy-create hud window failed: {e}");
            None
        }
    }
}

fn schedule_hud_idle_release(app: &AppHandle, idle_gen: u64) {
    let rt = app.state::<LiveRuntime>();
    let stop_flag = Arc::clone(&rt.stop_flag);
    let hud_idle_gen = Arc::clone(&rt.hud_idle_gen);
    let app_bg = app.clone();
    let _ = thread::Builder::new()
        .name("remotehub-hud-idle-reaper".to_string())
        .spawn(move || {
            let deadline = Instant::now() + Duration::from_secs(HUD_IDLE_RELEASE_SECS);
            while Instant::now() < deadline {
                if stop_flag.load(Ordering::Relaxed)
                    || hud_idle_gen.load(Ordering::SeqCst) != idle_gen
                {
                    return;
                }
                thread::sleep(Duration::from_millis(400));
            }
            if stop_flag.load(Ordering::Relaxed)
                || hud_idle_gen.load(Ordering::SeqCst) != idle_gen
            {
                return;
            }
            let rt_now = app_bg.state::<LiveRuntime>();
            if !should_release_webview_on_close(&rt_now) {
                return;
            }
            let app_inner = app_bg.clone();
            let _ = app_bg.run_on_main_thread(move || {
                let st = hud_layout_state().lock_ok();
                if !st.kind.is_empty() {
                    return;
                }
                drop(st);
                if let Some(hud) = app_inner.get_webview_window("hud") {
                    let _ = hud.destroy();
                }
            });
        });
}

fn release_idle_hud_now(app: &AppHandle) {
    post_to_main_thread(app, |app_h| {
        let st = hud_layout_state().lock_ok();
        if !st.kind.is_empty() {
            return;
        }
        drop(st);
        if let Some(hud) = app_h.get_webview_window("hud") {
            let _ = hud.destroy();
        }
    });
}

fn sync_hud_window(app: &AppHandle, snap: &HudSnapshot) {
    let kind = hud_kind(snap);
    let rt = app.state::<LiveRuntime>();
    if kind.is_empty() {
        {
            let mut st = hud_layout_state().lock_ok();
            st.kind = "";
        }
        if let Some(hud) = app.get_webview_window("hud") {
            let _ = hud.hide();
            if should_release_webview_on_close(&rt) {
                let idle_gen = rt.hud_idle_gen.fetch_add(1, Ordering::SeqCst) + 1;
                schedule_hud_idle_release(app, idle_gen);
            }
        }
        return;
    }

    // Cancel any pending HUD idle destroy because the HUD is active again.
    rt.hud_idle_gen.fetch_add(1, Ordering::SeqCst);

    let already_open_same_kind = {
        let mut st = hud_layout_state().lock_ok();
        if st.kind == kind && app.get_webview_window("hud").is_some() {
            true
        } else {
            st.kind = kind;
            // try_lock: never wait on the engine from a notification path.
            if let Ok(eng) = rt.engine.try_lock() {
                st.prefs = eng.library.settings.get("input_overlays").cloned();
                st.config_dir = Some(eng.config_dir.clone());
            }
            st.anchor = rt.platform.focused_input_anchor();
            false
        }
    };
    if already_open_same_kind {
        return;
    }

    if let Some(hud) = app.get_webview_window("hud") {
        let st = hud_layout_state().lock_ok();
        let placed = place_hud(app, &hud, &st);
        if matches!(kind, "nine_key" | "voice_status") {
            if let Some(dir) = st.config_dir.clone() {
                log_hud_placement(dir, kind, st.anchor, placed);
            }
        }
        let _ = hud.set_always_on_top(true);
        // Grid cells accept mouse clicks (parity with 0.3.2); every other HUD is click-through.
        let _ = hud.set_ignore_cursor_events(kind != "grid");
        let _ = hud.show();
        return;
    }

    // Lazy-create HUD window on the main event loop when first needed.
    post_to_main_thread(app, move |app_h| {
        let st = hud_layout_state().lock_ok();
        if st.kind.is_empty() {
            return;
        }
        let active_kind = st.kind;
        let anchor = st.anchor;
        let config_dir = st.config_dir.clone();
        drop(st);
        let Some(hud) = ensure_hud_window_on_main(&app_h) else {
            return;
        };
        let st = hud_layout_state().lock_ok();
        if st.kind != active_kind {
            return;
        }
        let placed = place_hud(&app_h, &hud, &st);
        if matches!(active_kind, "nine_key" | "voice_status") {
            if let Some(dir) = config_dir {
                log_hud_placement(dir, active_kind, anchor, placed);
            }
        }
        let _ = hud.set_always_on_top(true);
        let _ = hud.set_ignore_cursor_events(active_kind != "grid");
        let _ = hud.show();
    });
}

static WAV_TEST_RUNNING: AtomicBool = AtomicBool::new(false);
static WAV_TEST_STOP: AtomicBool = AtomicBool::new(false);

/// Voice page path test (v0.3.1「高级：选择 WAV 文件测试」): play a WAV file into the virtual
/// microphone in real time, with the active remote's output device, gain and input routing,
/// emitting the same level meter as a live session. Returns the clip length in seconds.
#[tauri::command(async)]
fn start_wav_test(app: AppHandle, state: State<'_, LiveRuntime>, wav: Vec<u8>) -> Result<f64, String> {
    if WAV_TEST_RUNNING.swap(true, Ordering::SeqCst) {
        return Err("已有一段录音正在测试，请先停止".to_string());
    }
    let fail = |e: String| {
        WAV_TEST_RUNNING.store(false, Ordering::SeqCst);
        Err(e)
    };
    let (cfg, busy) = {
        let eng = state.engine.lock_ok();
        (eng.library.active_remote().map(|r| r.voice.clone()), eng.voice_busy())
    };
    if busy {
        return fail("正在语音输入，结束后再测试".to_string());
    }
    let Some(cfg) = cfg else {
        return fail("请先添加遥控器".to_string());
    };
    let pcm = match remotehub_runtime::decode_wav_to_pcm16k(&wav) {
        Ok(p) => remotehub_runtime::apply_gain_db(&p, cfg.gain_db),
        Err(e) => return fail(e),
    };
    let switch_default_input = cfg.input_routing != remotehub_core::model::InputRouting::Fixed;
    let out_dev = cfg.output_device.trim().to_string();
    let platform = Arc::clone(&state.platform);
    if let Err(e) = platform.audio_start_with_device(
        0.0,
        switch_default_input,
        (!out_dev.is_empty()).then_some(out_dev.as_str()),
    ) {
        return fail(format!("虚拟麦克风未就绪：{e}"));
    }
    WAV_TEST_STOP.store(false, Ordering::SeqCst);
    let seconds = pcm.len() as f64 / 32_000.0;
    let app_bg = app.clone();
    std::thread::spawn(move || {
        let frame = std::time::Duration::from_millis(20);
        let mut next = std::time::Instant::now();
        let mut n = 0usize;
        for chunk in pcm.chunks(640) {
            if WAV_TEST_STOP.load(Ordering::SeqCst) {
                break;
            }
            let _ = platform.audio_feed_pcm16k(chunk);
            if n % 3 == 0 {
                let level = remotehub_runtime::pcm_level_percent(chunk);
                let _ = app_bg.emit("remotehub://event", &UiNotification::VoiceLevel { level });
            }
            n += 1;
            next += frame;
            if let Some(wait) = next.checked_duration_since(std::time::Instant::now()) {
                std::thread::sleep(wait);
            }
        }
        platform.audio_stop();
        let stopped = WAV_TEST_STOP.swap(false, Ordering::SeqCst);
        WAV_TEST_RUNNING.store(false, Ordering::SeqCst);
        let _ = app_bg.emit("remotehub://event", &UiNotification::VoiceLevel { level: 0 });
        emit_notifications(
            &app_bg,
            vec![UiNotification::Toast {
                message: if stopped {
                    "已停止录音测试".to_string()
                } else {
                    "录音测试播放完毕：请看识别软件是否写出了文字".to_string()
                },
                is_error: false,
            }],
        );
    });
    Ok(seconds)
}

#[tauri::command(async)]
fn stop_wav_test() {
    if WAV_TEST_RUNNING.load(Ordering::SeqCst) {
        WAV_TEST_STOP.store(true, Ordering::SeqCst);
    }
}

/// 「检查虚拟声卡」: a test tone through the active remote's output device, listened for on the
/// virtual mic's recording side (Windows: CABLE Input → CABLE Output).
#[tauri::command(async)]
fn check_virtual_mic(state: State<'_, LiveRuntime>) -> Result<remotehub_runtime::VirtualMicCheck, String> {
    if WAV_TEST_RUNNING.load(Ordering::SeqCst) {
        return Err("录音测试进行中，结束后再检查".into());
    }
    let out_dev = {
        let eng = state.engine.lock_ok();
        if eng.voice_busy() {
            return Err("正在语音输入，结束后再检查".into());
        }
        eng.library
            .active_remote()
            .map(|r| r.voice.output_device.trim().to_string())
            .unwrap_or_default()
    };
    state
        .platform
        .check_virtual_mic((!out_dev.is_empty()).then_some(out_dev.as_str()))
}

/// Folders whose `*.log` files go into an exported report: the app's own logs, on macOS the
/// privileged helper's `capture.log`, and on Windows the Bluetooth voice link (Roaming) and
/// 补键组件 service (ProgramData).
fn log_dirs() -> Vec<PathBuf> {
    #[allow(unused_mut)]
    let mut dirs = vec![default_config_dir().join("logs")];
    #[cfg(target_os = "macos")]
    {
        dirs.push(PathBuf::from("/Library/Logs/10RemoteHub"));
    }
    #[cfg(target_os = "windows")]
    {
        if let Some(roaming) = std::env::var_os("APPDATA") {
            dirs.push(PathBuf::from(roaming).join("RemoteHub").join("logs"));
        }
        if let Some(data) = std::env::var_os("ProgramData") {
            dirs.push(PathBuf::from(data).join("10RemoteHub"));
        }
    }
    dirs
}

/// Show `path` in the file manager (selected when it is a file).
fn reveal_path(path: &std::path::Path) {
    #[cfg(target_os = "windows")]
    {
        use std::os::windows::process::CommandExt;
        // explorer wants `/select,"<path>"` verbatim (Command's own quoting breaks it).
        let arg = if path.is_file() { format!("/select,\"{}\"", path.display()) } else { format!("\"{}\"", path.display()) };
        let _ = std::process::Command::new("explorer.exe").raw_arg(arg).spawn();
    }
    #[cfg(target_os = "macos")]
    let _ = std::process::Command::new("/usr/bin/open")
        .args(if path.is_file() { vec!["-R".into(), path.to_path_buf()] } else { vec![path.to_path_buf()] })
        .spawn();
    #[cfg(all(not(target_os = "windows"), not(target_os = "macos")))]
    let _ = std::process::Command::new("xdg-open")
        .arg(if path.is_file() { path.parent().unwrap_or(path) } else { path })
        .spawn();
}

/// 「导出日志」: diagnostics plus the tail of every log, in one text file on the desktop (no
/// audio, no typed or recognised text). Returns its path.
#[tauri::command(async)]
fn export_logs(app: AppHandle, state: State<'_, LiveRuntime>) -> Result<String, String> {
    let text = log_report(state, "10RemoteHub 诊断日志", String::new());
    save_report(&app, "日志", &text)
}

/// Diagnostics and the tail of every log under `title`, with `extra` (already headed) in between.
fn log_report(state: State<'_, LiveRuntime>, title: &str, extra: String) -> String {
    const TAIL_BYTES: u64 = 256 * 1024;
    let bundle = get_diagnostics_bundle(state);
    let mut text = format!(
        "{title}\n版本 {}  平台 {}  导出时间（Unix）{}\n内容：诊断状态与各日志末尾，不含录音、输入或识别出的文字。\n\n{extra}== 诊断状态 ==\n{}\n",
        bundle.version,
        bundle.platform,
        unix_timestamp_now(),
        serde_json::to_string_pretty(&bundle).unwrap_or_default()
    );
    let mut files: Vec<PathBuf> = log_dirs()
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.flatten().map(|e| e.path()))
        .filter(|p| {
            let name = p.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
            name.ends_with(".log") || name.ends_with(".log.1")
        })
        .collect();
    files.sort();
    for path in files {
        let Ok(bytes) = std::fs::read(&path) else { continue };
        let start = bytes.len().saturating_sub(TAIL_BYTES as usize);
        text.push_str(&format!("\n== {}（末尾 {} 字节）==\n", path.display(), bytes.len() - start));
        text.push_str(&String::from_utf8_lossy(&bytes[start..]));
    }
    text
}

/// Save a report as `10RemoteHub-<kind>-<time>.txt` on the desktop and show it; returns its path.
fn save_report(app: &AppHandle, kind: &str, text: &str) -> Result<String, String> {
    let dir = app
        .path()
        .desktop_dir()
        .or_else(|_| app.path().download_dir())
        .map_err(|e| format!("找不到桌面文件夹：{e}"))?;
    let path = dir.join(format!("10RemoteHub-{kind}-{}.txt", unix_timestamp_now()));
    std::fs::write(&path, text).map_err(|e| format!("保存日志失败：{e}"))?;
    reveal_path(&path);
    Ok(path.display().to_string())
}

#[derive(Serialize)]
struct SignalRecordingProgress {
    elapsed_ms: u64,
    lines: usize,
}

/// 「录一段给开发者」: start recording what the remotes send (keys and their raw bytes, voice
/// stream events; audio only counted).
#[tauri::command(async)]
fn start_signal_recording(state: State<'_, LiveRuntime>) {
    let now_ms = state.epoch.elapsed().as_millis() as u64;
    state.engine.lock_ok().start_signal_recording(now_ms);
}

#[tauri::command(async)]
fn signal_recording_progress(state: State<'_, LiveRuntime>) -> Option<SignalRecordingProgress> {
    let now_ms = state.epoch.elapsed().as_millis() as u64;
    state
        .engine
        .lock_ok()
        .signal_recording_progress(now_ms)
        .map(|(elapsed_ms, lines)| SignalRecordingProgress { elapsed_ms, lines })
}

/// Stop recording; `save` writes the recording plus the usual log report to the desktop and
/// returns its path, otherwise it is discarded.
#[tauri::command(async)]
fn finish_signal_recording(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    save: bool,
) -> Result<Option<String>, String> {
    let now_ms = state.epoch.elapsed().as_millis() as u64;
    let lines = state.engine.lock_ok().finish_signal_recording(now_ms);
    let Some(lines) = lines.filter(|_| save) else {
        return Ok(None);
    };
    let recorded = format!("== 录下的遥控器信号（{} 行）==\n{}\n\n", lines.len(), lines.join("\n"));
    let text = log_report(state, "10RemoteHub 按键录制", recorded);
    save_report(&app, "按键录制", &text).map(Some)
}

/// 「打开日志位置」.
#[tauri::command(async)]
fn open_logs_dir() {
    let dir = default_config_dir().join("logs");
    let _ = std::fs::create_dir_all(&dir);
    reveal_path(&dir);
}

/// 「录下遥控器的声音」 is on (troubleshooting; off again after a restart).
static VOICE_TAKE_RECORDING: AtomicBool = AtomicBool::new(false);

fn voice_takes_dir() -> PathBuf {
    default_config_dir().join("logs").join("voice-takes")
}

/// Switch 「录下遥控器的声音」 on or off; returns whether it is on now.
#[tauri::command(async)]
fn set_voice_take_recording(state: State<'_, LiveRuntime>, enabled: bool) -> Result<bool, String> {
    let supported = state.platform.set_voice_take_recording(enabled.then(voice_takes_dir));
    if enabled && !supported {
        return Err("当前系统暂不支持录下遥控器的声音".into());
    }
    VOICE_TAKE_RECORDING.store(enabled && supported, Ordering::SeqCst);
    Ok(enabled && supported)
}

/// Battery level of each connected remote that reports one (saved remote id → percent).
#[tauri::command(async)]
fn remote_batteries(state: State<'_, LiveRuntime>) -> std::collections::BTreeMap<String, u8> {
    state.engine.lock_ok().battery_levels()
}

#[tauri::command(async)]
fn voice_take_recording() -> bool {
    VOICE_TAKE_RECORDING.load(Ordering::SeqCst)
}

#[tauri::command(async)]
fn open_voice_takes_dir() {
    let dir = voice_takes_dir();
    let _ = std::fs::create_dir_all(&dir);
    reveal_path(&dir);
}

/// The HUD page reports the measured size of its content; resize and re-place the window.
#[tauri::command(async)]
fn hud_report_size(app: AppHandle, kind: String, width: f64, height: f64) {
    let kind = hud_kind_from_str(&kind);
    if kind.is_empty() || !(width.is_finite() && height.is_finite()) || width < 40.0 || height < 24.0 {
        return;
    }
    let size = (width.min(900.0).ceil(), height.min(760.0).ceil());
    let mut st = hud_layout_state().lock_ok();
    if st.sizes.get(kind) == Some(&size) {
        return;
    }
    st.sizes.insert(kind, size);
    if st.kind == kind {
        if let Some(hud) = app.get_webview_window("hud") {
            let _ = place_hud(&app, &hud, &st);
        }
    }
}

fn dispatch_notifications_sync(app: &AppHandle, notes: Vec<UiNotification>) {
    for note in notes {
        if let UiNotification::HudChanged(ref snap) = note {
            sync_hud_window(app, snap);
        }
        if let UiNotification::LearnedKey { ref trigger, down, ref raw_packet } = note {
            log_learn(format!(
                "key {trigger} {} from {}",
                if down { "down" } else { "up" },
                raw_packet.as_ref().map_or_else(
                    || "-".to_string(),
                    |p| format!("{}:{:04X}:{:04X}", p.transport, p.vendor, p.product)
                ),
            ));
        }
        let library_changed = matches!(note, UiNotification::LibraryChanged);
        let _ = app.emit("remotehub://event", &note);
        if library_changed {
            refresh_tray_menu(app);
        }
    }
}

/// Decouple UI notification delivery (HUD WebView lazy-recreation, AX anchor lookup, Tauri event
/// emission, tray refresh) from hardware collector threads (macOS `helper_ipc`, Windows/Linux
/// `usb_0416`, BLE/HID). Rebuilding a WebView after low-memory idle release can take >2s on Intel
/// Macs or loaded Windows machines; running notifications on a dedicated FIFO worker guarantees
/// collector sockets keep draining without hitting IPC write timeouts.
fn ui_notifier_tx() -> &'static std::sync::mpsc::Sender<(AppHandle, Vec<UiNotification>)> {
    static TX: OnceLock<std::sync::mpsc::Sender<(AppHandle, Vec<UiNotification>)>> =
        OnceLock::new();
    TX.get_or_init(|| {
        let (tx, rx) = std::sync::mpsc::channel::<(AppHandle, Vec<UiNotification>)>();
        let _ = thread::Builder::new()
            .name("remotehub-ui-notifier".to_string())
            .spawn(move || {
                while let Ok((app, notes)) = rx.recv() {
                    dispatch_notifications_sync(&app, notes);
                }
            });
        tx
    })
}

fn emit_notifications(app: &AppHandle, notes: Vec<UiNotification>) {
    if notes.is_empty() {
        return;
    }
    if ui_notifier_tx().send((app.clone(), notes)).is_err() {
        // Fallback only if worker thread unexpectedly exited.
        eprintln!("[10RemoteHub] ui-notifier channel closed");
    }
}

/// macOS: the Dock icon is shown only while the main window is open. With the window closed the
/// app is a menu-bar-only accessory that keeps mapping; quitting is from the tray or Dock menu
/// (v0.3.1 icons.py `setActivationPolicy_(0 if visible else 1)`, OPERATIONS.md).
#[cfg(target_os = "macos")]
fn set_dock_visible(app: &AppHandle, visible: bool) {
    let policy = if visible {
        tauri::ActivationPolicy::Regular
    } else {
        tauri::ActivationPolicy::Accessory
    };
    if let Err(e) = app.set_activation_policy(policy) {
        eprintln!("[10RemoteHub] activation policy: {e}");
    }
}

#[cfg(target_os = "windows")]
fn fit_main_window_to_screen(app: &AppHandle) {
    const FRAME: f64 = 40.0;
    let Some(w) = app.get_webview_window("main") else {
        return;
    };
    let monitor = w
        .current_monitor()
        .ok()
        .flatten()
        .or_else(|| w.primary_monitor().ok().flatten());
    let Some(m) = monitor else {
        return;
    };
    let scale = m.scale_factor().max(0.5);
    let area = m.work_area();
    let avail_w = f64::from(area.size.width) / scale - 16.0;
    let avail_h = f64::from(area.size.height) / scale - FRAME;
    if avail_w >= 1280.0 && avail_h >= 840.0 {
        return;
    }
    let min_w = avail_w.clamp(720.0, 1160.0);
    let min_h = avail_h.clamp(460.0, 700.0);
    let width = avail_w.clamp(min_w, 1280.0);
    let height = avail_h.clamp(min_h, 840.0);
    let _ = w.set_min_size(Some(tauri::LogicalSize::new(min_w, min_h)));
    let _ = w.set_size(tauri::LogicalSize::new(width, height));
    let x = f64::from(area.position.x) + ((avail_w + 16.0 - width) / 2.0).max(0.0) * scale;
    let y = f64::from(area.position.y) + 4.0 * scale;
    let _ = w.set_position(tauri::PhysicalPosition::new(x as i32, y as i32));
}

fn ensure_main_window_on_main(app: &AppHandle) -> Option<tauri::WebviewWindow> {
    if let Some(win) = app.get_webview_window("main") {
        #[cfg(target_os = "macos")]
        set_dock_visible(app, true);
        let _ = win.unminimize();
        let _ = win.show();
        let _ = win.set_focus();
        return Some(win);
    }
    let mut cfg = app
        .config()
        .app
        .windows
        .iter()
        .find(|w| w.label == "main")?
        .clone();
    cfg.create = true;
    cfg.visible = false;
    let rt = app.state::<LiveRuntime>();
    let (en, theme) = {
        let lib = rt.engine.lock_ok().library.clone();
        (
            is_english_ui(&rt, &lib),
            window_theme_from_settings(&lib.settings),
        )
    };
    cfg.title = main_window_title(en).to_string();
    let mut builder = match WebviewWindowBuilder::from_config(app, &cfg) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("[10RemoteHub] main window config failed: {e}");
            return None;
        }
    };
    if let Some(t) = theme {
        builder = builder.theme(Some(t));
    }
    match builder.build() {
        Ok(win) => {
            #[cfg(target_os = "windows")]
            fit_main_window_to_screen(app);
            #[cfg(target_os = "macos")]
            set_dock_visible(app, true);
            let _ = win.show();
            let _ = win.set_focus();
            refresh_tray_menu(app);
            Some(win)
        }
        Err(e) => {
            eprintln!("[10RemoteHub] lazy-create main window failed: {e}");
            None
        }
    }
}

fn show_main_window(app: &AppHandle) {
    if let Some(win) = app.get_webview_window("main") {
        #[cfg(target_os = "macos")]
        set_dock_visible(app, true);
        let _ = win.unminimize();
        let _ = win.show();
        let _ = win.set_focus();
        return;
    }
    post_to_main_thread(app, |app_h| {
        let _ = ensure_main_window_on_main(&app_h);
    });
}

/// Immediately destroy the main WebView (unless an in-app update download is running) and any
/// currently hidden HUD WebView so the OS reclaims WebView2 / WebKit memory (~200-300 MB) while
/// keeping all background remote/voice/tray services running uninterrupted.
fn release_webview_memory_now(app: &AppHandle) -> bool {
    let rt = app.state::<LiveRuntime>();
    if rt.update_in_flight.load(Ordering::Relaxed) {
        return false;
    }
    post_to_main_thread(app, |app_h| {
        let rt_inner = app_h.state::<LiveRuntime>();
        if rt_inner.update_in_flight.load(Ordering::Relaxed) {
            return;
        }
        if let Some(win) = app_h.get_webview_window("main") {
            let _ = win.destroy();
        }
        {
            let st = hud_layout_state().lock_ok();
            let hud_hidden = st.kind.is_empty();
            drop(st);
            if hud_hidden {
                if let Some(hud) = app_h.get_webview_window("hud") {
                    let _ = hud.destroy();
                }
            }
        }
        #[cfg(target_os = "macos")]
        set_dock_visible(&app_h, false);
        refresh_tray_menu(&app_h);
    });
    true
}

// ---------------------------------------------------------------------------
// Tray / menu-bar menu (v0.3.1 window.py `_build_tray_menu` parity)
// ---------------------------------------------------------------------------

const TRAY_ID: &str = "remotehub-tray";

/// Ask the main window to navigate (settings tab, onboarding, update check).
/// When the main WebView was released (low-memory mode), queue the target in `pending_navigate`
/// so the newly created window picks it up right after React mounts without losing the event.
fn emit_navigate(app: &AppHandle, target: &str) {
    if app.get_webview_window("main").is_some() {
        show_main_window(app);
        let _ = app.emit("remotehub://navigate", json!({ "target": target }));
    } else {
        let rt = app.state::<LiveRuntime>();
        *rt.pending_navigate.lock_ok() = Some(target.to_string());
        show_main_window(app);
    }
}

/// Detect whether the host OS prefers a non-Chinese (English) UI when `settings.language` is `"auto"`.
fn detect_os_prefers_english() -> bool {
    static PREFERS_EN: OnceLock<bool> = OnceLock::new();
    *PREFERS_EN.get_or_init(|| {
        for var in ["LC_ALL", "LC_MESSAGES", "LANG"] {
            if let Ok(val) = std::env::var(var) {
                let lower = val.trim().to_ascii_lowercase();
                if !lower.is_empty() && lower != "c" && lower != "posix" {
                    return !lower.starts_with("zh");
                }
            }
        }
        #[cfg(target_os = "macos")]
        {
            if let Ok(out) = std::process::Command::new("defaults")
                .args(["read", "-g", "AppleLanguages"])
                .output()
            {
                let text = String::from_utf8_lossy(&out.stdout);
                for line in text.lines() {
                    let trimmed = line.trim().trim_matches(|c| c == '"' || c == ',' || c == '(' || c == ')');
                    if !trimmed.is_empty() {
                        return !trimmed.to_ascii_lowercase().starts_with("zh");
                    }
                }
            }
        }
        #[cfg(target_os = "windows")]
        {
            #[link(name = "kernel32")]
            unsafe extern "system" {
                fn GetUserDefaultUILanguage() -> u16;
            }
            let lang_id = unsafe { GetUserDefaultUILanguage() };
            // Primary language ID 0x04 = LANG_CHINESE (Simplified / Traditional / HK / SG / MO).
            (lang_id & 0x03FF) != 0x04
        }
        #[cfg(not(target_os = "windows"))]
        {
            false
        }
    })
}

fn is_english_ui(rt: &LiveRuntime, lib: &RemoteLibrary) -> bool {
    match lib
        .settings
        .get("language")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_ascii_lowercase())
        .as_deref()
    {
        Some(s) if s.starts_with("en") => true,
        Some(s) if s.starts_with("zh") => false,
        _ => match rt.ui_locale_hint.load(Ordering::Relaxed) {
            2 => true,
            1 => false,
            _ => detect_os_prefers_english(),
        },
    }
}

fn tray_tooltip_text(en: bool) -> &'static str {
    if en {
        "10RemoteHub · Running in background"
    } else {
        "10RemoteHub · 遥控器后台运行中"
    }
}

fn build_tray_menu(app: &AppHandle) -> tauri::Result<Menu<tauri::Wry>> {
    let rt = app.state::<LiveRuntime>();
    let lib = rt.engine.lock_ok().library.clone();
    let paused = rt.paused.load(Ordering::Relaxed);
    let en = is_english_ui(&rt, &lib);
    let t = |zh: &'static str, en_s: &'static str| if en { en_s } else { zh };

    let menu = Menu::new(app)?;
    menu.append(&MenuItem::with_id(app, "tray_show", t("打开 10RemoteHub", "Open 10RemoteHub"), true, None::<&str>)?)?;
    let any_webview_alive =
        app.get_webview_window("main").is_some() || app.get_webview_window("hud").is_some();
    menu.append(&MenuItem::with_id(
        app,
        "tray_release_ui",
        if any_webview_alive {
            t("释放界面内存", "Release UI Memory")
        } else {
            t("界面已休眠（省内存）", "UI Sleeping (Low Memory)")
        },
        any_webview_alive,
        None::<&str>,
    )?)?;

    let remotes = Submenu::with_id(app, "tray_remotes", t("切换遥控器", "Switch Remote"), true)?;
    if lib.remotes.is_empty() {
        remotes.append(&MenuItem::with_id(app, "tray_no_remote", t("未添加遥控器", "No remote added"), false, None::<&str>)?)?;
    }
    for r in &lib.remotes {
        remotes.append(&CheckMenuItem::with_id(
            app,
            format!("tray_remote:{}", r.id),
            &r.name,
            true,
            r.id == lib.active,
            None::<&str>,
        )?)?;
    }
    menu.append(&remotes)?;

    let profiles = Submenu::with_id(app, "tray_profiles", t("配置方案", "Profiles"), true)?;
    match lib.active_remote() {
        Some(r) if !r.profiles.is_empty() => {
            for p in &r.profiles {
                profiles.append(&CheckMenuItem::with_id(
                    app,
                    format!("tray_profile:{}", p.id),
                    &p.name,
                    true,
                    p.id == r.active_profile_id,
                    None::<&str>,
                )?)?;
            }
        }
        _ => {
            profiles.append(&MenuItem::with_id(app, "tray_no_profile", t("未添加遥控器", "No remote added"), false, None::<&str>)?)?;
        }
    }
    menu.append(&profiles)?;
    let phone_st = rt.phone_remote.status();
    if phone_st.enabled {
        menu.append(&PredefinedMenuItem::separator(app)?)?;
        let authed_phones = phone_st.clients.iter().filter(|c| c.authed).count();
        let phone_label = if authed_phones == 0 {
            t("微信扫码遥控（等待手机连接）", "Phone QR Remote (Waiting)").to_string()
        } else if en {
            format!("Phone QR Remote ({authed_phones} connected)")
        } else {
            format!("微信扫码遥控（已连接 {authed_phones} 台）")
        };
        menu.append(&MenuItem::with_id(app, "tray_phone", phone_label, true, None::<&str>)?)?;
        if authed_phones > 0 {
            menu.append(&MenuItem::with_id(
                app,
                "tray_phone_disconnect",
                t("断开所有手机", "Disconnect All Phones"),
                true,
                None::<&str>,
            )?)?;
        }
    }
    menu.append(&PredefinedMenuItem::separator(app)?)?;

    menu.append(&MenuItem::with_id(app, "tray_settings", t("通用设置", "General Settings"), true, None::<&str>)?)?;
    #[cfg(target_os = "macos")]
    {
        let perms = Submenu::with_id(app, "tray_perms", t("权限设置", "Permissions"), true)?;
        perms.append(&MenuItem::with_id(app, "tray_perm_accessibility", t("辅助功能授权…", "Accessibility Permission…"), true, None::<&str>)?)?;
        perms.append(&MenuItem::with_id(app, "tray_perm_input", t("输入监控授权…", "Input Monitoring Permission…"), true, None::<&str>)?)?;
        perms.append(&MenuItem::with_id(app, "tray_settings_status", t("查看权限与连接状态…", "Permissions & Connection Status…"), true, None::<&str>)?)?;
        menu.append(&perms)?;
    }
    menu.append(&MenuItem::with_id(app, "tray_onboarding", t("重新运行新手引导…", "Run Setup Guide Again…"), true, None::<&str>)?)?;
    menu.append(&MenuItem::with_id(app, "tray_update", t("检查更新…", "Check for Updates…"), true, None::<&str>)?)?;
    menu.append(&PredefinedMenuItem::separator(app)?)?;

    menu.append(&MenuItem::with_id(app, "tray_stop_voice", t("停止语音", "Stop Voice"), true, None::<&str>)?)?;
    menu.append(&MenuItem::with_id(
        app,
        "tray_pause",
        if paused {
            t("恢复遥控器", "Resume Remotes")
        } else {
            t("暂停遥控器", "Pause Remotes")
        },
        true,
        None::<&str>,
    )?)?;
    menu.append(&MenuItem::with_id(app, "tray_cycle_profile", t("切换下一个配置方案", "Next Profile"), true, None::<&str>)?)?;
    menu.append(&PredefinedMenuItem::separator(app)?)?;
    menu.append(&MenuItem::with_id(app, "tray_quit", t("退出", "Quit"), true, None::<&str>)?)?;
    Ok(menu)
}

/// Rebuild the tray menu from the committed library (remote / profile radio items, pause text, locale).
/// Runs on its own thread so callers never wait on the engine lock.
fn refresh_tray_menu(app: &AppHandle) {
    let app = app.clone();
    std::thread::spawn(move || {
        let Some(tray) = app.tray_by_id(TRAY_ID) else {
            return;
        };
        let rt = app.state::<LiveRuntime>();
        let en = {
            let lib = rt.engine.lock_ok().library.clone();
            is_english_ui(&rt, &lib)
        };
        let _ = tray.set_tooltip(Some(tray_tooltip_text(en)));
        if let Some(win) = app.get_webview_window("main") {
            let _ = win.set_title(if en {
                "10RemoteHub · Remotes & Voice"
            } else {
                "10RemoteHub · 遥控器与语音"
            });
        }
        if let Ok(menu) = build_tray_menu(&app) {
            let _ = tray.set_menu(Some(menu));
        }
    });
}

#[tauri::command]
fn set_ui_locale(app: AppHandle, state: State<'_, LiveRuntime>, locale: String) {
    let code = match locale.trim().to_ascii_lowercase().as_str() {
        s if s.starts_with("en") => 2,
        s if s.starts_with("zh") => 1,
        _ => 0,
    };
    state.ui_locale_hint.store(code, Ordering::SeqCst);
    let _ = app.emit("remotehub://locale-changed", json!({ "locale": locale }));
    refresh_tray_menu(&app);
}

/// Switch the active remote and/or profile from the tray through the same commit path as the UI.
fn tray_switch_selection(app_h: &AppHandle, remote_id: Option<&str>, profile_id: Option<&str>) {
    let rt = app_h.state::<LiveRuntime>();
    let notes = {
        let mut eng = rt.engine.lock_ok();
        let mut lib = eng.library.clone();
        if let Some(id) = remote_id {
            if lib.active == id || !lib.remotes.iter().any(|r| r.id == id) {
                return;
            }
            lib.active = id.to_string();
        }
        if let Some(pid) = profile_id {
            let active = lib.active.clone();
            let Some(r) = lib.remotes.iter_mut().find(|r| r.id == active) else {
                return;
            };
            if r.active_profile_id == pid || !r.profiles.iter().any(|p| p.id == pid) {
                return;
            }
            r.active_profile_id = pid.to_string();
        }
        match eng.set_library_checked(lib, None, rt.platform.as_ref()) {
            Ok(mut n) => {
                let force_stop = eng.take_pending_collector_voice_stop();
                let vgen = eng.voice_generation();
                stop_collectors_if_voice_ended(&n, force_stop, vgen, &rt);
                publish_committed_collectors(&eng.library, &rt);
                let msg = if remote_id.is_some() {
                    eng.library
                        .active_remote()
                        .map(|r| format!("已切换到遥控器「{}」", r.name))
                } else {
                    eng.library.active_remote().and_then(|r| {
                        r.profiles
                            .iter()
                            .find(|p| p.id == r.active_profile_id)
                            .map(|p| format!("已切换到配置方案「{}」", p.name))
                    })
                };
                if let Some(message) = msg {
                    n.push(UiNotification::Toast { message, is_error: false });
                }
                n
            }
            Err(e) => vec![UiNotification::Toast { message: e, is_error: true }],
        }
    };
    emit_notifications(app_h, notes);
}

fn dispatch_voice_to_collectors(rt: &LiveRuntime, vgen: u64, active: bool) {
    dispatch_voice_command(&rt.voice_dispatch_gate, vgen, active, || {
        #[cfg(target_os = "macos")]
        if let Some(mh) = rt.mac_helper.lock_ok().as_ref() {
            mh.set_voice_active(active);
        }
        #[cfg(not(target_os = "macos"))]
        if let Some(col) = rt.usb_collector.lock_ok().as_ref() {
            col.set_voice_active(active);
        }
        if let Some(ble) = rt.ble_collector.lock_ok().as_ref() {
            ble.set_voice_active(active);
        }
        #[cfg(any(target_os = "macos", target_os = "windows"))]
        if let Some(v) = rt.system_ble_voice.lock_ok().as_ref() {
            v.set_voice_active(active);
        }
    });
}

fn handle_tray_menu_event(app_h: &AppHandle, id: &str) {
    if let Some(remote_id) = id.strip_prefix("tray_remote:") {
        tray_switch_selection(app_h, Some(remote_id), None);
        refresh_tray_menu(app_h);
        return;
    }
    if let Some(profile_id) = id.strip_prefix("tray_profile:") {
        tray_switch_selection(app_h, None, Some(profile_id));
        refresh_tray_menu(app_h);
        return;
    }
    match id {
        "tray_show" => show_main_window(app_h),
        "tray_release_ui" => {
            if !release_webview_memory_now(app_h) {
                let rt = app_h.state::<LiveRuntime>();
                let en = {
                    let lib = rt.engine.lock_ok().library.clone();
                    is_english_ui(&rt, &lib)
                };
                emit_notifications(
                    app_h,
                    vec![UiNotification::Toast {
                        message: if en {
                            "Update download in progress; UI memory will be released after it finishes.".to_string()
                        } else {
                            "正在下载更新包，下载完成后即可释放界面内存。".to_string()
                        },
                        is_error: false,
                    }],
                );
            }
        }
        "tray_phone" => emit_navigate(app_h, "phone"),
        "tray_phone_disconnect" => {
            let rt = app_h.state::<LiveRuntime>();
            rt.phone_remote.disconnect_all();
            refresh_tray_menu(app_h);
        }
        "tray_settings" | "tray_settings_status" => emit_navigate(app_h, "settings"),
        "tray_onboarding" => emit_navigate(app_h, "onboarding"),
        "tray_update" => emit_navigate(app_h, "update"),
        "tray_perm_accessibility" | "tray_perm_input" => {
            let rt = app_h.state::<LiveRuntime>();
            let kind = if id == "tray_perm_accessibility" {
                "accessibility"
            } else {
                "input_monitoring"
            };
            if let Err(e) = rt.platform.open_permission_settings(kind) {
                emit_notifications(app_h, vec![UiNotification::Toast { message: e, is_error: true }]);
            }
        }
        "tray_cycle_profile" => {
            let rt = app_h.state::<LiveRuntime>();
            let now_ms = rt.epoch.elapsed().as_millis() as u64;
            let notes = rt
                .engine
                .lock()
                .unwrap()
                .cycle_profile_now(now_ms, rt.platform.as_ref());
            emit_notifications(app_h, notes);
            refresh_tray_menu(app_h);
        }
        "tray_stop_voice" => {
            let rt = app_h.state::<LiveRuntime>();
            let (voice_cmd, vgen, mut notes) = {
                let mut eng = rt.engine.lock_ok();
                let (vc, ns) = eng.force_stop_voice(rt.platform.as_ref());
                (vc, eng.voice_generation(), ns)
            };
            if let Some(active) = voice_cmd {
                dispatch_voice_to_collectors(&rt, vgen, active);
            }
            notes.push(UiNotification::Toast {
                message: "已停止当前语音会话并释放快捷键".to_string(),
                is_error: false,
            });
            emit_notifications(app_h, notes);
        }
        "tray_pause" => {
            let rt = app_h.state::<LiveRuntime>();
            let now_paused = !rt.paused.load(Ordering::Relaxed);
            rt.paused.store(now_paused, Ordering::SeqCst);
            let (voice_cmd, vgen, mut notes) = {
                let mut eng = rt.engine.lock_ok();
                let (vc, ns) = eng.set_paused(now_paused, rt.platform.as_ref());
                let force_stop = eng.take_pending_collector_voice_stop();
                let cmd = if force_stop { Some(false) } else { vc };
                (cmd, eng.voice_generation(), ns)
            };
            if let Some(active) = voice_cmd {
                dispatch_voice_to_collectors(&rt, vgen, active);
            }
            let en = {
                let lib = rt.engine.lock_ok().library.clone();
                is_english_ui(&rt, &lib)
            };
            notes.push(UiNotification::Toast {
                message: if now_paused {
                    if en {
                        "Remotes paused and keys released (resume from tray menu)".to_string()
                    } else {
                        "遥控器已暂停响应并释放按键（可从托盘菜单恢复）".to_string()
                    }
                } else if en {
                    "Remotes resumed".to_string()
                } else {
                    "遥控器已恢复响应".to_string()
                },
                is_error: false,
            });
            emit_notifications(app_h, notes);
            refresh_tray_menu(app_h);
        }
        "tray_quit" => {
            let rt = app_h.state::<LiveRuntime>();
            rt.quitting.store(true, Ordering::SeqCst);
            app_h.exit(0);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Tauri Commands (Complete 0.3.2 Desktop Parity)
// ---------------------------------------------------------------------------

#[tauri::command(async)]
fn get_source_status(state: State<'_, LiveRuntime>) -> remotehub_core::source::SourceStatus {
    state.engine.lock_ok().status.clone()
}

/// 「重新检测」: re-arm exactly one receiver connection attempt. Collectors never retry a failed
/// session by themselves (each attempt detaches/re-attaches the receiver's kernel HID driver).
#[tauri::command(async)]
fn retry_connection(app: AppHandle, state: State<'_, LiveRuntime>) {
    #[cfg(target_os = "macos")]
    if let Some(mh) = state.mac_helper.lock_ok().as_ref() {
        mh.request_retry();
    }
    let notes = state
        .engine
        .lock_ok()
        .refresh_status(state.platform.as_ref());
    dispatch_notifications_sync(&app, notes);
}

#[tauri::command(async)]
fn load_library(state: State<'_, LiveRuntime>) -> Result<RemoteLibrary, String> {
    let eng = state.engine.lock_ok();
    if let Some(ref err) = eng.load_error {
        return Err(err.clone());
    }
    Ok(eng.library.clone())
}

/// Atomically returns the current library AND its disk revision under ONE mutex lock (R8-02)!
#[tauri::command(async)]
fn load_library_snapshot(state: State<'_, LiveRuntime>) -> Result<LibrarySnapshot, String> {
    let eng = state.engine.lock_ok();
    if let Some(ref err) = eng.load_error {
        return Err(err.clone());
    }
    Ok(LibrarySnapshot {
        library: eng.library.clone(),
        revision: eng.disk_fingerprint().map(str::to_string),
    })
}

#[tauri::command(async)]
fn get_library_revision(state: State<'_, LiveRuntime>) -> Option<String> {
    state
        .engine
        .lock()
        .unwrap()
        .disk_fingerprint()
        .map(str::to_string)
}

#[tauri::command(async)]
fn recover_corrupt_config(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
) -> Result<Option<String>, String> {
    let mut eng = state.engine.lock_ok();
    let backed_up = eng.backup_and_clear_load_error()?;
    drop(eng);
    emit_notifications(&app, vec![UiNotification::LibraryChanged]);
    Ok(backed_up.map(|p| p.display().to_string()))
}

fn stop_collectors_if_voice_ended(
    notes: &[UiNotification],
    force_stop: bool,
    eng_gen: u64,
    state: &LiveRuntime,
) {
    if !force_stop
        && !notes
            .iter()
            .any(|n| matches!(n, UiNotification::VoiceActive { active: false }))
    {
        return;
    }
    dispatch_voice_command(&state.voice_dispatch_gate, eng_gen, false, || {
        #[cfg(target_os = "macos")]
        if let Some(mh) = state.mac_helper.lock_ok().as_ref() {
            mh.set_voice_active(false);
        }
        #[cfg(not(target_os = "macos"))]
        if let Some(col) = state.usb_collector.lock_ok().as_ref() {
            col.set_voice_active(false);
        }
        if let Some(ble) = state.ble_collector.lock_ok().as_ref() {
            ble.set_voice_active(false);
        }
        #[cfg(any(target_os = "macos", target_os = "windows"))]
        if let Some(v) = state.system_ble_voice.lock_ok().as_ref() {
            v.set_voice_active(false);
        }
    });
}

fn publish_committed_collectors(lib: &RemoteLibrary, state: &LiveRuntime) {
    let connections = active_hid_connections(lib);
    sync_preferred_ble_remote(lib, &state.ble_collector);
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    sync_system_ble_voice(lib, state);
    #[cfg(target_os = "macos")]
    sync_receiver_wanted(lib, state);
    #[cfg(target_os = "macos")]
    if let Some(hid) = state.mac_hid.lock_ok().as_ref() {
        hid.set_accepted_connections(connections);
    }
    #[cfg(target_os = "windows")]
    if let Some(hid) = state.win_hid.lock_ok().as_ref() {
        hid.set_accepted_connections(connections);
    }
    #[cfg(target_os = "linux")]
    if let Some(hid) = state.linux_hid.lock_ok().as_ref() {
        let targets: Vec<remotehub_hal_linux::EvdevTarget> = connections
            .into_iter()
            .filter(|c| !is_usb_0416_receiver(c.vendor, c.product))
            .map(|c| remotehub_hal_linux::EvdevTarget {
                vendor: c.vendor,
                product: c.product,
                grab_exclusive: true,
            })
            .collect();
        hid.set_targets(targets);
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
    let _ = connections;
}

#[tauri::command(async)]
fn save_library(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    library: RemoteLibrary,
    expected_revision: Option<String>,
) -> Result<Option<String>, String> {
    // Hold the engine mutex across BOTH optimistic-concurrency disk commit AND collector publish
    // so concurrent GUI/CLI saves can NEVER overwrite newer CLI edits or publish stale config (R7-01)!
    let (notes, next_rev) = {
        let mut eng = state.engine.lock_ok();
        let n = eng.set_library_checked(
            library,
            expected_revision.as_deref(),
            state.platform.as_ref(),
        )?;
        let force_stop = eng.take_pending_collector_voice_stop();
        let vgen = eng.voice_generation();
        stop_collectors_if_voice_ended(&n, force_stop, vgen, &state);
        publish_committed_collectors(&eng.library, &state);
        (n, eng.disk_fingerprint().map(str::to_string))
    };
    emit_notifications(&app, notes);
    Ok(next_rev)
}

fn sanitize_source_status_for_diagnostics(
    mut status: remotehub_core::source::SourceStatus,
) -> remotehub_core::source::SourceStatus {
    // Redact raw BLE MAC addresses in user-copied diagnostic bundles while preserving internal
    // peer routing inside `RuntimeEngine` (R10-11).
    if status.source_id.starts_with("ble:") && status.source_id.len() > 4 {
        status.source_id = "ble:[redacted]".to_string();
    }
    status
}

#[tauri::command(async)]
fn get_diagnostics_bundle(state: State<'_, LiveRuntime>) -> DiagnosticsBundle {
    let eng = state.engine.lock_ok();
    DiagnosticsBundle {
        version: env!("CARGO_PKG_VERSION").to_string(),
        platform: state.platform.platform_name().to_string(),
        source_status: sanitize_source_status_for_diagnostics(eng.status.clone()),
        permissions: state.platform.permissions_status(),
        recent_events: eng.diagnostics.snapshot(),
    }
}

#[tauri::command(async)]
fn list_detected_devices(state: State<'_, LiveRuntime>) -> Vec<DetectedDevice> {
    #[cfg_attr(not(any(target_os = "macos", target_os = "windows")), allow(unused_mut))]
    let mut devices = state.platform.list_detected_devices();
    // A remote on the built-in Bluetooth whose voice service the link already found speaks
    // ATV Voice, whatever its VID:PID usually needs: the add flow then offers its microphone.
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    {
        let seen = SYSTEM_ATV_SEEN.lock_ok().clone();
        for d in devices.iter_mut().filter(|d| {
            d.voice_protocol.is_none()
                && !d.id.starts_with("ble:")
                && seen.contains(&(d.vendor, d.product))
        }) {
            d.voice_protocol = Some(VoiceProtocolId::AtvVoice.as_str().to_string());
        }
    }
    devices
}

/// Read-only: connected HID devices without readable key interfaces (v0.3.1 「没检测到我的设备？」).
#[tauri::command(async)]
fn list_unlisted_devices(state: State<'_, LiveRuntime>) -> Vec<remotehub_runtime::UnlistedDevice> {
    state.platform.list_unlisted_devices()
}

/// `USB\\VID_0BDA&PID_8771\\…` → `(0x0BDA, 0x8771)`.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn usb_vid_pid_from_instance(instance_id: &str) -> Option<(u16, u16)> {
    let up = instance_id.to_ascii_uppercase();
    let vid = up.split("VID_").nth(1)?.get(..4)?;
    let pid = up.split("PID_").nth(1)?.get(..4)?;
    Some((u16::from_str_radix(vid, 16).ok()?, u16::from_str_radix(pid, 16).ok()?))
}

/// The `0416:0602` receiver's own takeover state, independent of the active remote.
#[derive(serde::Serialize)]
struct UsbReceiverState {
    present: bool,
    taken_over: bool,
}

#[tauri::command(async)]
fn usb_receiver_state() -> UsbReceiverState {
    #[cfg(target_os = "windows")]
    {
        let (present, taken_over) = remotehub_hal_windows::usb_receiver_0416_state();
        UsbReceiverState { present, taken_over }
    }
    #[cfg(not(target_os = "windows"))]
    {
        UsbReceiverState { present: false, taken_over: false }
    }
}

#[tauri::command(async)]
fn list_bt_dongles() -> Vec<DiscoveredBtDongle> {
    let base = scan_usb_bt_dongles_readonly();
    #[cfg(target_os = "windows")]
    {
        let mut out = Vec::new();
        for mut d in base {
            let filter = format!("VID_{:04X}&PID_{:04X}", d.vendor, d.product);
            let instances = remotehub_hal_windows::list_present_usb_instances(&filter);
            let root_instances: Vec<String> = {
                let roots: Vec<String> = instances
                    .iter()
                    .filter(|i| !i.to_ascii_uppercase().contains("&MI_"))
                    .cloned()
                    .collect();
                if roots.is_empty() { instances } else { roots }
            };
            if root_instances.len() <= 1 {
                d.instance_id = root_instances.into_iter().next();
                out.push(d);
            } else {
                for inst in root_instances {
                    let tail = inst.rsplit('\\').next().unwrap_or(&inst);
                    let short = if tail.len() > 10 {
                        &tail[tail.len() - 10..]
                    } else {
                        tail
                    };
                    let mut clone = d.clone();
                    clone.label = format!("{} [{}]", d.label, short);
                    clone.instance_id = Some(inst);
                    out.push(clone);
                }
            }
        }
        // nusb only lists devices whose driver started. A known dongle whose vendor driver fails
        // (e.g. problem 31 after being restored from direct mode) still needs the switch button,
        // so add present known dongles that nusb missed.
        for inst in remotehub_hal_windows::list_present_usb_instances("") {
            if inst.to_ascii_uppercase().contains("&MI_") {
                continue;
            }
            let Some((vid, pid)) = usb_vid_pid_from_instance(&inst) else {
                continue;
            };
            if !remotehub_ble_hci_direct::hci_proto::is_known_external_bt_dongle(vid, pid) {
                continue;
            }
            let known = out.iter().any(|d| {
                d.instance_id.as_deref().is_some_and(|i| i.eq_ignore_ascii_case(&inst))
                    || (d.instance_id.is_none() && d.vendor == vid && d.product == pid)
            });
            if !known {
                out.push(DiscoveredBtDongle {
                    vendor: vid,
                    product: pid,
                    is_rtk: remotehub_ble_hci_direct::rtk_firmware::is_rtk_usb_dongle(vid, pid),
                    label: format!("USB 蓝牙棒 ({vid:04X}:{pid:04X})"),
                    instance_id: Some(inst),
                    mode: None,
                });
            }
        }
        for d in &mut out {
            d.mode = d
                .instance_id
                .as_deref()
                .and_then(remotehub_hal_windows::usb_device_driver_state)
                .map(|(service, problem)| dongle_mode(&service, problem).to_string());
        }
        out
    }
    #[cfg(not(target_os = "windows"))]
    {
        base
    }
}

/// `direct` when the dongle runs on WinUSB (the app's direct mode), `failed` when its Windows
/// driver did not start, `system` otherwise.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn dongle_mode(service: &str, problem: u32) -> &'static str {
    if service.eq_ignore_ascii_case("WinUSB") && problem == 0 {
        "direct"
    } else if problem != 0 {
        "failed"
    } else {
        "system"
    }
}

#[tauri::command]
async fn scan_ble_remotes(
    state: State<'_, LiveRuntime>,
    duration_ms: Option<u64>,
) -> Result<Vec<BleDiscoveredPeer>, String> {
    let ble = state
        .ble_collector
        .lock()
        .unwrap()
        .clone()
        .ok_or_else(|| "蓝牙棒后台服务未就绪".to_string())?;
    let dur = duration_ms.unwrap_or(5000);
    tauri::async_runtime::spawn_blocking(move || ble.scan_peers(dur))
        .await
        .map_err(|e| format!("蓝牙扫描任务异常中断：{e}"))?
}

#[tauri::command]
async fn connect_ble_remote(
    state: State<'_, LiveRuntime>,
    address: String,
    address_type: String,
    name: String,
) -> Result<BlePeerInfo, String> {
    let ble = state
        .ble_collector
        .lock()
        .unwrap()
        .clone()
        .ok_or_else(|| "蓝牙棒后台服务未就绪".to_string())?;
    let bond = tauri::async_runtime::spawn_blocking(move || {
        let b = ble.connect_peer(address, address_type, name)?;
        ble.set_preferred_address(Some(b.address.clone()));
        Ok::<_, String>(b)
    })
    .await
    .map_err(|e| format!("蓝牙连接任务异常中断：{e}"))??;
    // Strip LTK/EDIV/Rand secrets before returning to the WebView renderer!
    Ok(BlePeerInfo::from(bond))
}

#[tauri::command(async)]
fn disconnect_ble_remote(state: State<'_, LiveRuntime>) -> Result<(), String> {
    if let Some(ble) = state.ble_collector.lock_ok().as_ref() {
        ble.disconnect();
    }
    Ok(())
}

#[tauri::command]
async fn pick_ui_element(
    state: State<'_, LiveRuntime>,
    delay_ms: Option<u64>,
) -> Result<PickedUiElement, String> {
    let wait = delay_ms.unwrap_or(0).min(10_000);
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || {
        if wait > 0 {
            thread::sleep(Duration::from_millis(wait));
        }
        platform.pick_ui_element()
    })
    .await
    .map_err(|e| format!("控件拾取任务异常中断：{e}"))?
}

#[tauri::command]
async fn probe_ui_element(
    state: State<'_, LiveRuntime>,
    target_app: Option<String>,
    op: Option<String>,
) -> Result<Option<PickedUiElement>, String> {
    let platform = Arc::clone(&state.platform);
    if op.as_deref() == Some("composer") {
        // 「学习输入框」: the edit field under the pointer, by structure.
        return tauri::async_runtime::spawn_blocking(move || platform.probe_composer(target_app.as_deref()))
            .await
            .map_err(|e| format!("输入框探测异常：{e}"))?;
    }
    if op.as_deref() == Some("history") {
        // 「学习聊天记录区域」: the message area under the pointer.
        return tauri::async_runtime::spawn_blocking(move || {
            platform.probe_history_area(target_app.as_deref())
        })
        .await
        .map_err(|e| format!("聊天记录区域探测异常：{e}"))?;
    }
    let ui_op = if op.as_deref() == Some("focus") {
        remotehub_core::model::UiElementOp::Focus
    } else {
        remotehub_core::model::UiElementOp::Press
    };
    tauri::async_runtime::spawn_blocking(move || {
        platform.probe_ui_element(target_app.as_deref(), ui_op)
    })
    .await
    .map_err(|e| format!("控件悬停探测异常：{e}"))?
}

#[tauri::command]
async fn list_running_apps(state: State<'_, LiveRuntime>) -> Result<Vec<RunningAppInfo>, String> {
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || platform.list_running_apps())
        .await
        .map_err(|e| format!("读取已运行应用列表失败：{e}"))
}

#[tauri::command]
async fn list_launchable_apps(
    state: State<'_, LiveRuntime>,
) -> Result<Vec<LaunchableAppInfo>, String> {
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || platform.list_launchable_apps())
        .await
        .map_err(|e| format!("读取本机应用列表失败：{e}"))
}

#[tauri::command]
async fn list_app_menus(
    state: State<'_, LiveRuntime>,
    application: String,
) -> Result<Vec<AppMenuEntry>, String> {
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || platform.list_app_menus(&application))
        .await
        .map_err(|e| format!("读取应用菜单栏失败：{e}"))?
}

#[tauri::command]
async fn pick_path_dialog(
    state: State<'_, LiveRuntime>,
    kind: String,
) -> Result<Option<String>, String> {
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || platform.pick_path_dialog(&kind))
        .await
        .map_err(|e| format!("文件选择弹窗异常：{e}"))?
}

#[tauri::command(async)]
fn get_chat_focus_config(state: State<'_, LiveRuntime>) -> Result<ChatFocusConfig, String> {
    let eng = state.engine.lock_ok();
    if let Some(ref err) = eng.chat_focus_load_error {
        return Err(err.clone());
    }
    Ok(eng.chat_focus.clone())
}

#[tauri::command(async)]
fn get_chat_focus_snapshot(state: State<'_, LiveRuntime>) -> Result<ChatFocusSnapshot, String> {
    let eng = state.engine.lock_ok();
    if let Some(ref err) = eng.chat_focus_load_error {
        return Err(err.clone());
    }
    Ok(ChatFocusSnapshot {
        config: eng.chat_focus.clone(),
        revision: eng.chat_focus_disk_fingerprint().map(str::to_string),
    })
}

#[tauri::command(async)]
fn reload_chat_focus_config(state: State<'_, LiveRuntime>) -> Result<ChatFocusConfig, String> {
    let mut eng = state.engine.lock_ok();
    eng.reload_chat_focus_from_disk()?;
    Ok(eng.chat_focus.clone())
}

#[tauri::command(async)]
fn reload_chat_focus_snapshot(state: State<'_, LiveRuntime>) -> Result<ChatFocusSnapshot, String> {
    let mut eng = state.engine.lock_ok();
    eng.reload_chat_focus_from_disk()?;
    Ok(ChatFocusSnapshot {
        config: eng.chat_focus.clone(),
        revision: eng.chat_focus_disk_fingerprint().map(str::to_string),
    })
}

#[tauri::command(async)]
fn list_audio_output_devices(state: State<'_, LiveRuntime>) -> Vec<AudioOutputDeviceInfo> {
    state.platform.list_audio_output_devices()
}

#[tauri::command(async)]
fn check_audio_device_ready(
    state: State<'_, LiveRuntime>,
    output_device: Option<String>,
) -> Result<(), String> {
    let cleaned = output_device
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    state.platform.is_audio_device_ready(cleaned)
}

#[tauri::command(async)]
fn save_chat_focus_config(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    config: ChatFocusConfig,
    expected_revision: Option<String>,
) -> Result<Option<String>, String> {
    let apps: Vec<String> = config.apps.keys().cloned().collect();
    let (notes, next_rev) = state
        .engine
        .lock()
        .unwrap()
        .save_chat_focus_config_checked(
            config,
            expected_revision.as_deref(),
            state.platform.platform_name(),
        )?;
    // A learned control may have changed: find each app's composer afresh.
    for a in &apps {
        state.platform.chat_focus_forget(a);
    }
    emit_notifications(&app, notes);
    Ok(next_rev)
}

#[tauri::command(async)]
fn get_chat_focus_status(state: State<'_, LiveRuntime>) -> Vec<remotehub_runtime::ChatFocusStatusEntry> {
    state.platform.chat_focus_statuses()
}

#[tauri::command(async)]
fn get_permissions_status(state: State<'_, LiveRuntime>) -> PermissionsSnapshot {
    state.platform.permissions_status()
}

#[tauri::command(async)]
fn open_permission_settings(state: State<'_, LiveRuntime>, kind: String) -> Result<(), String> {
    state.platform.open_permission_settings(&kind)
}

#[tauri::command]
async fn install_virtual_mic(state: State<'_, LiveRuntime>) -> Result<String, String> {
    let platform = Arc::clone(&state.platform);
    tauri::async_runtime::spawn_blocking(move || platform.install_virtual_mic())
        .await
        .map_err(|e| format!("虚拟麦克风安装任务异常中断：{e}"))?
}

#[tauri::command(async)]
fn get_autostart(state: State<'_, LiveRuntime>) -> bool {
    state.platform.autostart_enabled()
}

#[tauri::command(async)]
fn set_autostart(state: State<'_, LiveRuntime>, enabled: bool) -> Result<(), String> {
    state.platform.set_autostart(enabled)
}

#[tauri::command]
async fn trigger_exclusive_takeover(
    state: State<'_, LiveRuntime>,
    enable: bool,
    vendor: Option<u16>,
    product: Option<u16>,
    instance_id: Option<String>,
) -> Result<String, String> {
    let platform = Arc::clone(&state.platform);
    // Release the receiver while the helper swaps its driver: an open WinUSB handle vetoes the
    // interface restart, and the new driver would then only load after a reboot.
    remotehub_runtime::set_usb0416_paused(true);
    let result = tauri::async_runtime::spawn_blocking(move || {
        // Give the collector a moment to drop its interface claims.
        std::thread::sleep(std::time::Duration::from_millis(400));
        platform.trigger_exclusive_takeover_for(enable, vendor, product, instance_id.as_deref())
    })
    .await;
    remotehub_runtime::set_usb0416_paused(false);
    result.map_err(|e| format!("驱动切换任务异常中断：{e}"))?
}

#[tauri::command(async)]
fn confirm_exclusive_takeover(state: State<'_, LiveRuntime>, keep: bool) -> Result<(), String> {
    state.platform.confirm_exclusive_takeover(keep)
}

#[tauri::command(async)]
fn list_mac_shortcuts(state: State<'_, LiveRuntime>) -> Vec<String> {
    state.platform.list_mac_shortcuts()
}

#[tauri::command(async)]
fn list_common_actions() -> Vec<CommonActionEntry> {
    all_common_actions()
        .into_iter()
        .map(|(t, n)| CommonActionEntry {
            target: t.to_string(),
            name: n.to_string(),
        })
        .collect()
}

#[tauri::command(async)]
#[allow(clippy::too_many_arguments)]
fn set_learn_mode(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    enabled: bool,
    target_vendor: Option<u16>,
    target_product: Option<u16>,
    target_ble_address: Option<String>,
    target_transport: Option<String>,
    target_source_id: Option<String>,
) {
    let learn_target = if enabled
        && (target_ble_address.as_deref().is_some_and(|s| !s.trim().is_empty())
            || target_transport.as_deref().is_some_and(|s| !s.trim().is_empty())
            || target_source_id.as_deref().is_some_and(|s| !s.trim().is_empty())
            || target_vendor.is_some_and(|v| v != 0)
            || target_product.is_some_and(|p| p != 0))
    {
        Some(LearnTarget {
            vendor: target_vendor.filter(|&v| v != 0),
            product: target_product.filter(|&p| p != 0),
            ble_address: target_ble_address
                .map(|s| s.trim().to_ascii_uppercase())
                .filter(|s| !s.is_empty()),
            transport: target_transport
                .map(|s| s.trim().to_ascii_lowercase())
                .filter(|s| !s.is_empty()),
            source_id: target_source_id
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty()),
        })
    } else {
        None
    };
    log_learn(format!(
        "learn {} target={:?}",
        if enabled { "on" } else { "off" },
        learn_target.as_ref().map(|t| (t.vendor, t.product, t.transport.clone(), t.ble_address.clone()))
    ));
    // An add flow aimed at the USB receiver (or at any device) needs it open for the test press.
    RECEIVER_LEARN_WANTED.store(
        enabled
            && learn_target.as_ref().is_none_or(|t| {
                t.ble_address.is_none()
                    && t.transport.as_deref().is_none_or(|tr| tr == "usb")
                    && t.vendor.is_none_or(|v| v == RECEIVER_0416_0602.0)
                    && t.product.is_none_or(|p| p == RECEIVER_0416_0602.1 || p == RECEIVER_0416_0601.1)
            }),
        Ordering::SeqCst,
    );
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    {
        let system_ble = learn_target
            .as_ref()
            .filter(|t| enabled && t.transport.as_deref() == Some("ble") && t.ble_address.is_none());
        SYSTEM_BLE_LEARN.store(system_ble.is_some(), Ordering::SeqCst);
        *SYSTEM_BLE_LEARN_PAIR.lock_ok() =
            system_ble.and_then(|t| t.vendor.zip(t.product));
    }
    let (voice_cmd, vgen, notes) = {
        let mut eng = state.engine.lock_ok();
        #[cfg(target_os = "macos")]
        sync_receiver_wanted(&eng.library, &state);
        #[cfg(any(target_os = "macos", target_os = "windows"))]
        sync_system_ble_voice(&eng.library, &state);
        let (vc, ns) =
            eng.set_learn_mode_for(enabled, learn_target, state.platform.as_ref());
        let force_stop = eng.take_pending_collector_voice_stop();
        let cmd = if force_stop { Some(false) } else { vc };
        (cmd, eng.voice_generation(), ns)
    };
    if let Some(active) = voice_cmd {
        // Route learn-mode voice stop through the exact same generation gate (R7-10)!
        dispatch_voice_command(&state.voice_dispatch_gate, vgen, active, || {
            #[cfg(target_os = "macos")]
            if let Some(mh) = state.mac_helper.lock_ok().as_ref() {
                mh.set_voice_active(active);
            }
            #[cfg(not(target_os = "macos"))]
            if let Some(col) = state.usb_collector.lock_ok().as_ref() {
                col.set_voice_active(active);
            }
            if let Some(ble) = state.ble_collector.lock_ok().as_ref() {
                ble.set_voice_active(active);
            }
            #[cfg(any(target_os = "macos", target_os = "windows"))]
            if let Some(v) = state.system_ble_voice.lock_ok().as_ref() {
                v.set_voice_active(active);
            }
        });
    }
    emit_notifications(&app, notes);
    let target_pair = match (target_vendor, target_product) {
        (Some(v), Some(p)) if v != 0 || p != 0 => Some((v, p)),
        _ => None,
    };
    #[cfg(target_os = "macos")]
    if let Some(hid) = state.mac_hid.lock_ok().as_ref() {
        hid.set_learn_mode(enabled, target_pair);
    }
    #[cfg(target_os = "windows")]
    if let Some(hid) = state.win_hid.lock_ok().as_ref() {
        hid.set_learn_mode(enabled, target_pair);
    }
    #[cfg(target_os = "linux")]
    if let Some(hid) = state.linux_hid.lock_ok().as_ref() {
        if enabled {
            if let Some((vendor, product)) = target_pair {
                if !is_usb_0416_receiver(vendor, product) {
                    hid.set_targets(vec![remotehub_hal_linux::EvdevTarget {
                        vendor,
                        product,
                        grab_exclusive: false,
                    }]);
                }
            }
        } else {
            let lib = state.engine.lock_ok().library.clone();
            let targets: Vec<remotehub_hal_linux::EvdevTarget> = active_hid_connections(&lib)
                .into_iter()
                .filter(|c| !is_usb_0416_receiver(c.vendor, c.product))
                .map(|c| remotehub_hal_linux::EvdevTarget {
                    vendor: c.vendor,
                    product: c.product,
                    grab_exclusive: true,
                })
                .collect();
            hid.set_targets(targets);
        }
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows", target_os = "linux")))]
    let _ = target_pair;
}

#[tauri::command(async)]
fn get_foreground_app(state: State<'_, LiveRuntime>) -> Option<String> {
    state.platform.foreground_app_id()
}

#[tauri::command(async)]
fn get_hud_snapshot(state: State<'_, LiveRuntime>) -> HudSnapshot {
    state.engine.lock_ok().hud_snapshot()
}

#[tauri::command(async)]
fn hud_click_grid_cell(app: AppHandle, state: State<'_, LiveRuntime>, index: usize) {
    let now_ms = state.epoch.elapsed().as_millis() as u64;
    let notes = state
        .engine
        .lock()
        .unwrap()
        .click_grid_cell(index, now_ms, state.platform.as_ref());
    emit_notifications(&app, notes);
}

#[tauri::command(async)]
fn emergency_stop_voice(app: AppHandle, state: State<'_, LiveRuntime>) {
    let (voice_cmd, vgen, notes) = {
        let mut eng = state.engine.lock_ok();
        let (vc, ns) = eng.force_stop_voice(state.platform.as_ref());
        (vc, eng.voice_generation(), ns)
    };
    if let Some(active) = voice_cmd {
        // Route emergency stop through the shared generation gate so delayed starts cannot reopen capture (R7-10)!
        dispatch_voice_command(&state.voice_dispatch_gate, vgen, active, || {
            #[cfg(target_os = "macos")]
            if let Some(mh) = state.mac_helper.lock_ok().as_ref() {
                mh.set_voice_active(active);
            }
            #[cfg(not(target_os = "macos"))]
            if let Some(col) = state.usb_collector.lock_ok().as_ref() {
                col.set_voice_active(active);
            }
            if let Some(ble) = state.ble_collector.lock_ok().as_ref() {
                ble.set_voice_active(active);
            }
            #[cfg(any(target_os = "macos", target_os = "windows"))]
            if let Some(v) = state.system_ble_voice.lock_ok().as_ref() {
                v.set_voice_active(active);
            }
        });
    }
    emit_notifications(&app, notes);
}

#[tauri::command(async)]
fn test_action(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    action: Action,
) -> Result<(), String> {
    action
        .validate(Some(state.platform.platform_name()))
        .map_err(|e| e.to_string())?;
    let now_ms = state.epoch.elapsed().as_millis() as u64;
    let mut notes = Vec::new();
    let res = state.engine.lock_ok().execute_action_checked(
        "test",
        &action,
        now_ms,
        state.platform.as_ref(),
        &mut notes,
    );
    emit_notifications(&app, notes);
    res
}

#[tauri::command(async)]
fn export_remote_backup_json(
    state: State<'_, LiveRuntime>,
    remote_id: Option<String>,
    scope: Option<String>,
) -> Result<String, String> {
    let eng = state.engine.lock_ok();
    let now = unix_timestamp_now();
    // Use explicit `scope` ("library" | "remote") so a remote whose legitimate ID happens to be
    // `"__all__"` is NEVER confused with full-library export (R6-20)!
    let want_library = match scope.as_deref().map(str::trim) {
        Some("library") => true,
        Some("remote") => false,
        Some(other) if !other.is_empty() => {
            return Err(format!("不支持的导出范围：{other}"));
        }
        _ => remote_id.is_none(),
    };
    let mut bundle = if want_library {
        if let Some(ref err) = eng.load_error {
            return Err(format!("主配置文件已损坏，无法导出完整备份：{err}"));
        }
        if let Some(ref cf_err) = eng.chat_focus_load_error {
            return Err(format!(
                "chat-focus.json 已损坏，无法导出完整备份（避免写入默认值）：{cf_err}"
            ));
        }
        RemoteBackupBundle::from_library_full(
            &eng.library,
            serde_json::to_value(&eng.chat_focus).ok(),
            env!("CARGO_PKG_VERSION"),
            now,
        )
    } else {
        match remote_id.as_deref().map(str::trim) {
            Some(id) if !id.is_empty() => {
                // Explicit remote ID MUST match; never silently export a different active remote (R5-23, R6-20).
                let remote = eng
                    .library
                    .remotes
                    .iter()
                    .find(|r| r.id == id)
                    .ok_or_else(|| format!("找不到指定的遥控器（{id}），请刷新列表后重试"))?;
                RemoteBackupBundle::from_remote(remote, env!("CARGO_PKG_VERSION"), now)
            }
            _ => {
                let remote = eng
                    .library
                    .active_remote()
                    .ok_or_else(|| "当前没有选中遥控器".to_string())?;
                RemoteBackupBundle::from_remote(remote, env!("CARGO_PKG_VERSION"), now)
            }
        }
    };
    embed_builtin_photo_if_missing(&mut bundle.remotes);
    bundle
        .to_json_pretty(Some(state.platform.platform_name()))
        .map_err(|e| e.to_string())
}

#[tauri::command(async)]
fn export_profile_json(state: State<'_, LiveRuntime>, profile_id: String) -> Result<String, String> {
    let eng = state.engine.lock_ok();
    let remote = eng
        .library
        .active_remote()
        .ok_or_else(|| "当前没有选中遥控器".to_string())?;
    let trimmed = profile_id.trim();
    let profile = if trimmed.is_empty() {
        remote.active_profile()
    } else {
        // Explicit profile ID MUST match; never silently export a different active profile (R5-23).
        remote.profiles.iter().find(|p| p.id == trimmed)
    }
    .ok_or_else(|| "找不到指定的配置方案，请刷新后重试".to_string())?;
    profile
        .validate(Some(state.platform.platform_name()))
        .map_err(|e| e.to_string())?;
    serde_json::to_string_pretty(profile).map_err(|e| format!("导出方案失败：{e}"))
}

fn run_import_backup(
    app: &AppHandle,
    state: &State<'_, LiveRuntime>,
    raw_json: &str,
    replace: bool,
) -> Result<ImportBackupResponse, String> {
    let platform_name = state.platform.platform_name();
    let payload = parse_import_json(raw_json, Some(platform_name))
        .map_err(|e| format!("配置文件解析失败：{e}"))?;
    let is_full_library_backup = matches!(
        &payload,
        remotehub_core::model::ImportedConfigPayload::Remotes { scope, .. } if scope == "library"
    );
    let imported_chat_focus: Option<ChatFocusConfig> = match &payload {
        remotehub_core::model::ImportedConfigPayload::Remotes {
            chat_focus: Some(cf_val),
            ..
        } => Some(
            remotehub_runtime::parse_persisted_chat_focus_value(cf_val)
                .map_err(|e| format!("备份中的聊天聚焦配置无效：{e}"))?,
        ),
        _ if replace && is_full_library_backup => Some(ChatFocusConfig::default()),
        _ => None,
    };
    let cf_text = if let Some(ref cf) = imported_chat_focus {
        Some(
            serde_json::to_string_pretty(cf)
                .map_err(|e| format!("序列化聊天聚焦配置失败：{e}"))?,
        )
    } else {
        None
    };

    // Hold the engine mutex across transactional dual-file disk commit, in-memory apply, and
    // collector publish so neither half-restored state nor out-of-order collector updates can occur!
    let (lib, summary, revision, notes) = {
        let mut eng = state.engine.lock_ok();
        if let Some(ref err) = eng.load_error {
            return Err(format!(
                "{err}。为避免覆盖原文件，已阻止直接导入；请先点击横幅备份原 remotes.json 后再导入。"
            ));
        }
        if imported_chat_focus.is_some() {
            if let Some(ref cf_err) = eng.chat_focus_load_error {
                return Err(format!(
                    "{cf_err}。为避免覆盖损坏的 chat-focus.json，请先备份或修复后再导入。"
                ));
            }
        }
        let mut next_lib = eng.library.clone();
        let summary = next_lib
            .apply_imported_payload(payload, replace)
            .map_err(|e| e.to_string())?;
        remotehub_runtime::normalize_imported_library_with_chat_focus(
            &mut next_lib,
            imported_chat_focus.as_ref(),
        );
        // For merge-import (`!replace`), verify BOTH `remotes.json` AND `chat-focus.json` (when written)
        // were not modified concurrently on disk (R7-01, R8-03)!
        let (new_lib_fp, new_cf_fp) = commit_library_and_chat_focus_checked(
            &eng.config_dir,
            &next_lib,
            Some(platform_name),
            cf_text.as_deref(),
            if replace { None } else { eng.disk_fingerprint() },
            if replace || cf_text.is_none() {
                None
            } else {
                eng.chat_focus_disk_fingerprint()
            },
        )
        .map_err(|e| format!("导入备份写入失败：{e}"))?;

        let notes = eng.apply_committed_state_with_fingerprints(
            next_lib.clone(),
            imported_chat_focus,
            Some(new_lib_fp.clone()),
            new_cf_fp,
            state.platform.as_ref(),
        );
        let force_stop = eng.take_pending_collector_voice_stop();
        let vgen = eng.voice_generation();
        stop_collectors_if_voice_ended(&notes, force_stop, vgen, state);
        publish_committed_collectors(&eng.library, state);
        (eng.library.clone(), summary, Some(new_lib_fp), notes)
    };
    emit_notifications(app, notes);
    Ok(ImportBackupResponse {
        library: lib,
        summary,
        revision,
    })
}

#[tauri::command(async)]
fn import_backup_json(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    raw_json: String,
    replace: bool,
) -> Result<ImportBackupResponse, String> {
    run_import_backup(&app, &state, &raw_json, replace)
}

#[tauri::command(async)]
fn import_profile_json(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    raw_json: String,
    replace: bool,
) -> Result<RemoteLibrary, String> {
    Ok(run_import_backup(&app, &state, &raw_json, replace)?.library)
}

#[tauri::command(async)]
fn rectify_remote_photo(
    rgba: Vec<u8>,
    width: u32,
    height: u32,
    corners: [Point2; 4],
) -> Result<RectifyResponse, String> {
    let (out_w, out_h, out_rgba) =
        rectify_rgba8(&rgba, width, height, corners).map_err(|e| e.to_string())?;
    Ok(RectifyResponse {
        width: out_w,
        height: out_h,
        rgba: out_rgba,
    })
}

// ---------------------------------------------------------------------------
// In-App Updater Commands (Check, Stream Download, Pre-Update Auto-Backup, Launch)
// ---------------------------------------------------------------------------

fn app_display_version(app: &AppHandle) -> String {
    app.package_info().version.to_string()
}

fn save_pre_update_backup(
    eng: &RuntimeEngine,
    platform_name: &str,
    from_version: &str,
    to_version: &str,
) -> Result<Option<String>, String> {
    if let Some(ref err) = eng.load_error {
        return Err(format!("升级前备份中止：主配置文件已损坏（{err}）"));
    }
    if let Some(ref cf_err) = eng.chat_focus_load_error {
        return Err(format!(
            "升级前备份中止：chat-focus.json 已损坏（{cf_err}），为防止备份默认值已停止自动升级"
        ));
    }
    // Always preserve saved settings & chat_focus before upgrade even when remotes is empty (R7-08).
    let now = unix_timestamp_now();
    let mut bundle = RemoteBackupBundle::from_library_full(
        &eng.library,
        serde_json::to_value(&eng.chat_focus).ok(),
        from_version,
        now,
    );
    embed_builtin_photo_if_missing(&mut bundle.remotes);
    let json = bundle
        .to_json_pretty(Some(platform_name))
        .map_err(|e| format!("升级前自动备份失败：{e}"))?;
    let backups_dir = eng.config_dir.join("backups");
    let filename = build_pre_update_backup_filename(from_version, to_version, now);
    let target = backups_dir.join(filename);
    atomic_write(&target, json.as_bytes()).map_err(|e| format!("写入升级前备份失败：{e}"))?;
    prune_old_backups(&backups_dir, MAX_PRE_UPDATE_BACKUPS);
    Ok(Some(target.display().to_string()))
}

#[tauri::command(async)]
fn get_update_settings(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
) -> UpdateSettingsSnapshot {
    let eng = state.engine.lock_ok();
    let prefs = UpdatePreferences::from_settings(&eng.library.settings);
    make_settings_snapshot(&app_display_version(&app), &prefs, &eng.config_dir)
}

#[tauri::command(async)]
fn set_update_settings(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    auto_check: Option<bool>,
    feed_url: Option<String>,
    skipped_version: Option<String>,
) -> Result<UpdateSettingsSnapshot, String> {
    let mut eng = state.engine.lock_ok();
    if let Some(ref err) = eng.load_error {
        return Err(format!(
            "{err}。为避免覆盖损坏的原配置，已阻止修改更新设置；请先备份或修复原 remotes.json。"
        ));
    }
    let mut prefs = UpdatePreferences::from_settings(&eng.library.settings);
    if let Some(v) = auto_check {
        prefs.auto_check = v;
    }
    if let Some(url) = feed_url {
        let trimmed = url.trim().to_string();
        if !trimmed.is_empty() {
            validate_update_url(&trimmed, false).map_err(|e| e.to_string())?;
        }
        prefs.feed_url = trimmed;
    }
    if let Some(skip) = skipped_version {
        prefs.skipped_version = skip.trim().trim_start_matches(['v', 'V']).to_string();
    }
    let mut next_settings = eng.library.settings.clone();
    prefs.apply_to_settings(&mut next_settings);
    let prev_settings = std::mem::replace(&mut eng.library.settings, next_settings);
    if let Err(err) = eng.save_library_guarded(state.platform.platform_name()) {
        eng.library.settings = prev_settings;
        return Err(err);
    }
    let snapshot = make_settings_snapshot(&app_display_version(&app), &prefs, &eng.config_dir);
    drop(eng);
    emit_notifications(&app, vec![UiNotification::LibraryChanged]);
    Ok(snapshot)
}

#[tauri::command]
async fn check_for_update(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    custom_feed_url: Option<String>,
) -> Result<UpdateCheckResult, String> {
    let current_version = app_display_version(&app);
    let prefs = {
        let eng = state.engine.lock_ok();
        UpdatePreferences::from_settings(&eng.library.settings)
    };
    let result =
        fetch_update_check(&current_version, &prefs, custom_feed_url.as_deref(), false).await?;
    *state.checked_release.lock_ok() = result.release.clone();
    Ok(result)
}

struct UpdateInFlightGuard(Arc<AtomicBool>);
impl Drop for UpdateInFlightGuard {
    fn drop(&mut self) {
        self.0.store(false, Ordering::SeqCst);
    }
}

#[tauri::command]
async fn download_update(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    release: ReleaseInfo,
) -> Result<DownloadedUpdate, String> {
    if state
        .update_in_flight
        .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
        .is_err()
    {
        return Err("已有更新下载正在进行中，请等待完成或先取消后再试。".to_string());
    }
    let _in_flight_guard = UpdateInFlightGuard(Arc::clone(&state.update_in_flight));

    // Reset cancel flag BEFORE pre-update backup starts so clicking Cancel during backup is honored!
    state.update_cancel.store(false, Ordering::SeqCst);

    let verified_release = {
        let guard = state.checked_release.lock_ok();
        let checked = guard.as_ref().ok_or_else(|| {
            "尚未完成官方更新检查，请先重新点击「检查更新」后再下载。".to_string()
        })?;
        if checked.version != release.version
            || checked.download_url != release.download_url
            || checked.asset_name != release.asset_name
            || checked.expected_sha256 != release.expected_sha256
        {
            return Err("待下载版本信息与后端最近一次检查结果不一致，请重新检查更新。".to_string());
        }
        if !checked.signature_verified {
            return Err(
                "该版本缺少官方发布者数字签名验证，出于安全原因已拒绝自动下载；请前往官方发布页核对后手动下载。"
                    .to_string(),
            );
        }
        checked.clone()
    };

    let current_version = app_display_version(&app);
    let _ = app.emit(
        "remotehub://update-progress",
        &UpdateProgressEvent {
            stage: "backing_up".to_string(),
            downloaded_bytes: 0,
            total_bytes: verified_release.size_bytes,
            percent: 0,
            message: "升级前正在自动备份全部遥控器配置、照片与按键报文…".to_string(),
        },
    );

    let (updates_dir, backup_path) = {
        let eng = state.engine.lock_ok();
        let backup = save_pre_update_backup(
            &eng,
            state.platform.platform_name(),
            &current_version,
            &verified_release.version,
        )?;
        (eng.config_dir.join("updates"), backup)
    };

    // Preserve and check cancellation requested during pre-update backup (NEVER reset here!).
    if state.update_cancel.load(Ordering::SeqCst) {
        let _ = app.emit(
            "remotehub://update-progress",
            &UpdateProgressEvent {
                stage: "cancelled".to_string(),
                downloaded_bytes: 0,
                total_bytes: verified_release.size_bytes,
                percent: 0,
                message: "已取消下载".to_string(),
            },
        );
        return Err("已取消下载".to_string());
    }
    let cancel_flag = Arc::clone(&state.update_cancel);
    let app_for_emit = app.clone();

    let downloaded = stream_download_and_verify(
        &current_version,
        &updates_dir,
        &verified_release,
        backup_path,
        cancel_flag,
        false,
        move |ev| {
            let _ = app_for_emit.emit("remotehub://update-progress", &ev);
        },
    )
    .await?;

    *state.downloaded_update.lock_ok() = Some(downloaded.clone());
    Ok(downloaded)
}

#[tauri::command(async)]
fn cancel_update_download(state: State<'_, LiveRuntime>) {
    state.update_cancel.store(true, Ordering::SeqCst);
}

#[tauri::command(async)]
fn install_downloaded_update(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
) -> Result<(), String> {
    let downloaded = state
        .downloaded_update
        .lock()
        .unwrap()
        .clone()
        .ok_or_else(|| "尚未下载待安装的新版本".to_string())?;
    let installer_path = PathBuf::from(&downloaded.file_path);
    if !installer_path.is_file() {
        return Err("已下载的安装包不存在，请重新下载".to_string());
    }
    if !downloaded.sha256_verified || !downloaded.signature_verified {
        return Err("安装包未通过官方发布者签名与 SHA-256 校验，出于安全原因拒绝安装".to_string());
    }
    // Defense in depth: verify the file on disk still matches the SHA-256 computed during download.
    let disk_sha = sha256_of_file(&installer_path)?;
    if !disk_sha.eq_ignore_ascii_case(&downloaded.sha256) {
        return Err("安装包文件在磁盘上已变动，出于安全原因已取消安装，请重新下载".to_string());
    }

    // Launch installer FIRST so if spawning fails, the running desktop app stays completely intact!
    launch_installer(&installer_path)?;

    // Installer successfully launched -> cleanly release collectors, held keys, and exit.
    state.quitting.store(true, Ordering::SeqCst);
    state.stop_flag.store(true, Ordering::SeqCst);
    let _ = state.engine.lock_ok().shutdown(state.platform.as_ref());
    *state.usb_collector.lock_ok() = None;
    #[cfg(target_os = "macos")]
    {
        *state.mac_helper.lock_ok() = None;
    }
    *state.ble_collector.lock_ok() = None;
    // Join their workers, which may wait on these slots: drop them outside the locks.
    #[cfg(any(target_os = "macos", target_os = "windows"))]
    {
        let ble_voice = state.system_ble_voice.lock_ok().take();
        drop(ble_voice);
    }
    #[cfg(target_os = "windows")]
    {
        let etw_keys = state.win_etw_keys.lock_ok().take();
        drop(etw_keys);
    }
    #[cfg(target_os = "macos")]
    {
        // Joins its worker, which may wait on this slot: drop it outside the lock.
                let btle_keys = state.mac_btle_keys.lock_ok().take();
        drop(btle_keys);
        *state.mac_hid.lock_ok() = None;
    }
    #[cfg(target_os = "windows")]
    {
        *state.win_hid.lock_ok() = None;
    }
    #[cfg(target_os = "linux")]
    {
        *state.linux_hid.lock_ok() = None;
    }

    let app_exit = app.clone();
    thread::spawn(move || {
        thread::sleep(Duration::from_millis(250));
        app_exit.exit(0);
    });
    Ok(())
}

/// 补键组件 state for the settings page and the add dialog.
#[derive(Debug, Serialize)]
pub struct KeyTopUpStatus {
    /// This platform has a 补键组件 (macOS: Bluetooth logging profile; Windows: BthPort ETW
    /// service).
    pub supported: bool,
    pub installed: bool,
    /// Installed, but Windows must restart once before it reads the dropped keys.
    pub restart_needed: bool,
}

/// What the Windows 补键组件 actually saw in this run: `Some(true)` once a full key report came
/// through (BthPort sensitive logging is in effect), `Some(false)` when reports came cut off (a
/// restart is due). BthPort reads its settings only at boot, so this holds for the whole run and
/// beats the boot-time guess either way (removing and re-adding the component without a restart
/// keeps it working, yet looks like "written after boot").
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
static KEYTAP_EVIDENCE: std::sync::Mutex<Option<bool>> = std::sync::Mutex::new(None);

#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn set_keytap_evidence(full_reports: bool) {
    *KEYTAP_EVIDENCE.lock().unwrap_or_else(|e| e.into_inner()) = Some(full_reports);
}

/// Restart still due: the component's own evidence when there is any, else the boot-time guess.
#[cfg_attr(not(target_os = "windows"), allow(dead_code))]
fn keytap_restart_needed(installed: bool, written_after_boot: bool, evidence: Option<bool>) -> bool {
    installed && evidence.map_or(written_after_boot, |full| !full)
}

#[tauri::command(async)]
fn key_topup_status() -> KeyTopUpStatus {
    #[cfg(target_os = "macos")]
    {
        KeyTopUpStatus {
            supported: true,
            installed: remotehub_hal_macos::bluetooth_logging_profile_installed(),
            restart_needed: false,
        }
    }
    #[cfg(target_os = "windows")]
    {
        let st = remotehub_hal_windows::keytap_state();
        let evidence = *KEYTAP_EVIDENCE.lock().unwrap_or_else(|e| e.into_inner());
        KeyTopUpStatus {
            supported: true,
            installed: st.installed && st.running,
            restart_needed: keytap_restart_needed(st.installed, st.restart_needed, evidence),
        }
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    {
        KeyTopUpStatus {
            supported: false,
            installed: false,
            restart_needed: false,
        }
    }
}

/// Run `10RemoteHubDriverService.exe <action>` elevated (UAC) and read its JSON result.
#[cfg(target_os = "windows")]
fn run_keytap_helper(action: &str, label: &str) -> Result<serde_json::Value, String> {
    let exe = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|d| d.join("10RemoteHubDriverService.exe")))
        .unwrap_or_else(|| PathBuf::from("10RemoteHubDriverService.exe"));
    let out = std::env::temp_dir().join(format!("10remotehub-keytap-{}.json", std::process::id()));
    let _ = std::fs::remove_file(&out);
    let args = format!("{action} --out \"{}\"", out.display());
    let run = remotehub_hal_windows::run_elevated_helper(&exe, &args, 60_000, label);
    let result = std::fs::read_to_string(&out)
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok());
    let _ = std::fs::remove_file(&out);
    match (run, result) {
        (_, Some(v)) if v["ok"].as_bool() == Some(true) => Ok(v),
        (_, Some(v)) => Err(v["message"].as_str().unwrap_or("补键组件操作失败").to_string()),
        (Err(e), None) => Err(e),
        (Ok(()), None) => Err("补键组件没有返回结果，请重试".into()),
    }
}

/// macOS: hand the bundled logging profile to the system (which then asks the user to review and
/// install it in System Settings) and open Device Management. Windows: install the key-recovery
/// service with UAC. Returns a hint for the user (empty when nothing more is needed).
#[tauri::command(async)]
fn install_key_topup(app: AppHandle) -> Result<String, String> {
    #[cfg(target_os = "windows")]
    {
        let _ = app;
        let v = run_keytap_helper("--install-keytap", "安装补键组件")?;
        return Ok(if v["restart_required"].as_bool() == Some(true) {
            "补键组件已装好，重启一次电脑后生效：请点「开始 → 电源 → 重启」（关机再开机不算：Windows 的快速启动会跳过这一步）。".into()
        } else {
            "补键组件已装好。".into()
        });
    }
    #[cfg(target_os = "macos")]
    {
        const NAME: &str = "RemoteHub-BluetoothLogging.mobileconfig";
        let res = app.path().resource_dir().map_err(|e| e.to_string())?;
        let src = [res.join("resources").join(NAME), res.join(NAME)]
            .into_iter()
            .find(|p| p.is_file())
            .ok_or_else(|| "安装包里缺少补键组件文件，请重新安装 10RemoteHub".to_string())?;
        let dst = std::env::temp_dir().join(NAME);
        std::fs::copy(&src, &dst).map_err(|e| format!("准备补键组件失败：{e}"))?;
        std::process::Command::new("/usr/bin/open")
            .arg(&dst)
            .status()
            .map_err(|e| format!("打开补键组件失败：{e}"))?;
        open_profiles_settings()?;
        Ok("请在系统设置「设备管理」里双击「10RemoteHub 补键组件」并点「安装」。".into())
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    {
        let _ = app;
        Err("这台电脑暂不需要补键组件".into())
    }
}

/// Remove the 补键组件 (Windows: with UAC; macOS: profiles are removed in System Settings).
#[tauri::command(async)]
fn uninstall_key_topup() -> Result<String, String> {
    #[cfg(target_os = "windows")]
    {
        run_keytap_helper("--uninstall-keytap", "移除补键组件")?;
        return Ok("补键组件已移除。".into());
    }
    #[cfg(target_os = "macos")]
    {
        open_profiles_settings()?;
        Ok("请在系统设置「设备管理」里选中「10RemoteHub 补键组件」后点「−」移除。".into())
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    {
        Err("这台电脑没有补键组件".into())
    }
}

#[derive(Debug, Clone, Default, serde::Serialize)]
struct VirtualKeyboardStatus {
    supported: bool,
    package_present: bool,
    driver_installed: bool,
    service_running: bool,
    ready: bool,
}

#[tauri::command(async)]
fn virtual_keyboard_status() -> VirtualKeyboardStatus {
    #[cfg(target_os = "windows")]
    {
        let st = remotehub_hal_windows::winuhid_state();
        VirtualKeyboardStatus {
            supported: st.supported,
            package_present: st.package_present,
            driver_installed: st.driver_installed,
            service_running: st.service_running,
            ready: st.ready,
        }
    }
    #[cfg(not(target_os = "windows"))]
    {
        VirtualKeyboardStatus::default()
    }
}

/// Install the optional WinUHid UMDF virtual keyboard driver & service (Windows, UAC, no reboot).
#[tauri::command(async)]
fn install_virtual_keyboard() -> Result<String, String> {
    #[cfg(target_os = "windows")]
    {
        let v = run_keytap_helper("--install-winuhid", "安装驱动级虚拟键盘")?;
        remotehub_hal_windows::invalidate_client_cache();
        return Ok(v["message"]
            .as_str()
            .unwrap_or("驱动级虚拟键盘已安装并就绪（无需重启）。")
            .to_string());
    }
    #[cfg(not(target_os = "windows"))]
    {
        Err("仅 Windows 需要驱动级虚拟键盘".into())
    }
}

/// Remove the optional WinUHid UMDF virtual keyboard driver & service (Windows, UAC).
#[tauri::command(async)]
fn uninstall_virtual_keyboard() -> Result<String, String> {
    #[cfg(target_os = "windows")]
    {
        let v = run_keytap_helper("--uninstall-winuhid", "移除驱动级虚拟键盘")?;
        remotehub_hal_windows::invalidate_client_cache();
        return Ok(v["message"]
            .as_str()
            .unwrap_or("已移除驱动级虚拟键盘。")
            .to_string());
    }
    #[cfg(not(target_os = "windows"))]
    {
        Err("仅 Windows 使用驱动级虚拟键盘".into())
    }
}

/// System Settings → General → Device Management (install or remove the 补键组件).
#[tauri::command(async)]
fn open_profiles_settings() -> Result<(), String> {
    #[cfg(target_os = "macos")]
    {
        std::process::Command::new("/usr/bin/open")
            .arg("x-apple.systempreferences:com.apple.Profiles-Settings.extension")
            .status()
            .map(|_| ())
            .map_err(|e| format!("打开系统设置失败：{e}"))
    }
    #[cfg(not(target_os = "macos"))]
    {
        Err("仅 macOS 使用描述文件".into())
    }
}

#[tauri::command(async)]
fn open_external_url(url: String) -> Result<(), String> {
    let valid = validate_update_url(&url, false).map_err(|e| e.to_string())?;
    open_folder_or_url(&valid)
}

#[tauri::command(async)]
fn open_backups_folder(state: State<'_, LiveRuntime>) -> Result<(), String> {
    let backups_dir = state.engine.lock_ok().config_dir.join("backups");
    std::fs::create_dir_all(&backups_dir).map_err(|e| format!("无法打开备份目录：{e}"))?;
    open_folder_or_url(&backups_dir.display().to_string())
}

#[tauri::command(async)]
fn set_voice_hud_enabled(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    enabled: bool,
) -> Result<(), String> {
    let notes = state
        .engine
        .lock()
        .unwrap()
        .set_voice_hud_enabled(enabled, state.platform.platform_name())?;
    emit_notifications(&app, notes);
    Ok(())
}

#[tauri::command(async)]
fn set_release_webview_on_close(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    enabled: bool,
) -> Result<(), String> {
    let mut eng = state.engine.lock_ok();
    if let Some(ref err) = eng.load_error {
        return Err(format!(
            "{err}。为避免覆盖损坏的原配置，已阻止修改省内存设置；请先备份或修复原 remotes.json。"
        ));
    }
    let prev = eng.library.settings.insert(
        RELEASE_WEBVIEW_SETTING_KEY.to_string(),
        serde_json::Value::Bool(enabled),
    );
    if let Err(err) = eng.save_library_guarded(state.platform.platform_name()) {
        match prev {
            Some(old) => {
                eng.library
                    .settings
                    .insert(RELEASE_WEBVIEW_SETTING_KEY.to_string(), old);
            }
            None => {
                eng.library.settings.remove(RELEASE_WEBVIEW_SETTING_KEY);
            }
        }
        return Err(err);
    }
    drop(eng);
    if enabled {
        // If HUD is already hidden, release it so enabling low-memory mode takes effect promptly.
        release_idle_hud_now(&app);
    }
    emit_notifications(&app, vec![UiNotification::LibraryChanged]);
    Ok(())
}

#[tauri::command(async)]
fn release_webview_memory(app: AppHandle) -> bool {
    release_webview_memory_now(&app)
}

#[tauri::command(async)]
fn take_pending_navigate(state: State<'_, LiveRuntime>) -> Option<String> {
    state.pending_navigate.lock_ok().take()
}

#[tauri::command(async)]
fn set_onboarding_completed(
    app: AppHandle,
    state: State<'_, LiveRuntime>,
    completed: bool,
) -> Result<(), String> {
    let mut eng = state.engine.lock_ok();
    if let Some(ref err) = eng.load_error {
        return Err(format!(
            "{err}。为避免覆盖损坏的原配置，已阻止写入引导状态；请先备份或修复原 remotes.json。"
        ));
    }
    let prev = eng.library.settings.insert(
        "onboarding_completed".to_string(),
        serde_json::Value::Bool(completed),
    );
    if let Err(err) = eng.save_library_guarded(state.platform.platform_name()) {
        match prev {
            Some(old) => {
                eng.library
                    .settings
                    .insert("onboarding_completed".to_string(), old);
            }
            None => {
                eng.library.settings.remove("onboarding_completed");
            }
        }
        return Err(err);
    }
    drop(eng);
    emit_notifications(&app, vec![UiNotification::LibraryChanged]);
    Ok(())
}

fn start_cli_ipc(app: &AppHandle, cfg_dir: PathBuf, server: CliIpcServer) {
    let rt = app.state::<LiveRuntime>();
    let eng_ipc = Arc::clone(&rt.engine);
    let plat_ipc = Arc::clone(&rt.platform);
    let stop_ipc = Arc::clone(&rt.stop_flag);
    let app_ipc = app.clone();
    {
        let _ = thread::Builder::new()
            .name("remotehub-cli-ipc".to_string())
            .spawn(move || {
                while !stop_ipc.load(Ordering::Relaxed) {
                    let _ = server.accept_one(|cmd, _payload| match cmd {
                        #[cfg(feature = "mapping-e2e")]
                        cmd if mapping_e2e::handles(cmd) => mapping_e2e::dispatch(&app_ipc, cmd, _payload),
                        "show" => {
                            show_main_window(&app_ipc);
                            CliIpcResponse {
                                ok: true,
                                payload: json!({"ok": true, "shown": true}),
                            }
                        }
                        "release_ui" => {
                            let released = release_webview_memory_now(&app_ipc);
                            CliIpcResponse {
                                ok: true,
                                payload: json!({"ok": true, "released": released}),
                            }
                        }
                        "window_state" => {
                            let rt_ipc = app_ipc.state::<LiveRuntime>();
                            CliIpcResponse {
                                ok: true,
                                payload: json!({
                                    "ok": true,
                                    "main_alive": app_ipc.get_webview_window("main").is_some(),
                                    "hud_alive": app_ipc.get_webview_window("hud").is_some(),
                                    "release_on_close": should_release_webview_on_close(&rt_ipc),
                                }),
                            }
                        }
                        "status" => {
                            let eng = eng_ipc.lock_ok();
                            CliIpcResponse {
                                ok: true,
                                payload: json!({
                                    "ok": true,
                                    "mode": "online",
                                    "remotes": eng.library.remotes.len(),
                                    "status": eng.status,
                                }),
                            }
                        }
                        "reload" => {
                            let rt_ipc = app_ipc.state::<LiveRuntime>();
                            // Load BOTH files under ONE shared OS lock inside the engine mutex,
                            // apply read-only via `apply_committed_state`, and arm `load_error`
                            // if `remotes.json` is corrupt so GUI saves NEVER overwrite it (R5-04, R5-08)!
                            let (notes_to_emit, reload_err) = {
                                let mut eng = eng_ipc.lock_ok();
                                let ((lib_res, cf_raw_res), lib_fp, cf_fp) =
                                    remotehub_core::model::load_library_and_chat_focus_with_fingerprints(
                                        &cfg_dir,
                                    );
                                match lib_res {
                                    Ok((lib, _)) => {
                                        let (parsed_cf, cf_err) = match cf_raw_res {
                                            Ok(Some(raw)) => match remotehub_runtime::parse_persisted_chat_focus_json(&raw) {
                                                Ok(cfg) => (Some(cfg), None),
                                                Err(e) => (None, Some(e)),
                                            },
                                            Ok(None) => (Some(ChatFocusConfig::default()), None),
                                            Err(e) => (None, Some(e.to_string())),
                                        };
                                        if let Some(ref e) = cf_err {
                                            eng.chat_focus_load_error = Some(format!(
                                                "读取 chat-focus.json 失败（已保护原文件未被覆盖）：{e}"
                                            ));
                                        }
                                        let notes = eng.apply_committed_state_with_fingerprints(
                                            lib,
                                            parsed_cf,
                                            lib_fp,
                                            cf_fp,
                                            plat_ipc.as_ref(),
                                        );
                                        let force_stop =
                                            eng.take_pending_collector_voice_stop();
                                        let vgen = eng.voice_generation();
                                        stop_collectors_if_voice_ended(
                                            &notes,
                                            force_stop,
                                            vgen,
                                            &rt_ipc,
                                        );
                                        publish_committed_collectors(
                                            &eng.library,
                                            &rt_ipc,
                                        );
                                        match cf_err {
                                            None => (notes, None),
                                            Some(e) => (
                                                notes,
                                                Some(format!(
                                                    "主配置已重载，但读取 chat-focus.json 失败：{e}"
                                                )),
                                            ),
                                        }
                                    }
                                    Err(err) => {
                                        eng.load_error = Some(format!(
                                            "读取现有配置文件失败（已保护原文件未被覆盖）：{err}"
                                        ));
                                        (
                                            vec![UiNotification::LibraryChanged],
                                            Some(err.to_string()),
                                        )
                                    }
                                }
                            };
                            if !notes_to_emit.is_empty() {
                                emit_notifications(&app_ipc, notes_to_emit);
                            }
                            match reload_err {
                                None => CliIpcResponse {
                                    ok: true,
                                    payload: json!({"ok": true, "reloaded": true}),
                                },
                                Some(err) => CliIpcResponse {
                                    ok: false,
                                    payload: json!({
                                        "ok": false,
                                        "reloaded": false,
                                        "error": err,
                                    }),
                                },
                            }
                        }
                        _ => CliIpcResponse {
                            ok: false,
                            payload: json!({"error": "unknown_command"}),
                        },
                    });
                }
            });
    }

}

pub fn run_smoke() {
    let platform = create_platform_backend();
    let mut eng = RuntimeEngine::new(default_config_dir(), None);
    eng.diagnostics.push(DiagnosticEvent::AppStarted {
        version: env!("CARGO_PKG_VERSION").to_string(),
        platform: platform.platform_name().to_string(),
    });
    let payload = DiagnosticsBundle {
        version: env!("CARGO_PKG_VERSION").to_string(),
        platform: platform.platform_name().to_string(),
        source_status: eng.status.clone(),
        permissions: platform.permissions_status(),
        recent_events: eng.diagnostics.snapshot(),
    };
    println!("{}", serde_json::to_string_pretty(&payload).unwrap());
}

/// `10RemoteHub --list-devices`: what the add dialog would list, and the devices it skips
/// (with why), as JSON on stdout.
pub fn run_list_devices() {
    let platform = create_platform_backend();
    let out = serde_json::json!({
        "detected": platform.list_detected_devices(),
        "unlisted": platform.list_unlisted_devices(),
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
}

/// `10RemoteHub --check-virtual-mic`: 「检查虚拟声卡」 from the command line (JSON on stdout).
/// Exit code 0 when the tone came back, 1 when it did not, 2 when the check could not run.
pub fn run_check_virtual_mic() -> i32 {
    match create_platform_backend().check_virtual_mic(None) {
        Ok(r) => {
            println!("{}", serde_json::to_string_pretty(&r).unwrap_or_default());
            if r.detected { 0 } else { 1 }
        }
        Err(e) => {
            eprintln!("{e}");
            2
        }
    }
}

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    run_with_options(None, false);
}

pub fn run_with_options(config_dir_override: Option<PathBuf>, start_hidden: bool) {
    run_desktop(config_dir_override, start_hidden, false);
}

#[cfg(feature = "mapping-e2e")]
mod mapping_e2e;

#[cfg(feature = "mapping-e2e")]
pub fn run_mapping_e2e(config_dir: Option<PathBuf>) -> Result<(), String> {
    let dir = mapping_e2e::check_config_dir(config_dir, &default_config_dir())?;
    run_desktop(Some(dir), true, true);
    Ok(())
}

fn run_desktop(config_dir_override: Option<PathBuf>, start_hidden: bool, _mapping_e2e: bool) {
    let has_config_dir_override = config_dir_override.is_some();
    let config_dir = config_dir_override.unwrap_or_else(default_config_dir);
    install_panic_log(&config_dir);
    #[cfg(target_os = "windows")]
    let win_platform = Arc::new(remotehub_hal_windows::WinPlatformBackend::new());
    #[cfg(target_os = "windows")]
    win_platform.set_state_dir(&config_dir);
    #[cfg(target_os = "windows")]
    let platform: Arc<dyn PlatformBackend> = win_platform.clone();
    #[cfg(target_os = "linux")]
    let platform: Arc<dyn PlatformBackend> = {
        let linux_platform = Arc::new(remotehub_hal_linux::LinuxPlatformBackend::new());
        linux_platform.set_state_dir(&config_dir);
        linux_platform
    };
    #[cfg(all(
        not(target_os = "windows"),
        not(target_os = "linux"),
        not(all(feature = "mapping-e2e", target_os = "macos"))
    ))]
    let platform = create_platform_backend();
    #[cfg(all(feature = "mapping-e2e", target_os = "macos"))]
    let platform: Arc<dyn PlatformBackend> = if _mapping_e2e {
        Arc::new(remotehub_hal_macos::MacPlatformBackend::for_mapping_e2e())
    } else {
        create_platform_backend()
    };

    let mut engine = RuntimeEngine::new(config_dir.clone(), None);
    let _ = engine.refresh_status(platform.as_ref());
    engine.diagnostics.push(DiagnosticEvent::AppStarted {
        version: env!("CARGO_PKG_VERSION").to_string(),
        platform: platform.platform_name().to_string(),
    });
    let engine = Arc::new(Mutex::new(engine));
    let stop_flag = Arc::new(AtomicBool::new(false));
    let quitting = Arc::new(AtomicBool::new(false));
    let paused = Arc::new(AtomicBool::new(false));
    let epoch = Instant::now();

    let phone_remote = phone_remote_cmds::create_phone_server(
        &config_dir,
        Arc::clone(&platform),
        Arc::clone(&engine),
    );

    let runtime = LiveRuntime {
        engine: Arc::clone(&engine),
        platform: Arc::clone(&platform),
        phone_remote,
        usb_collector: Mutex::new(None),
        #[cfg(target_os = "macos")]
        mac_helper: Mutex::new(None),
        ble_collector: Mutex::new(None),
        #[cfg(any(target_os = "macos", target_os = "windows"))]
        system_ble_voice: Mutex::new(None),
        #[cfg(target_os = "windows")]
        win_etw_keys: Mutex::new(None),
        #[cfg(target_os = "macos")]
        mac_btle_keys: Mutex::new(None),
        #[cfg(target_os = "macos")]
        mac_hid: Mutex::new(None),
        #[cfg(target_os = "windows")]
        win_hid: Mutex::new(None),
        #[cfg(target_os = "linux")]
        linux_hid: Mutex::new(None),
        voice_dispatch_gate: Arc::new(Mutex::new(0)),
        stop_flag: Arc::clone(&stop_flag),
        quitting: Arc::clone(&quitting),
        paused: Arc::clone(&paused),
        update_cancel: Arc::new(AtomicBool::new(false)),
        update_in_flight: Arc::new(AtomicBool::new(false)),
        checked_release: Mutex::new(None),
        downloaded_update: Mutex::new(None),
        ui_locale_hint: AtomicU8::new(0),
        pending_navigate: Mutex::new(None),
        hud_idle_gen: Arc::new(AtomicU64::new(0)),
        epoch,
    };

    let mut context = tauri::generate_context!();
    if !_mapping_e2e {
        for window in &mut context.config_mut().app.windows {
            if window.label == "hud" {
                // Always lazy-create the floating HUD on demand so background RAM stays minimal.
                window.create = false;
            } else if window.label == "main" && start_hidden {
                // Silent autostart (`--start-hidden`): skip creating the main WebView at boot.
                window.create = false;
                window.visible = false;
            }
        }
    }
    #[cfg(feature = "mapping-e2e")]
    {
        if _mapping_e2e {
            for window in &mut context.config_mut().app.windows {
                if window.label == "hud" {
                    window.data_directory = Some(config_dir.join("webview"));
                } else {
                    window.create = false;
                }
            }
        }
    }
    let app = tauri::Builder::default()
        .manage(runtime)
        .on_window_event(|window, event| {
            let label = window.label();
            if label == "main" {
                match event {
                    WindowEvent::CloseRequested { api, .. } => {
                        let rt = window.state::<LiveRuntime>();
                        if !rt.quitting.load(Ordering::Relaxed) {
                            let release_now = should_release_webview_on_close(&rt)
                                && !rt.update_in_flight.load(Ordering::Relaxed);
                            #[cfg(target_os = "macos")]
                            set_dock_visible(window.app_handle(), false);
                            if !release_now {
                                api.prevent_close();
                                let _ = window.hide();
                            }
                            // When `release_now` is true, allow the native close to destroy the
                            // WebView cleanly without calling `destroy()` inside the callback;
                            // `RunEvent::ExitRequested` keeps the resident tray process alive.
                        }
                    }
                    WindowEvent::Destroyed => {
                        let rt = window.state::<LiveRuntime>();
                        if !rt.quitting.load(Ordering::Relaxed) {
                            #[cfg(target_os = "macos")]
                            set_dock_visible(window.app_handle(), false);
                            if should_release_webview_on_close(&rt) {
                                release_idle_hud_now(window.app_handle());
                            }
                            refresh_tray_menu(window.app_handle());
                        }
                    }
                    _ => {}
                }
            } else if label == "hud" {
                if let WindowEvent::Destroyed = event {
                    let rt = window.state::<LiveRuntime>();
                    if !rt.quitting.load(Ordering::Relaxed) {
                        refresh_tray_menu(window.app_handle());
                    }
                }
            }
        })
        .setup(move |app| {
            let handle = app.handle().clone();
            let rt = handle.state::<LiveRuntime>();

            // -1. Acquire primary-instance ownership AND publish local control channel BEFORE
            // starting collectors/HID/tray (R5-16, R6-15, V0.3.2 app.py:37).
            let cfg_dir = rt.engine.lock_ok().config_dir.clone();
            let ipc_server = match CliIpcServer::bind(&cfg_dir) {
                Ok(srv) => srv,
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if start_hidden {
                        #[cfg(target_os = "macos")]
                        app.set_activation_policy(tauri::ActivationPolicy::Accessory);
                    } else {
                        let _ = remotehub_runtime::send_live_request(
                            &cfg_dir,
                            "show",
                            json!({}),
                        );
                    }
                    rt.quitting.store(true, Ordering::SeqCst);
                    handle.exit(0);
                    return Ok(());
                }
                Err(e) => {
                    // Fail closed on any non-AlreadyExists lock/channel failure: NEVER start
                    // duplicate collectors; report the exact reason in UI & stderr (R6-15).
                    let msg = format!(
                        "无法获取单实例锁或发布本地控制通道（已停止启动后台采集以避免多开冲突）：{e}"
                    );
                    eprintln!("[10RemoteHub] {msg}");
                    rt.engine.lock_ok().load_error = Some(msg.clone());
                    if start_hidden {
                        #[cfg(target_os = "macos")]
                        app.set_activation_policy(tauri::ActivationPolicy::Regular);
                        show_main_window(&handle);
                    }
                    emit_notifications(
                        &handle,
                        vec![UiNotification::Toast {
                            message: msg,
                            is_error: true,
                        }],
                    );
                    return Ok(());
                }
            };

            // 0. Configure system tray / menu bar resident icon + floating HUD click-through
            #[cfg(target_os = "windows")]
            fit_main_window_to_screen(&handle);
            if start_hidden {
                // Set Accessory directly on `&mut App` before `app.run()` starts so macOS does not
                // apply `Regular` activation policy (Dock icon flash) during `applicationDidFinishLaunching`.
                #[cfg(target_os = "macos")]
                app.set_activation_policy(tauri::ActivationPolicy::Accessory);
                if let Some(main_win) = app.get_webview_window("main") {
                    let _ = main_win.hide();
                }
            }
            if let Some(hud) = app.get_webview_window("hud") {
                let _ = hud.set_ignore_cursor_events(true);
                #[cfg(target_os = "macos")]
                let _ = hud.set_visible_on_all_workspaces(true);
            }
            #[cfg(feature = "mapping-e2e")]
            if _mapping_e2e {
                if let Some(dict) = load_bundled_dictionary(&handle) {
                    rt.engine.lock_ok().set_dictionary(dict);
                }
                app.manage(mapping_e2e::TestSession::default());
                mapping_e2e::start_tick(&handle);
                start_cli_ipc(&handle, cfg_dir, ipc_server);
                return Ok(());
            }

            // Upgrade legacy autostart entries (created before `--start-hidden` was passed) in
            // place so existing users also boot silently into the tray / menu bar.
            if !has_config_dir_override {
                if let Err(e) = rt.platform.migrate_autostart_if_needed() {
                    eprintln!("[10RemoteHub] migrate autostart: {e}");
                }
            }

            match build_tray_menu(&handle) {
                Ok(menu) => {
                    let init_en = {
                        let lib = rt.engine.lock_ok().library.clone();
                        is_english_ui(&rt, &lib)
                    };
                    let mut builder = TrayIconBuilder::with_id(TRAY_ID)
                        .menu(&menu)
                        .tooltip(tray_tooltip_text(init_en))
                        .show_menu_on_left_click(cfg!(target_os = "macos"))
                        .on_menu_event(|app_h, ev| handle_tray_menu_event(app_h, ev.id().as_ref()))
                        .on_tray_icon_event(|tray, ev| {
                            if let TrayIconEvent::Click {
                                button: MouseButton::Left,
                                button_state: MouseButtonState::Up,
                                ..
                            } = ev
                            {
                                #[cfg(not(target_os = "macos"))]
                                show_main_window(tray.app_handle());
                                #[cfg(target_os = "macos")]
                                let _ = tray;
                            }
                        });
                    if let Some(icon) = app.default_window_icon().cloned() {
                        builder = builder.icon(icon);
                    }
                    let _ = builder.build(app);
                }
                Err(e) => eprintln!("[10RemoteHub] tray menu: {e}"),
            }

            // 1. Load bundled offline nine-key dictionary
            if let Some(dict) = load_bundled_dictionary(&handle) {
                rt.engine.lock_ok().set_dictionary(dict);
            }

            // 1b. Bind & auto-start LAN Phone QR Remote if previously enabled by the user
            phone_remote_cmds::install_phone_remote_log(&default_config_dir().join("logs"));
            phone_remote_cmds::bind_phone_events(&handle, &rt.phone_remote);
            if rt.phone_remote.config().enabled {
                if let Err(e) = rt.phone_remote.start() {
                    eprintln!("[10RemoteHub] phone remote start: {e}");
                }
                refresh_tray_menu(&handle);
            }


            // 2. Start external USB Bluetooth dongle BLE direct collector (FIBER0D / ATV Voice / BLE HOGP)
            // Callbacks hold ONLY lightweight `BleVoiceHandle` (never `Weak<BleDongleCollector>`)
            // so a worker thread can NEVER drop the last `Arc` and self-join deadlock (R6-09)!
            let ble_cfg_dir = cfg_dir.clone();
            let ble_bond_dir = cfg_dir.clone();
            let ble_handle_cell: Arc<OnceLock<remotehub_ble_hci_direct::BleVoiceHandle>> =
                Arc::new(OnceLock::new());
            let ble_handle_cb = Arc::clone(&ble_handle_cell);
            let eng_ble = Arc::clone(&rt.engine);
            let plat_ble = Arc::clone(&rt.platform);
            let app_ble = handle.clone();
            let vgate_ble = Arc::clone(&rt.voice_dispatch_gate);
            let epoch_ble = rt.epoch;
            let ble_collector = Arc::new(BleDongleCollector::spawn_with_source(
                ble_cfg_dir,
                move |src_id, ev| {
                    let now_ms = epoch_ble.elapsed().as_millis() as u64;
                    let connected_peer = match &ev {
                        SourceEvent::StatusChanged(st)
                            if st.transport == TransportKind::BleDirect
                                && st.keys == ChannelHealth::Ready =>
                        {
                            st.source_id.strip_prefix("ble:").map(str::to_string)
                        }
                        _ => None,
                    };
                    let (voice_cmd, vgen, target, notes) = {
                        let mut eng = eng_ble.lock_ok();
                        let (vc, mut ns) =
                            eng.handle_source_event_from(Some(src_id), ev, now_ms, plat_ble.as_ref());
                        if let Some(peer) = connected_peer {
                            ns.extend(adopt_bonded_ble_voice_protocol(
                                &mut eng,
                                &ble_bond_dir,
                                &peer,
                                plat_ble.as_ref(),
                            ));
                        }
                        let force_stop = eng.take_pending_collector_voice_stop();
                        let cmd = if force_stop { Some(false) } else { vc };
                        (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                    };
                    if let (Some(active), Some(ble_vh)) = (voice_cmd, ble_handle_cb.get()) {
                        if !active || target == VoiceTarget::Ble {
                            dispatch_voice_command(&vgate_ble, vgen, active, || {
                                ble_vh.set_voice_active(active);
                            });
                        }
                    }
                    emit_notifications(&app_ble, notes);
                },
            ));
            let ble_vh = ble_collector.voice_handle();
            let _ = ble_handle_cell.set(ble_vh.clone());
            *rt.ble_collector.lock_ok() = Some(Arc::clone(&ble_collector));
            sync_preferred_ble_remote(&rt.engine.lock_ok().library, &rt.ble_collector);

            // 2a. 补键组件: keys of a remote on the computer's own Bluetooth that the OS drops.
            // macOS reads them from the Bluetooth log (needs the logging profile; `log stream`
            // runs only while a remote is followed); Windows gets them from the 补键组件 service
            // (BthPort ETW, installed once with admin rights).
            #[cfg(target_os = "macos")]
            let btle_keys_handle = {
                let app_bk = handle.clone();
                let keys = Arc::new(remotehub_hal_macos::BtleLogKeys::new(move |ev| {
                    use remotehub_hal_macos::BtleLogKeyEvent;
                    match ev {
                        BtleLogKeyEvent::Source(ev) => feed_recovered_key(&app_bk, ev),
                        BtleLogKeyEvent::KeysHidden => {
                            let (vendor, product) = SYSTEM_BLE_PEER.lock_ok().1.unwrap_or((0, 0));
                            emit_notifications(
                                &app_bk,
                                vec![
                                    UiNotification::KeysDropped { vendor, product },
                                    UiNotification::Toast {
                                        message: "这只遥控器的按键被 macOS 拦下了：到「通用设置 → 补键组件」一键安装即可使用，或改用蓝牙棒直连。".into(),
                                        is_error: true,
                                    },
                                ],
                            )
                        }
                    }
                }));
                let h = keys.handle();
                *rt.mac_btle_keys.lock_ok() = Some(keys);
                h
            };
            // The built-in Bluetooth voice link (2a'), for the 补键组件 to ask its query again.
            #[cfg(target_os = "windows")]
            let etw_voice_cell: Arc<OnceLock<SystemBleVoiceHandle>> = Arc::new(OnceLock::new());
            #[cfg(target_os = "windows")]
            let etw_keys_handle = {
                let app_ek = handle.clone();
                let voice_ek = Arc::clone(&etw_voice_cell);
                let keys = Arc::new(remotehub_hal_windows::EtwKeys::new(move |ev| {
                    use remotehub_hal_windows::EtwKeysEvent;
                    match ev {
                        EtwKeysEvent::Source(ev) => {
                            set_keytap_evidence(true);
                            feed_recovered_key(&app_ek, ev)
                        }
                        EtwKeysEvent::RestartNeeded => {
                            set_keytap_evidence(false);
                            emit_notifications(
                                &app_ek,
                                vec![UiNotification::Toast {
                                    message: "补键组件已装好，但要重启一次电脑后才能读到这只遥控器的按键：请点「开始 → 电源 → 重启」（关机再开机不算：Windows 的快速启动会跳过这一步）。".into(),
                                    is_error: true,
                                }],
                            )
                        }
                        EtwKeysEvent::TargetSent => {
                            if let Some(voice) = voice_ek.get() {
                                voice.requery_caps();
                            }
                        }
                    }
                }));
                let h = keys.handle();
                *rt.win_etw_keys.lock_ok() = Some(keys);
                h
            };

            // 2a'. Voice of a remote paired to the computer's own Bluetooth (ATV Voice service):
            // idle until the remote in use needs it. Its keys keep coming from the OS HID reader
            // (step 3), topped up by 2a.
            #[cfg(any(target_os = "macos", target_os = "windows"))]
            {
                let app_sv = handle.clone();
                let sv_cell: Arc<OnceLock<SystemBleVoiceHandle>> = Arc::new(OnceLock::new());
                let sv_cell_cb = Arc::clone(&sv_cell);
                #[cfg(target_os = "macos")]
                let keys_sv = btle_keys_handle.clone();
                #[cfg(target_os = "windows")]
                let keys_sv = etw_keys_handle.clone();
                let on_event = move |ev: SystemBleVoiceEvent| {
                    match &ev {
                        SystemBleVoiceEvent::Pnp { vendor, product } => {
                            let (vendor, product) = (*vendor, *product);
                            #[cfg(target_os = "macos")]
                            update_system_ble_peer(&keys_sv, |p| p.1 = Some((vendor, product)));
                            #[cfg(target_os = "windows")]
                            {
                                SYSTEM_BLE_PEER.lock_ok().1 = Some((vendor, product));
                                keys_sv.set_device(vendor, product);
                            }
                        }
                        SystemBleVoiceEvent::Peripheral(id) => {
                            #[cfg(target_os = "macos")]
                            update_system_ble_peer(&keys_sv, |p| {
                                if id.is_none() {
                                    p.1 = None;
                                }
                                p.0 = id.clone();
                            });
                            #[cfg(target_os = "windows")]
                            if id.is_none() {
                                SYSTEM_BLE_PEER.lock_ok().1 = None;
                            }
                        }
                        _ => {}
                    }
                    on_system_ble_voice_event(&app_sv, ev, sv_cell_cb.get());
                };
                #[cfg(target_os = "macos")]
                let sv = Arc::new(remotehub_hal_macos::MacBleVoice::new(on_event));
                #[cfg(target_os = "windows")]
                let sv = {
                    let keys_target = etw_keys_handle.clone();
                    Arc::new(remotehub_hal_windows::WinBleVoice::new(on_event, move |target| {
                        keys_target.set_target(target)
                    }))
                };
                let _ = sv_cell.set(sv.voice_handle());
                #[cfg(target_os = "windows")]
                let _ = etw_voice_cell.set(sv.voice_handle());
                *rt.system_ble_voice.lock_ok() = Some(sv);
                sync_system_ble_voice(&rt.engine.lock_ok().library, &rt);
            }

            // 2b. Start USB 0416:0602 collector:
            // - macOS uses privileged `remotehub-mac-helper` (Capture.c) for full 5-interface keys + G.722.1 mic
            // - Windows/Linux use direct `nusb` `Usb0416Collector` (WinUSB on Windows / udev on Linux)
            #[cfg(target_os = "macos")]
            let mac_helper_vh: remotehub_hal_macos::MacHelperVoiceHandle = {
                let eng_mh = Arc::clone(&rt.engine);
                let plat_mh = Arc::clone(&rt.platform);
                let app_mh = handle.clone();
                let vgate_mh = Arc::clone(&rt.voice_dispatch_gate);
                let epoch_mh = rt.epoch;
                let mh_cell: Arc<OnceLock<remotehub_hal_macos::MacHelperVoiceHandle>> =
                    Arc::new(OnceLock::new());
                let mh_cell_cb = Arc::clone(&mh_cell);
                let mh_pid = Arc::new(AtomicU16::new(RECEIVER_0416_0602.1));
                let mh = Arc::new(remotehub_hal_macos::MacHelperCollector::spawn(
                    move |ev: SourceEvent| {
                        if let SourceEvent::StatusChanged(ref st) = ev {
                            if st.source_id == "usb:0416:0601" {
                                mh_pid.store(RECEIVER_0416_0601.1, Ordering::Relaxed);
                            } else if st.source_id == "usb:0416:0602" {
                                mh_pid.store(RECEIVER_0416_0602.1, Ordering::Relaxed);
                            }
                        }
                        let src_id = if mh_pid.load(Ordering::Relaxed) == RECEIVER_0416_0601.1 {
                            "usb:0416:0601"
                        } else {
                            "usb:0416:0602"
                        };
                        let now_ms = epoch_mh.elapsed().as_millis() as u64;
                        let (voice_cmd, vgen, target, notes) = {
                            let mut eng = eng_mh.lock_ok();
                            let (vc, ns) = eng.handle_source_event_from(
                                Some(src_id),
                                ev,
                                now_ms,
                                plat_mh.as_ref(),
                            );
                            let force_stop = eng.take_pending_collector_voice_stop();
                            let cmd = if force_stop { Some(false) } else { vc };
                            (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                        };
                        if let Some(active) = voice_cmd {
                            // Strictly route USB 0416 callback commands ONLY to the USB collector
                            // (never cross-command BLE from a USB callback!).
                            if !active || target == VoiceTarget::Usb0416 {
                                if let Some(vh) = mh_cell_cb.get() {
                                    dispatch_voice_command(&vgate_mh, vgen, active, || {
                                        vh.set_voice_active(active);
                                    });
                                }
                            }
                        }
                        emit_notifications(&app_mh, notes);
                    },
                ));
                let vh = mh.voice_handle();
                let _ = mh_cell.set(vh.clone());
                *rt.mac_helper.lock_ok() = Some(mh);
                // Open the receiver only if the remote in use needs it.
                sync_receiver_wanted(&rt.engine.lock_ok().library, &rt);
                vh
            };

            #[cfg(not(target_os = "macos"))]
            let usb_vh: remotehub_runtime::Usb0416VoiceHandle = {
                let eng_usb = Arc::clone(&rt.engine);
                let plat_usb = Arc::clone(&rt.platform);
                let app_usb = handle.clone();
                let vgate_usb = Arc::clone(&rt.voice_dispatch_gate);
                let epoch_usb = rt.epoch;
                let col_cell: Arc<OnceLock<remotehub_runtime::Usb0416VoiceHandle>> =
                    Arc::new(OnceLock::new());
                let col_cell_cb = Arc::clone(&col_cell);
                let usb_pid = Arc::new(AtomicU16::new(RECEIVER_0416_0602.1));
                let collector = Arc::new(Usb0416Collector::spawn_with_log_dir(
                    Some(cfg_dir.join("logs")),
                    move |ev: SourceEvent| {
                    if let SourceEvent::StatusChanged(ref st) = ev {
                        if st.source_id == "usb:0416:0601" {
                            usb_pid.store(RECEIVER_0416_0601.1, Ordering::Relaxed);
                        } else if st.source_id == "usb:0416:0602" {
                            usb_pid.store(RECEIVER_0416_0602.1, Ordering::Relaxed);
                        }
                    }
                    let src_id = if usb_pid.load(Ordering::Relaxed) == RECEIVER_0416_0601.1 {
                        "usb:0416:0601"
                    } else {
                        "usb:0416:0602"
                    };
                    let now_ms = epoch_usb.elapsed().as_millis() as u64;
                    let (voice_cmd, vgen, target, notes) = {
                        let mut eng = eng_usb.lock_ok();
                        let (vc, ns) = eng.handle_source_event_from(
                            Some(src_id),
                            ev,
                            now_ms,
                            plat_usb.as_ref(),
                        );
                        let force_stop = eng.take_pending_collector_voice_stop();
                        let cmd = if force_stop { Some(false) } else { vc };
                        (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                    };
                    if let Some(active) = voice_cmd {
                        // Strictly route USB 0416 callback commands ONLY to the USB collector.
                        if !active || target == VoiceTarget::Usb0416 {
                            if let Some(vh) = col_cell_cb.get() {
                                dispatch_voice_command(&vgate_usb, vgen, active, || {
                                    vh.set_voice_active(active);
                                });
                            }
                        }
                    }
                    emit_notifications(&app_usb, notes);
                }));
                let vh = collector.voice_handle();
                let _ = col_cell.set(vh.clone());
                *rt.usb_collector.lock_ok() = Some(collector);
                vh
            };

            // 3. Start OS shared HID reader (macOS IOHIDManager / Windows Raw Input + WH_KEYBOARD_LL)
            #[cfg(any(target_os = "macos", target_os = "windows"))]
            let initial_connections = active_hid_connections(&rt.engine.lock_ok().library);
            #[cfg(target_os = "macos")]
            {
                let eng_hid = Arc::clone(&rt.engine);
                let plat_hid = Arc::clone(&rt.platform);
                let app_hid = handle.clone();
                let mh_hid = mac_helper_vh.clone();
                let ble_hid = ble_vh.clone();
                let vgate_hid = Arc::clone(&rt.voice_dispatch_gate);
                let epoch_hid = rt.epoch;
                let keys_hid = btle_keys_handle.clone();
                let reader = remotehub_hal_macos::MacHidSharedReader::spawn(
                    initial_connections,
                    move |ev: SourceEvent| {
                        // A key the followed remote delivered through IOHID: the 补键组件 stays
                        // silent for it.
                        if let SourceEvent::Key { down: true, raw_packet: Some(p), .. } = &ev {
                            if SYSTEM_BLE_PEER.lock_ok().1 == Some((p.vendor, p.product)) {
                                keys_hid.on_native_down();
                            }
                        }
                        let now_ms = epoch_hid.elapsed().as_millis() as u64;
                        let (voice_cmd, vgen, target, notes) = {
                            let mut eng = eng_hid.lock_ok();
                            let (vc, ns) = eng.handle_source_event(ev, now_ms, plat_hid.as_ref());
                            let force_stop = eng.take_pending_collector_voice_stop();
                            let cmd = if force_stop { Some(false) } else { vc };
                            (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                        };
                        if let Some(active) = voice_cmd {
                            dispatch_voice_command(&vgate_hid, vgen, active, || {
                                if !active || target == VoiceTarget::Usb0416 {
                                    mh_hid.set_voice_active(active);
                                }
                                if !active || target == VoiceTarget::Ble {
                                    ble_hid.set_voice_active(active);
                                }
                            });
                        }
                        emit_notifications(&app_hid, notes);
                    },
                );
                *rt.mac_hid.lock_ok() = Some(reader);
            }
            #[cfg(target_os = "windows")]
            {
                let eng_hid = Arc::clone(&rt.engine);
                let plat_hid = Arc::clone(&rt.platform);
                let app_hid = handle.clone();
                let col_hid = usb_vh.clone();
                let ble_hid = ble_vh.clone();
                let vgate_hid = Arc::clone(&rt.voice_dispatch_gate);
                let epoch_hid = rt.epoch;
                let keys_hid = etw_keys_handle.clone();
                let reader = Arc::new(remotehub_hal_windows::WinRawInputReader::spawn(
                    initial_connections,
                    move |ev| {
                        // A key the followed remote delivered through Raw Input: the 补键组件
                        // stays silent for it.
                        if let SourceEvent::Key { down: true, raw_packet: Some(p), .. } = &ev {
                            if SYSTEM_BLE_PEER.lock_ok().1 == Some((p.vendor, p.product)) {
                                keys_hid.on_native_down();
                            }
                        }
                        let now_ms = epoch_hid.elapsed().as_millis() as u64;
                        let (voice_cmd, vgen, target, notes) = {
                            let mut eng = eng_hid.lock_ok();
                            let (vc, ns) = eng.handle_source_event(ev, now_ms, plat_hid.as_ref());
                            let force_stop = eng.take_pending_collector_voice_stop();
                            let cmd = if force_stop { Some(false) } else { vc };
                            (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                        };
                        if let Some(active) = voice_cmd {
                            dispatch_voice_command(&vgate_hid, vgen, active, || {
                                if !active || target == VoiceTarget::Usb0416 {
                                    col_hid.set_voice_active(active);
                                }
                                if !active || target == VoiceTarget::Ble {
                                    ble_hid.set_voice_active(active);
                                }
                            });
                        }
                        emit_notifications(&app_hid, notes);
                    },
                ));
                let reader_for_sup = Arc::clone(&reader);
                win_platform.attach_suppression_sink(move |triggers| {
                    reader_for_sup.set_suppressed_triggers(triggers);
                });
                let app_for_confirm = handle.clone();
                win_platform.attach_takeover_confirm_sink(move |active, seconds| {
                    let _ = app_for_confirm.emit(
                        "remotehub://takeover-confirm",
                        json!({ "active": active, "seconds": seconds }),
                    );
                });
                *rt.win_hid.lock_ok() = Some(reader);
            }
            #[cfg(target_os = "linux")]
            {
                let eng_hid = Arc::clone(&rt.engine);
                let plat_hid = Arc::clone(&rt.platform);
                let app_hid = handle.clone();
                let col_hid = usb_vh.clone();
                let ble_hid = ble_vh.clone();
                let vgate_hid = Arc::clone(&rt.voice_dispatch_gate);
                let epoch_hid = rt.epoch;
                let init_targets: Vec<remotehub_hal_linux::EvdevTarget> = initial_connections
                    .into_iter()
                    .filter(|c| !is_usb_0416_receiver(c.vendor, c.product))
                    .map(|c| remotehub_hal_linux::EvdevTarget {
                        vendor: c.vendor,
                        product: c.product,
                        grab_exclusive: true,
                    })
                    .collect();
                let reader = Arc::new(remotehub_hal_linux::LinuxEvdevReader::spawn(
                    init_targets,
                    move |ev| {
                        let now_ms = epoch_hid.elapsed().as_millis() as u64;
                        let (voice_cmd, vgen, target, notes) = {
                            let mut eng = eng_hid.lock_ok();
                            let (vc, ns) = eng.handle_source_event(ev, now_ms, plat_hid.as_ref());
                            let force_stop = eng.take_pending_collector_voice_stop();
                            let cmd = if force_stop { Some(false) } else { vc };
                            (cmd, eng.voice_generation(), active_voice_target(&eng), ns)
                        };
                        if let Some(active) = voice_cmd {
                            dispatch_voice_command(&vgate_hid, vgen, active, || {
                                if !active || target == VoiceTarget::Usb0416 {
                                    col_hid.set_voice_active(active);
                                }
                                if !active || target == VoiceTarget::Ble {
                                    ble_hid.set_voice_active(active);
                                }
                            });
                        }
                        emit_notifications(&app_hid, notes);
                    },
                ));
                *rt.linux_hid.lock_ok() = Some(reader);
            }

            // 4. Apply initial key suppression AFTER Windows suppression sink is attached
            rt.engine.lock_ok().sync_suppression(rt.platform.as_ref());

            // 5. Start 40ms runtime tick + 400ms foreground app layer & chat-input auto-focus watcher
            let eng_tick = Arc::clone(&rt.engine);
            let plat_tick = Arc::clone(&rt.platform);
            let stop_tick = Arc::clone(&rt.stop_flag);
            #[cfg(target_os = "macos")]
            let mh_tick = mac_helper_vh;
            #[cfg(not(target_os = "macos"))]
            let col_tick = usb_vh;
            let ble_tick = ble_vh;
            let vgate_tick = Arc::clone(&rt.voice_dispatch_gate);
            let app_tick = handle.clone();
            let epoch_tick = rt.epoch;
            let _ = thread::Builder::new()
                .name("remotehub-tick".to_string())
                .spawn(move || {
                    let mut last_fg_poll_ms = 0u64;
                    while !stop_tick.load(Ordering::Relaxed) {
                        let now_ms = epoch_tick.elapsed().as_millis() as u64;
                        if last_fg_poll_ms == 0 || now_ms.saturating_sub(last_fg_poll_ms) >= 400 {
                            last_fg_poll_ms = now_ms;
                            let fg = plat_tick.foreground_app_id();
                            eng_tick
                                .lock()
                                .unwrap()
                                .update_foreground_app_with_platform(fg, plat_tick.as_ref());
                        }
                        let (voice_cmd, vgen, target, notes, busy, last_session, fast_tick, started_at_ms) = {
                            let mut eng = eng_tick.lock_ok();
                            let (vc, ns) = eng.tick(now_ms, plat_tick.as_ref());
                            let force_stop = eng.take_pending_collector_voice_stop();
                            let cmd = if force_stop { Some(false) } else { vc };
                            let pcm_stats = eng.last_voice_take_stats().map(|s| {
                                format!(
                                    " raw_rms={} raw_dc={} out_rms={} out_peak={} clipped={}",
                                    s.raw_rms, s.raw_dc, s.out_rms, s.out_peak, s.clipped
                                )
                            }).unwrap_or_default();
                            let last_session = eng.diagnostics.snapshot().into_iter().rev().find_map(|d| match d {
                                DiagnosticEvent::VoiceSession { frames, gaps, decode_drops, output_drops, .. } => {
                                    Some(format!(
                                        "frames={frames} gaps={gaps} decode_drops={decode_drops} output_drops={output_drops}{pcm_stats}"
                                    ))
                                }
                                _ => None,
                            });
                            let fast = eng.needs_fast_tick();
                            (cmd, eng.voice_generation(), active_voice_target(&eng), ns, eng.voice_busy(), last_session, fast, eng.voice_started_at_ms())
                        };
                        #[cfg(any(target_os = "macos", target_os = "windows"))]
                        {
                            let stopped = notes
                                .iter()
                                .any(|n| matches!(n, UiNotification::VoiceActive { active: false }));
                            if stopped {
                                let dur_ms = if started_at_ms > 0 { now_ms.saturating_sub(started_at_ms) } else { 0 };
                                trace_system_ble_voice(now_ms, VoiceTraceKind::Other, busy, voice_cmd, last_session, dur_ms);
                            }
                        }
                        if let Some(active) = voice_cmd {
                            dispatch_voice_command(&vgate_tick, vgen, active, || {
                                if !active || target == VoiceTarget::Usb0416 {
                                    #[cfg(target_os = "macos")]
                                    mh_tick.set_voice_active(active);
                                    #[cfg(not(target_os = "macos"))]
                                    col_tick.set_voice_active(active);
                                }
                                if !active || target == VoiceTarget::Ble {
                                    ble_tick.set_voice_active(active);
                                }
                            });
                        }
                        emit_notifications(&app_tick, notes);
                        thread::sleep(Duration::from_millis(if fast_tick { 16 } else { 40 }));
                    }
                });

            start_cli_ipc(&handle, cfg_dir, ipc_server);

            Ok(())
        })
        .invoke_handler(tauri::generate_handler![
            get_source_status,
            retry_connection,
            hud_report_size,
            start_wav_test,
            stop_wav_test,
            check_virtual_mic,
            export_logs,
            start_signal_recording,
            signal_recording_progress,
            finish_signal_recording,
            open_logs_dir,
            set_voice_take_recording,
            voice_take_recording,
            remote_batteries,
            open_voice_takes_dir,
            load_library,
            load_library_snapshot,
            get_library_revision,
            recover_corrupt_config,
            save_library,
            get_diagnostics_bundle,
            list_detected_devices,
            list_unlisted_devices,
            list_bt_dongles,
            usb_receiver_state,
            scan_ble_remotes,
            connect_ble_remote,
            disconnect_ble_remote,
            pick_ui_element,
            probe_ui_element,
            list_running_apps,
            list_launchable_apps,
            list_app_menus,
            pick_path_dialog,
            get_chat_focus_config,
            get_chat_focus_snapshot,
            reload_chat_focus_config,
            reload_chat_focus_snapshot,
            save_chat_focus_config,
            get_chat_focus_status,
            list_audio_output_devices,
            check_audio_device_ready,
            get_permissions_status,
            open_permission_settings,
            key_topup_status,
            install_key_topup,
            uninstall_key_topup,
            virtual_keyboard_status,
            install_virtual_keyboard,
            uninstall_virtual_keyboard,
            open_profiles_settings,
            install_virtual_mic,
            get_autostart,
            set_autostart,
            trigger_exclusive_takeover,
            confirm_exclusive_takeover,
            list_mac_shortcuts,
            list_common_actions,
            set_learn_mode,
            get_foreground_app,
            get_hud_snapshot,
            hud_click_grid_cell,
            emergency_stop_voice,
            test_action,
            export_remote_backup_json,
            export_profile_json,
            import_backup_json,
            import_profile_json,
            rectify_remote_photo,
            get_update_settings,
            set_update_settings,
            check_for_update,
            download_update,
            cancel_update_download,
            install_downloaded_update,
            open_external_url,
            open_backups_folder,
            set_voice_hud_enabled,
            set_release_webview_on_close,
            release_webview_memory,
            take_pending_navigate,
            set_onboarding_completed,
            set_ui_locale,
            phone_remote_cmds::phone_remote_status,
            phone_remote_cmds::phone_remote_set_enabled,
            phone_remote_cmds::phone_remote_update_settings,
            phone_remote_cmds::phone_remote_regenerate_token,
            phone_remote_cmds::phone_remote_restart,
            phone_remote_cmds::phone_remote_disconnect_all,
            phone_remote_cmds::phone_remote_add_app,
            phone_remote_cmds::phone_remote_remove_app,
            phone_remote_cmds::phone_remote_export_modes_json,
            phone_remote_cmds::phone_remote_import_modes_json,
            phone_remote_cmds::phone_remote_clear_modes
        ])
        .build(context)
        .expect("error building 10RemoteHub");

    app.run(|app_handle, event| {
        if let RunEvent::ExitRequested { code, api, .. } = &event {
            let rt = app_handle.state::<LiveRuntime>();
            // Keep the resident tray/menu-bar process alive when the last WebView window is
            // closed or released in low-memory mode. Explicit Quit (`code.is_some()` or
            // `quitting == true`) and macOS Cmd+Q while a window is open still exit normally.
            if code.is_none()
                && !rt.quitting.load(Ordering::Relaxed)
                && app_handle.webview_windows().is_empty()
            {
                api.prevent_exit();
            }
        }
        #[cfg(target_os = "macos")]
        if let RunEvent::Reopen { .. } = event {
            show_main_window(app_handle);
        }
        if let RunEvent::Exit = event {
            let rt = app_handle.state::<LiveRuntime>();
            rt.stop_flag.store(true, Ordering::SeqCst);
            rt.phone_remote.stop();
            let _ = rt.engine.lock_ok().shutdown(rt.platform.as_ref());
            *rt.usb_collector.lock_ok() = None;
            #[cfg(target_os = "macos")]
            {
                *rt.mac_helper.lock_ok() = None;
            }
            *rt.ble_collector.lock_ok() = None;
            // Join their workers, which may wait on these slots: drop them outside the locks.
            #[cfg(any(target_os = "macos", target_os = "windows"))]
            {
                let ble_voice = rt.system_ble_voice.lock_ok().take();
                drop(ble_voice);
            }
            #[cfg(target_os = "windows")]
            {
                let etw_keys = rt.win_etw_keys.lock_ok().take();
                drop(etw_keys);
            }
            #[cfg(target_os = "macos")]
            {
                // Joins its worker, which may wait on this slot: drop it outside the lock.
                                let btle_keys = rt.mac_btle_keys.lock_ok().take();
                drop(btle_keys);
                *rt.mac_hid.lock_ok() = None;
            }
            #[cfg(target_os = "windows")]
            {
                *rt.win_hid.lock_ok() = None;
            }
            #[cfg(target_os = "linux")]
            {
                *rt.linux_hid.lock_ok() = None;
            }
        }
    });
}

#[cfg(test)]
mod round6_desktop_tests {
    use super::*;

    #[test]
    fn voice_dispatch_gate_serializes_and_rejects_stale_start_and_stale_stop() {
        let gate = Mutex::new(0u64);
        let mut emitted = Vec::new();
        // New stop at gen=2 arrives before delayed start at gen=1
        assert!(dispatch_voice_command(&gate, 2, false, || emitted.push("stop:2")));
        assert!(!dispatch_voice_command(&gate, 1, true, || emitted.push("start:1")));
        // New start at gen=3 arrives, then stale stop from gen=2 arrives late
        assert!(dispatch_voice_command(&gate, 3, true, || emitted.push("start:3")));
        assert!(!dispatch_voice_command(&gate, 2, false, || emitted.push("stop:2-late")));
        // Matching-generation stop (gen=3) is still permitted
        assert!(dispatch_voice_command(&gate, 3, false, || emitted.push("stop:3")));
        assert_eq!(emitted, vec!["stop:2", "start:3", "stop:3"]);
    }
}

#[cfg(test)]
mod keytap_status_tests {
    use super::keytap_restart_needed;

    #[test]
    fn evidence_beats_the_boot_time_guess() {
        // Nothing seen yet: settings written after this boot means a restart is due.
        assert!(keytap_restart_needed(true, true, None));
        assert!(!keytap_restart_needed(true, false, None));
        // Removed and re-added without a restart: full reports prove it already works.
        assert!(!keytap_restart_needed(true, true, Some(true)));
        // Reports came cut off: a restart is due whatever the clock says.
        assert!(keytap_restart_needed(true, false, Some(false)));
        assert!(!keytap_restart_needed(false, true, Some(false)));
    }
}

#[cfg(test)]
mod dongle_instance_tests {
    use super::{dongle_mode, usb_vid_pid_from_instance};

    #[test]
    fn dongle_mode_follows_driver_and_problem() {
        assert_eq!(dongle_mode("WINUSB", 0), "direct");
        assert_eq!(dongle_mode("BTHUSB", 0), "system");
        // The `0A12:0001` dongle under the Windows driver: problem 31.
        assert_eq!(dongle_mode("BTHUSB", 31), "failed");
        assert_eq!(dongle_mode("WinUSB", 10), "failed");
    }

    #[test]
    fn parses_vid_pid_from_usb_instance_ids() {
        assert_eq!(
            usb_vid_pid_from_instance(r"USB\VID_0BDA&PID_8771\00E04C239987"),
            Some((0x0BDA, 0x8771))
        );
        assert_eq!(
            usb_vid_pid_from_instance(r"usb\vid_0416&pid_0602&mi_03\7&25f93f51&2&0003"),
            Some((0x0416, 0x0602))
        );
        assert_eq!(usb_vid_pid_from_instance(r"ROOT\SYSTEM\0000"), None);
    }
}

#[cfg(test)]
mod low_memory_mode_tests {
    use super::{
        RELEASE_WEBVIEW_SETTING_KEY, release_webview_on_close_from_settings,
        window_theme_from_settings,
    };

    #[test]
    fn release_webview_on_close_defaults_true_and_respects_override() {
        let mut settings = serde_json::Map::new();
        assert!(release_webview_on_close_from_settings(&settings));

        settings.insert(
            RELEASE_WEBVIEW_SETTING_KEY.to_string(),
            serde_json::Value::Bool(false),
        );
        assert!(!release_webview_on_close_from_settings(&settings));

        settings.insert(
            RELEASE_WEBVIEW_SETTING_KEY.to_string(),
            serde_json::Value::Bool(true),
        );
        assert!(release_webview_on_close_from_settings(&settings));
    }

    #[test]
    fn window_theme_parses_explicit_light_dark_and_auto() {
        let mut settings = serde_json::Map::new();
        assert_eq!(window_theme_from_settings(&settings), None);

        settings.insert("theme".to_string(), serde_json::json!("dark"));
        assert_eq!(window_theme_from_settings(&settings), Some(tauri::Theme::Dark));

        settings.insert("theme".to_string(), serde_json::json!("light"));
        assert_eq!(window_theme_from_settings(&settings), Some(tauri::Theme::Light));

        settings.insert("theme".to_string(), serde_json::json!("auto"));
        assert_eq!(window_theme_from_settings(&settings), None);
    }
}
