//! Hardware wire protocols for USB receivers and BLE remotes.
//!
//! Pure, deterministic state machines with zero OS threading or I/O dependencies,
//! shared identically across desktop HALs, Android OTG/BLE, and iOS CoreBluetooth.

use crate::hid_reports::{HidError, HidReports};
use remotehub_codec_adpcm::{ImaAdpcmState, decode_frame as decode_ima_adpcm_frame, upsample_8k_to_16k};
use remotehub_codec_g7221::Decoder as G7221Decoder;
use remotehub_codec_msbc::{Decoder as MsbcDecoder, MSBC_FRAME_LEN};
use remotehub_codec_sbc::SbcDecoder;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use thiserror::Error;

pub const RECEIVER_0416_0601: (u16, u16) = (0x0416, 0x0601);
pub const RECEIVER_0416_0602: (u16, u16) = (0x0416, 0x0602);

/// True for any supported 0416-series 2.4G vendor-voice USB receiver (`0416:0601` XFRB303 or `0416:0602`).
pub fn is_usb_0416_receiver(vendor: u16, product: u16) -> bool {
    matches!((vendor, product), RECEIVER_0416_0601 | RECEIVER_0416_0602)
}
pub const FIBER0D_PAIR: (u16, u16) = (0x0416, 0x0300);
pub const FIBER0D_VERIFIED_FIRMWARE: &str = "FIBER0D_U_R01_592_34516";
pub const FIBER0D_REPORT_MAP_SHA256: &str =
    "733334cbea2e5bd20b281552735c580b8e3aae1987001eb08c7be841581000a3";
/// Issue #20 (`CMZDB30_B304_1601_R01_11588`): 224-byte Report Map whose `0xF8`/`0xF9`/`0xFB`/
/// `0xFC` vendor reports are declared at 255 bytes (`95 FF 75 08`) while every over-the-air
/// notification stays 20 bytes, with an independent frame counter in `third[14..16]`, zeros in
/// `third[16..20]`, and `hid:7:62` (`0x3E`) reported for the voice key on the keyboard report.
/// The hash is over these 224 bytes as they come off GATT `0x2A4B` — not over their hex text,
/// which hashes to `034a5f90…` and never matches.
pub const FIBER0D_WIDE_REPORT_MAP_SHA256: &str =
    "11ca1f4c183a4fad56405e8226511b271027c9e8ec161bba2f3d1caf8e0fc797";
pub const FIBER0D_KNOWN_REPORT_MAP_SHA256S: [&str; 3] = [
    FIBER0D_REPORT_MAP_SHA256,
    // Issue #18 (`XFRSD806_B304_1301_R01_11477`): identical to the verified map except
    // Consumer Control Report ID 3 Usage/Logical Maximum is 0x029C instead of 0x03FF.
    "e368292bcebb0f13ee1bbc39087aac3654658e7829390a7fc535d455cdb2acff",
    FIBER0D_WIDE_REPORT_MAP_SHA256,
];
pub const FIBER0D_VOICE_COMMAND_REPORT: u8 = 0xFB;
pub const FIBER0D_VOICE_KEY_REPORT: u8 = 0xF8;
pub const FIBER0D_VOICE_STATUS_REPORT: u8 = 0xF9;
pub const FIBER0D_VOICE_FRAME_REPORT: u8 = 0xFC;
pub const FIBER0D_VOICE_KEY_USAGE: &str = "hid:7:234";
pub const FIBER0D_ALT_VOICE_KEY_USAGE: &str = "hid:7:62";
pub const FIBER0D_VOICE_TAIL_MS: u64 = 80;
pub const BLE_FALLBACK_VENDOR: u16 = 0xF1BE;

pub const ATV_VOICE_SERVICE: &str = "ab5e0001-5a21-4f05-bc7d-af01f617b664";
pub const ATV_VOICE_TX: &str = "ab5e0002-5a21-4f05-bc7d-af01f617b664";
pub const ATV_VOICE_RX: &str = "ab5e0003-5a21-4f05-bc7d-af01f617b664";
pub const ATV_VOICE_CTL: &str = "ab5e0004-5a21-4f05-bc7d-af01f617b664";

const CTL_AUDIO_STOP: u8 = 0x00;
const CTL_AUDIO_START: u8 = 0x04;
const CTL_START_SEARCH: u8 = 0x08;
const CTL_AUDIO_SYNC: u8 = 0x0A;
const CTL_CAPS_RESP: u8 = 0x0B;
const CTL_MIC_OPEN_REQ: u8 = 0x0C;

const TX_GET_CAPS: u8 = 0x0A;
const TX_MIC_OPEN: u8 = 0x0C;
const TX_MIC_CLOSE: u8 = 0x0D;
const TX_MIC_EXTEND: u8 = 0x0E;
/// v1.0 remotes stop the stream after ~60 s unless the host sends MIC_EXTEND; Google's own batch
/// (`0x0110` / FW 26.2) keeps streaming with one every 10 s (remote-buddy hardware notes).
pub const ATV_MIC_EXTEND_INTERVAL_MS: u64 = 10_000;

const CODEC_ADPCM_8K: u16 = 0x0001;
const CODEC_ADPCM_16K: u16 = 0x0002;

pub const USB_0416_VOICE_INTERFACE: u8 = 3;
pub const USB_0416_KEY_INTERFACES: [u8; 2] = [1, 4];
pub const USB_0416_MOUSE_INTERFACE: u8 = 2;
pub const USB_0416_READ_ENDPOINT: u8 = 0x84;
pub const USB_0416_WRITE_ENDPOINT: u8 = 0x05;

/// Transfer type of a USB endpoint, as far as the `0416:0602` voice interface cares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UsbPipeKind {
    Bulk,
    Interrupt,
    Other,
}

/// Endpoints of the `0416:0602` voice interface (`MI_03`): audio comes in on `in_ep`,
/// commands go out on `out_ep`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Usb0416VoicePipes {
    pub in_ep: u8,
    pub in_bulk: bool,
    pub out_ep: u8,
    pub out_bulk: bool,
}

/// Pick the voice interface's pipes from its endpoints `(address, kind)`. Receiver batches
/// differ: serial prefix `XFDAG01_B` has `0x84` interrupt IN + `0x05` bulk OUT, `XFDA400_B`
/// has `0x82` interrupt IN + `0x03` interrupt OUT. Falls back to the first layout for any
/// direction the descriptor does not offer.
pub fn usb_0416_voice_pipes(endpoints: &[(u8, UsbPipeKind)]) -> Usb0416VoicePipes {
    let usable = |k: UsbPipeKind| matches!(k, UsbPipeKind::Bulk | UsbPipeKind::Interrupt);
    let input = endpoints.iter().find(|(a, k)| a & 0x80 != 0 && usable(*k));
    let output = endpoints.iter().find(|(a, k)| a & 0x80 == 0 && usable(*k));
    Usb0416VoicePipes {
        in_ep: input.map_or(USB_0416_READ_ENDPOINT, |(a, _)| *a),
        in_bulk: input.is_some_and(|(_, k)| *k == UsbPipeKind::Bulk),
        out_ep: output.map_or(USB_0416_WRITE_ENDPOINT, |(a, _)| *a),
        out_bulk: output.is_none_or(|(_, k)| *k == UsbPipeKind::Bulk),
    }
}
pub const USB_0416_RELEASE_GAP_MS: u64 = 450;
pub const USB_0416_0601_RELEASE_GAP_MS: u64 = 3_000;
pub const USB_0416_MAX_SESSION_MS: u64 = 60_000;
pub const USB_0416_HANDSHAKE_TIMEOUT_MS: u64 = 8_000;
pub const USB_0416_NO_AUDIO_TIMEOUT_MS: u64 = 2_000;
pub const USB_0416_KEEPALIVE_INTERVAL_MS: u64 = 1_000;
pub const USB_0416_IDLE_SYNC_INTERVAL_MS: u64 = 10_000;
pub const USB_0416_0601_HEARTBEAT_INTERVAL_MS: u64 = 5_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VoiceProtocolId {
    #[serde(rename = "usb-0416-0602")]
    Usb04160602,
    #[serde(rename = "fiber0d")]
    Fiber0d,
    #[serde(rename = "atv_voice")]
    AtvVoice,
    /// mSBC over HID: control report 5, audio frames rotating over reports 6/7/8 (`2717:32B8`).
    #[serde(rename = "hid_msbc")]
    HidMsbc,
    /// 3ModeRemote (`C753:527D`) BLE vendor voice: START / 144-byte SBC packs / AUDIOEND.
    #[serde(rename = "three_mode_sbc")]
    ThreeModeSbc,
    /// Standard USB Audio Class (UAC) microphone exposed natively by a 2.4G receiver (e.g.
    /// `1915:1025`). Needs no private codec or virtual microphone: switches default input to the
    /// remote's own USB mic while speaking and restores the user's original microphone afterwards.
    #[serde(rename = "usb_audio_mic")]
    UsbAudioMic,
}

impl VoiceProtocolId {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Usb04160602 => "usb-0416-0602",
            Self::Fiber0d => "fiber0d",
            Self::AtvVoice => "atv_voice",
            Self::HidMsbc => "hid_msbc",
            Self::ThreeModeSbc => "three_mode_sbc",
            Self::UsbAudioMic => "usb_audio_mic",
        }
    }

    pub fn parse(value: &str) -> Option<Self> {
        match value.trim() {
            "usb-0416-0602" | "usb-0416-0601" => Some(Self::Usb04160602),
            "fiber0d" => Some(Self::Fiber0d),
            "atv_voice" => Some(Self::AtvVoice),
            "hid_msbc" => Some(Self::HidMsbc),
            "three_mode_sbc" => Some(Self::ThreeModeSbc),
            "usb_audio_mic" => Some(Self::UsbAudioMic),
            _ => None,
        }
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ProtocolError {
    #[error("unverified FIBER0D firmware or report layout")]
    UnverifiedFiber0d,
    #[error("HID report map contains no keyboard or consumer key inputs")]
    EmptyKeyMap,
    #[error("HID descriptor error: {0}")]
    Hid(#[from] HidError),
}

/// Unified output produced by feeding one wire packet or timer tick into a protocol session.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ReportEvents {
    pub keys: Vec<(String, bool)>,
    pub voice: Option<bool>,
    /// True when a rapid Hold re-press finalized a prior ending utterance before starting a new one,
    /// requiring callers to emit `VoiceEnd` immediately before `VoiceStart` to preserve utterance boundaries.
    pub voice_restarted: bool,
    /// The receiver's own report of the voice key (`01 82 03`, byte 6: `1` press / `0` release),
    /// `0416:0602` only. Some batches (`XFDA400_B`) send nothing else for the voice key; batches
    /// that also send `hid:7:62` are merged into one press by the engine.
    pub receiver_voice_key: Option<bool>,
    pub commands: Vec<Vec<u8>>,
    pub pcm_16k: Vec<u8>,
    pub dropped_frames: u32,
    pub warnings: Vec<String>,
}

impl ReportEvents {
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
            && self.voice.is_none()
            && !self.voice_restarted
            && self.receiver_voice_key.is_none()
            && self.commands.is_empty()
            && self.pcm_16k.is_empty()
            && self.dropped_frames == 0
            && self.warnings.is_empty()
    }

    /// Ordered voice state transitions produced by this packet (`[false, true]` on rapid Hold restart).
    pub fn voice_edges(&self) -> Vec<bool> {
        let mut edges = Vec::new();
        if self.voice_restarted {
            edges.push(false);
        }
        if let Some(v) = self.voice {
            edges.push(v);
        }
        edges
    }
}

/// Decode standard GATT Device Information PnP ID (`0x2A50`, 7 bytes `<BHHH`).
pub fn parse_pnp_id(raw: &[u8]) -> (Option<u8>, u16, u16, Option<u16>) {
    if raw.len() < 7 {
        return (None, 0, 0, None);
    }
    let source = raw[0];
    let vendor = u16::from_le_bytes([raw[1], raw[2]]);
    let product = u16::from_le_bytes([raw[3], raw[4]]);
    let revision = u16::from_le_bytes([raw[5], raw[6]]);
    let vendor_source = matches!(source, 1 | 2).then_some(source);
    (vendor_source, vendor, product, Some(revision))
}

/// Deterministic non-zero `(vendor, product)` pair when a BLE peer lacks PnP ID.
/// Matches Python `zlib.crc32(clean) & 0xFFFF or 1`.
pub fn fallback_ble_pair(address: &str) -> (u16, u16) {
    let clean: Vec<u8> = address
        .trim()
        .to_ascii_uppercase()
        .bytes()
        .filter(|b| b.is_ascii())
        .collect();
    let crc = crc32_ieee(&clean);
    let low = (crc & 0xFFFF) as u16;
    let product = if low == 0 { 1 } else { low };
    (BLE_FALLBACK_VENDOR, product)
}

fn crc32_ieee(bytes: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

pub fn sha256_hex(data: &[u8]) -> String {
    let digest = Sha256::digest(data);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Structural signature of the `0416:0300` FIBER0D BLE HID Report Map:
/// Keyboard (1, 6) and Consumer Control (12, 1) collections alongside the dedicated
/// 20-byte voice-key (`0xF8`), 20-byte G.722.1 audio-frame (`0xFC`), and 1-byte
/// status (`0xF9`) vendor input reports.
pub fn has_fiber0d_report_structure(report_map: &[u8]) -> bool {
    let Ok(hid) = HidReports::parse(report_map) else {
        return false;
    };
    hid.has_ids
        && hid.collections.contains(&(1, 6))
        && hid.collections.contains(&(12, 1))
        && hid.input_report_bits(FIBER0D_VOICE_KEY_REPORT) == Some(20 * 8)
        && hid.input_report_bits(FIBER0D_VOICE_FRAME_REPORT) == Some(20 * 8)
        && hid.input_report_bits(FIBER0D_VOICE_STATUS_REPORT) == Some(8)
}

fn is_fiber0d_software_revision(firmware: &str) -> bool {
    let fw = firmware.trim();
    // Firmware Revision String (0x2A26) only reports "BLE5.0", whereas Software Revision
    // String (0x2A28) carries the real build identifier (e.g. `FIBER0D_U_R01_592_34516`,
    // `XFRSD806_B304_1301_R01_11477`).
    fw.len() >= 8 && !fw.eq_ignore_ascii_case("BLE5.0") && fw.contains('_')
}

/// The Issue #20 batch declares its four vendor reports at 255 bytes while every notification on
/// the air is 20 bytes, so `has_fiber0d_report_structure` (which insists on a 20-byte `0xF8` and
/// `0xFC`) rejects every map of this family. Accept them on the layout they do share: report ids,
/// a Consumer Control collection, and all four vendor reports wider than one 20-byte packet.
/// Preferring structure over a hash keeps sibling firmware variants working without a new constant.
pub fn has_fiber0d_wide_report_structure(report_map: &[u8]) -> bool {
    let Ok(hid) = HidReports::parse(report_map) else {
        return false;
    };
    const WIDE_REPORTS: [u8; 4] = [
        FIBER0D_VOICE_KEY_REPORT,
        FIBER0D_VOICE_STATUS_REPORT,
        FIBER0D_VOICE_COMMAND_REPORT,
        FIBER0D_VOICE_FRAME_REPORT,
    ];
    hid.has_ids
        && hid.collections.contains(&(12, 1))
        && WIDE_REPORTS
            .iter()
            .all(|id| hid.input_report_bits(*id).is_some_and(|bits| bits > 20 * 8))
}

/// Match verified and structurally compatible `0416:0300` FIBER0D firmware variants:
/// requires a real Software Revision String (0x2A28, not generic `"BLE5.0"`) plus either
/// a known verified Report Map hash or the exact FIBER0D vendor voice report layout
/// (`0xF8` 20B + `0xFC` 20B + `0xF9` 1B alongside Keyboard/Consumer collections).
pub fn is_verified_fiber0d(firmware: &str, report_map: &[u8]) -> bool {
    if !is_fiber0d_software_revision(firmware) {
        return false;
    }
    let hash = sha256_hex(report_map);
    FIBER0D_KNOWN_REPORT_MAP_SHA256S.contains(&hash.as_str())
        || has_fiber0d_report_structure(report_map)
        || has_fiber0d_wide_report_structure(report_map)
}

/// Pad a USB `0416:0602` vendor command prefix to a 64-byte interrupt OUT frame.
pub fn pad_usb_0416_frame(prefix: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; 64];
    let n = prefix.len().min(64);
    out[..n].copy_from_slice(&prefix[..n]);
    out
}

// ---------------------------------------------------------------------------
// USB 0416:0602 Vendor Voice Protocol
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Usb0416Phase {
    Idle,
    HandshakeStep1,
    HandshakeStep2,
    Streaming,
    Stopping,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Usb0416Variant {
    /// `0416:0602` (`XFDAG01_B` / `XFDA400_B`): 2-step handshake (`01 08` -> `01 01`),
    /// 10 s idle sync (`01 08 01 00`), 1 s keepalive (`01 0A 54 45`), `data[46..50]` sequence counter.
    #[default]
    Pid0602,
    /// `0416:0601` (`XFRB303` / `XFDA200_A`): direct 1-step start (`01 82 01` + `01 01 01`),
    /// 5 s heartbeat (`01 07 05 00`), `01 82 03 [6]=0` release -> `01 82 01` + `01 01 00`,
    /// explicit `01 81 00 FF` voice end marker, no `data[46..50]` sequence-gap abort.
    Pid0601,
}

impl Usb0416Variant {
    pub fn from_product(product: u16) -> Self {
        if product == RECEIVER_0416_0601.1 {
            Self::Pid0601
        } else {
            Self::Pid0602
        }
    }
}

/// Deterministic state machine for USB `0416:0601` / `0416:0602` vendor voice interface (MI_03).
pub struct Usb0416VoiceSession {
    variant: Usb0416Variant,
    phase: Usb0416Phase,
    decoder: G7221Decoder,
    deadline_ms: u64,
    keepalive_ms: u64,
    session_start_ms: u64,
    last_audio_ms: Option<u64>,
    stop_sent_ms: u64,
    stop_deadline_ms: u64,
    alternate_stop_sent: bool,
    implicit_stream: bool,
    last_seq: Option<u32>,
    pub gaps: u32,
    pub audio_frames: u32,
    next_idle_sync_ms: u64,
}

impl Default for Usb0416VoiceSession {
    fn default() -> Self {
        Self::new()
    }
}

impl Usb0416VoiceSession {
    pub fn new() -> Self {
        Self::new_with_variant(Usb0416Variant::Pid0602)
    }

    pub fn new_for_product(product: u16) -> Self {
        Self::new_with_variant(Usb0416Variant::from_product(product))
    }

    pub fn new_with_variant(variant: Usb0416Variant) -> Self {
        Self {
            variant,
            phase: Usb0416Phase::Idle,
            decoder: G7221Decoder::new(),
            deadline_ms: 0,
            keepalive_ms: 0,
            session_start_ms: 0,
            last_audio_ms: None,
            stop_sent_ms: 0,
            stop_deadline_ms: 0,
            alternate_stop_sent: false,
            implicit_stream: false,
            last_seq: None,
            gaps: 0,
            audio_frames: 0,
            next_idle_sync_ms: 0,
        }
    }

    pub fn variant(&self) -> Usb0416Variant {
        self.variant
    }

    pub fn phase(&self) -> Usb0416Phase {
        self.phase
    }

    pub fn is_streaming(&self) -> bool {
        self.phase == Usb0416Phase::Streaming
    }

    /// True when the active stream opened implicitly on incoming audio without `01 08`/`01 01`
    /// handshake ACKs (receiver batch `XFDA400_B`).
    pub fn is_implicit_stream(&self) -> bool {
        self.implicit_stream
    }

    /// Stop sending keepalives for the remainder of an implicit-stream take (`XFDA400_B`)
    /// after an OUT keepalive times out, matching macOS `Capture.c`.
    pub fn note_keepalive_failed(&mut self) {
        if self.implicit_stream && self.phase == Usb0416Phase::Streaming {
            self.keepalive_ms = self.deadline_ms.saturating_add(1);
        }
    }

    /// Schedule the next periodic idle sync after `interval_ms` (exponential backoff on failure).
    pub fn note_idle_sync_backoff(&mut self, now_ms: u64, interval_ms: u64) {
        self.next_idle_sync_ms = now_ms.saturating_add(interval_ms);
    }

    /// Initial handshake frame sent immediately after claiming interface 3 (`0416:0602` default).
    pub fn ready_handshake_frame() -> Vec<u8> {
        pad_usb_0416_frame(&[0x01, 0x08, 0x01, 0x00])
    }

    /// Periodic 5 s heartbeat frame for `0416:0601` (`XFRB303` / `XFDA200_A`).
    pub fn heartbeat_0601_frame() -> Vec<u8> {
        pad_usb_0416_frame(&[0x01, 0x07, 0x05, 0x00])
    }

    /// Variant-aware initial frame sent immediately after claiming interface 3.
    pub fn ready_handshake_frame_for(variant: Usb0416Variant) -> Vec<u8> {
        match variant {
            Usb0416Variant::Pid0601 => Self::heartbeat_0601_frame(),
            Usb0416Variant::Pid0602 => Self::ready_handshake_frame(),
        }
    }

    pub fn idle_sync_interval_ms(&self) -> u64 {
        match self.variant {
            Usb0416Variant::Pid0601 => USB_0416_0601_HEARTBEAT_INTERVAL_MS,
            Usb0416Variant::Pid0602 => USB_0416_IDLE_SYNC_INTERVAL_MS,
        }
    }

    /// Host confirmation of a remote announcing itself (`01 86 01 …`); report id 5.
    pub fn announce_ack_frame() -> Vec<u8> {
        pad_usb_0416_frame(&[0x05, 0x00, 0x01, 0x01])
    }

    /// Graceful stop frame sent on shutdown if the session was active.
    pub fn stop_frame() -> Vec<u8> {
        pad_usb_0416_frame(&[0x01, 0x01, 0x00, 0x00])
    }

    fn is_audio_filler(data: &[u8]) -> bool {
        data.len() >= 50 && data[46..50] == [0xFF, 0xFF, 0xFF, 0xFF]
    }

    /// Explicit `0416:0601` voice-end marker: `01 81 <flag with low nibble 0> FF ...`.
    fn is_0601_audio_end(data: &[u8]) -> bool {
        data.len() >= 4 && data[0] == 0x01 && data[1] == 0x81 && (data[2] & 0x0F) == 0 && data[3] == 0xFF
    }

    fn open_stream(&mut self, now_ms: u64, implicit: bool) {
        self.phase = Usb0416Phase::Streaming;
        self.session_start_ms = now_ms;
        self.last_audio_ms = None;
        self.keepalive_ms = match self.variant {
            Usb0416Variant::Pid0601 => now_ms.saturating_add(USB_0416_0601_HEARTBEAT_INTERVAL_MS),
            Usb0416Variant::Pid0602 => now_ms,
        };
        self.deadline_ms = now_ms.saturating_add(USB_0416_MAX_SESSION_MS);
        self.implicit_stream = implicit;
        self.last_seq = None;
        self.gaps = 0;
        self.audio_frames = 0;
        self.decoder.reset();
    }

    /// Host-initiated start (e.g. voice key pressed on another interface).
    pub fn request_start(&mut self, now_ms: u64) -> ReportEvents {
        let mut ev = ReportEvents::default();
        if self.phase == Usb0416Phase::Idle {
            match self.variant {
                Usb0416Variant::Pid0601 => {
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]));
                    self.phase = Usb0416Phase::HandshakeStep2;
                }
                Usb0416Variant::Pid0602 => {
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x08, 0x01, 0x00]));
                    self.phase = Usb0416Phase::HandshakeStep1;
                }
            }
            self.implicit_stream = false;
            self.deadline_ms = now_ms.saturating_add(USB_0416_HANDSHAKE_TIMEOUT_MS);
        }
        ev
    }

    /// Host-initiated stop (e.g. voice key released).
    pub fn request_stop(&mut self, now_ms: u64) -> ReportEvents {
        let mut ev = ReportEvents::default();
        if self.phase != Usb0416Phase::Idle {
            ev.commands.push(Self::stop_frame());
            let was_streaming = self.phase == Usb0416Phase::Streaming;
            self.phase = Usb0416Phase::Stopping;
            self.implicit_stream = false;
            self.alternate_stop_sent = false;
            self.stop_sent_ms = now_ms;
            self.stop_deadline_ms = now_ms.saturating_add(400);
            if was_streaming {
                ev.voice = Some(false);
            }
        }
        ev
    }

    /// Process one 64-byte report from the voice interface's IN pipe.
    pub fn feed_report(&mut self, data: &[u8], now_ms: u64) -> ReportEvents {
        let mut ev = ReportEvents::default();
        if data.len() < 2 {
            return ev;
        }

        // Audio frame (`01 81 ...`, 64 bytes)
        if data[0] == 0x01 && data[1] == 0x81 {
            // `0416:0601` (XFRB303) explicit voice-end frame: `01 81 00 FF ...`
            if self.variant == Usb0416Variant::Pid0601 && Self::is_0601_audio_end(data) {
                let was_streaming = self.phase == Usb0416Phase::Streaming;
                self.phase = Usb0416Phase::Idle;
                self.implicit_stream = false;
                self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
                if was_streaming {
                    ev.voice = Some(false);
                }
                return ev;
            }
            let filler = self.variant == Usb0416Variant::Pid0602 && Self::is_audio_filler(data);
            // Receiver batch XFDA400_B never acknowledges the handshake (`01 08 01 00`,
            // `01 01 01 00`): it starts sending audio ~40 ms after the host's request, so audio
            // arriving mid-handshake opens the stream.
            let min_audio_len = if self.variant == Usb0416Variant::Pid0601 { 46 } else { 64 };
            if data.len() >= min_audio_len
                && matches!(self.phase, Usb0416Phase::HandshakeStep1 | Usb0416Phase::HandshakeStep2)
            {
                if self.phase == Usb0416Phase::HandshakeStep1 {
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]));
                }
                self.open_stream(now_ms, self.variant == Usb0416Variant::Pid0602);
                ev.voice = Some(true);
            }
            // Filler frames (0xFFFFFFFF) must not arm the 450 ms release-gap timer before real
            // audio arrives (matches macOS `Capture.c`, which waits `NO_AUDIO_TIMEOUT` = 2 s).
            if !filler {
                self.last_audio_ms = Some(now_ms);
            }
            if self.phase == Usb0416Phase::Stopping
                && !self.alternate_stop_sent
                && now_ms.saturating_sub(self.stop_sent_ms) > 200
            {
                self.alternate_stop_sent = true;
                ev.commands.push(pad_usb_0416_frame(&[0x01, 0x01, 0x00, 0x00]));
            }
            if self.phase == Usb0416Phase::Streaming {
                if data.len() < min_audio_len {
                    ev.warnings.push("audio_packet_truncated".to_string());
                    ev.commands.push(Self::stop_frame());
                    self.phase = Usb0416Phase::Idle;
                    self.implicit_stream = false;
                    self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
                    ev.voice = Some(false);
                    return ev;
                }
                if filler {
                    return ev;
                }
                if self.variant == Usb0416Variant::Pid0602 {
                    // Only the counter at byte 46 is checked: the second one sits at byte 50 on
                    // XFDAG01_B but at byte 51 on XFDA400_B. XFDA400_B also opens every press with a
                    // filler frame (counter 0xFFFFFFFF, payload all 0xFF) and then counts from 0,
                    // giving 0 twice in a row; a restart at 0 is not a gap.
                    let seq = u32::from_le_bytes([data[46], data[47], data[48], data[49]]);
                    let wrapped_u8 = seq == 0 && self.last_seq == Some(255);
                    let restarted = seq == 0 && self.last_seq.is_some() && !wrapped_u8;
                    if restarted && self.last_seq != Some(0) {
                        self.decoder.reset();
                    }
                    if let Some(prev) = self.last_seq.filter(|_| !restarted && !wrapped_u8) {
                        if seq != prev.wrapping_add(1) {
                            self.gaps += 1;
                            if self.gaps > 5 {
                                ev.warnings.push("audio_seq_gap_burst".to_string());
                                ev.commands.push(Self::stop_frame());
                                self.phase = Usb0416Phase::Idle;
                                self.implicit_stream = false;
                                self.next_idle_sync_ms =
                                    now_ms.saturating_add(self.idle_sync_interval_ms());
                                ev.voice = Some(false);
                                return ev;
                            }
                        }
                    }
                    self.last_seq = Some(seq);
                }
                if let Ok(pcm) = self.decoder.decode(&data[6..46]) {
                    self.audio_frames += 1;
                    ev.pcm_16k.extend_from_slice(&pcm);
                }
            }
            return ev;
        }

        // A remote (re)linking to the receiver announces itself (`01 86 01 0c` + its id) and
        // stays unconfirmed, sending no keys or voice, until the host answers `05 00 01 01`
        // (set-top box capture; macOS 2026-11-27). It is not the voice key.
        if data.len() >= 3 && data[0] == 0x01 && data[1] == 0x86 && data[2] != 0x00 {
            if self.variant == Usb0416Variant::Pid0602 {
                ev.commands.push(Self::announce_ack_frame());
            }
            return ev;
        }

        // Receiver-announced voice key event (`01 82 03 ...`, byte 6 == 1 on press, 0 on release)
        let is_voice_key_pkt =
            data.len() >= 3 && data[0] == 0x01 && data[1] == 0x82 && (data[2] & 0x0F) == 0x03;
        if is_voice_key_pkt {
            let is_release = data.len() >= 7 && data[6] == 0;
            if self.variant == Usb0416Variant::Pid0602 {
                ev.receiver_voice_key = Some(!is_release);
            }
            if is_release {
                if self.variant == Usb0416Variant::Pid0601 {
                    // Always acknowledge `01 82 03` so `0416:0601` stops retransmitting.
                    ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
                    if !matches!(self.phase, Usb0416Phase::Idle | Usb0416Phase::Stopping) {
                        ev.commands.push(Self::stop_frame());
                        self.implicit_stream = false;
                        if self.phase == Usb0416Phase::Streaming {
                            self.phase = Usb0416Phase::Stopping;
                            self.alternate_stop_sent = false;
                            self.stop_sent_ms = now_ms;
                            self.stop_deadline_ms = now_ms.saturating_add(150);
                            ev.voice = Some(false);
                        } else {
                            self.phase = Usb0416Phase::Idle;
                            self.next_idle_sync_ms =
                                now_ms.saturating_add(self.idle_sync_interval_ms());
                        }
                    }
                }
                return ev;
            }
            if self.phase == Usb0416Phase::Idle {
                match self.variant {
                    Usb0416Variant::Pid0601 => {
                        ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
                        ev.commands.push(pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]));
                        self.phase = Usb0416Phase::HandshakeStep2;
                    }
                    Usb0416Variant::Pid0602 => {
                        ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
                        ev.commands.push(pad_usb_0416_frame(&[0x01, 0x08, 0x01, 0x00]));
                        self.phase = Usb0416Phase::HandshakeStep1;
                    }
                }
                self.implicit_stream = false;
                self.deadline_ms = now_ms.saturating_add(USB_0416_HANDSHAKE_TIMEOUT_MS);
                return ev;
            }
            if self.variant == Usb0416Variant::Pid0602 {
                // XFDA400_B firmware re-enumerates (USB hard reset) ~0.87s after an unacknowledged
                // `01 82 03 ... 01 00 78` packet (e.g. button bounce or rapid re-press while busy).
                // ACK it immediately without disturbing the active voice session state.
                ev.commands.push(pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]));
            }
            return ev;
        }

        // Receiver-announced voice key up (`01 86 00`)
        if data.len() >= 3
            && data[0] == 0x01
            && data[1] == 0x86
            && data[2] == 0x00
            && !matches!(self.phase, Usb0416Phase::Idle | Usb0416Phase::Stopping)
        {
            ev.commands.push(Self::stop_frame());
            self.implicit_stream = false;
            if self.phase == Usb0416Phase::Streaming {
                self.phase = Usb0416Phase::Stopping;
                self.alternate_stop_sent = false;
                self.stop_sent_ms = now_ms;
                self.stop_deadline_ms = now_ms.saturating_add(100);
                ev.voice = Some(false);
            } else {
                self.phase = Usb0416Phase::Idle;
                self.next_idle_sync_ms = now_ms.saturating_add(USB_0416_IDLE_SYNC_INTERVAL_MS);
            }
            return ev;
        }

        // Handshake step 1 ACK (`01 08 01 00`)
        if data.len() >= 4
            && data[..4] == [0x01, 0x08, 0x01, 0x00]
            && self.phase == Usb0416Phase::HandshakeStep1
        {
            ev.commands.push(pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]));
            self.phase = Usb0416Phase::HandshakeStep2;
            return ev;
        }

        // Handshake step 2 ACK (`01 01 01 00`) -> stream open
        if data.len() >= 4
            && data[..4] == [0x01, 0x01, 0x01, 0x00]
            && self.phase == Usb0416Phase::HandshakeStep2
        {
            self.open_stream(now_ms, false);
            ev.voice = Some(true);
            return ev;
        }

        ev
    }

    /// Periodic timer tick (call roughly every 50ms).
    pub fn tick(&mut self, now_ms: u64) -> ReportEvents {
        let mut ev = ReportEvents::default();

        if self.phase == Usb0416Phase::Idle {
            let interval = self.idle_sync_interval_ms();
            if self.next_idle_sync_ms == 0 {
                self.next_idle_sync_ms = now_ms.saturating_add(interval);
            } else if now_ms >= self.next_idle_sync_ms {
                self.next_idle_sync_ms = now_ms.saturating_add(interval);
                ev.commands.push(Self::ready_handshake_frame_for(self.variant));
            }
            return ev;
        }

        if self.phase == Usb0416Phase::Stopping {
            if now_ms >= self.stop_deadline_ms {
                self.phase = Usb0416Phase::Idle;
                self.implicit_stream = false;
                self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
            }
            return ev;
        }

        if self.phase == Usb0416Phase::Streaming {
            let release_gap_ms = match self.variant {
                Usb0416Variant::Pid0601 => USB_0416_0601_RELEASE_GAP_MS,
                Usb0416Variant::Pid0602 => USB_0416_RELEASE_GAP_MS,
            };
            match self.last_audio_ms {
                None if now_ms.saturating_sub(self.session_start_ms) > USB_0416_NO_AUDIO_TIMEOUT_MS => {
                    ev.warnings.push("voice_no_audio_timeout".to_string());
                    ev.commands.push(Self::stop_frame());
                    self.phase = Usb0416Phase::Idle;
                    self.implicit_stream = false;
                    self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
                    ev.voice = Some(false);
                    return ev;
                }
                Some(last) if now_ms.saturating_sub(last) > release_gap_ms => {
                    ev.warnings.push("voice_release_gap".to_string());
                    ev.commands.push(Self::stop_frame());
                    self.phase = Usb0416Phase::Idle;
                    self.implicit_stream = false;
                    self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
                    ev.voice = Some(false);
                    return ev;
                }
                _ => {}
            }

            if now_ms >= self.keepalive_ms {
                match self.variant {
                    Usb0416Variant::Pid0601 => {
                        ev.commands.push(Self::heartbeat_0601_frame());
                        self.keepalive_ms =
                            now_ms.saturating_add(USB_0416_0601_HEARTBEAT_INTERVAL_MS);
                    }
                    Usb0416Variant::Pid0602 => {
                        ev.commands.push(pad_usb_0416_frame(&[0x01, 0x0A, 0x54, 0x45]));
                        self.keepalive_ms = now_ms.saturating_add(USB_0416_KEEPALIVE_INTERVAL_MS);
                    }
                }
            }
        }

        if now_ms >= self.deadline_ms {
            let handshake = matches!(
                self.phase,
                Usb0416Phase::HandshakeStep1 | Usb0416Phase::HandshakeStep2
            );
            let was_streaming = self.phase == Usb0416Phase::Streaming;
            ev.commands.push(Self::stop_frame());
            self.phase = Usb0416Phase::Idle;
            self.implicit_stream = false;
            self.next_idle_sync_ms = now_ms.saturating_add(self.idle_sync_interval_ms());
            if handshake {
                ev.warnings.push("voice_handshake_timeout".to_string());
            } else if was_streaming {
                ev.warnings.push("voice_session_timeout".to_string());
            }
            if was_streaming || handshake {
                ev.voice = Some(false);
            }
        }

        ev
    }
}

// ---------------------------------------------------------------------------
// BLE FIBER0D Voice + HID Session (G.722.1)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Fiber0dFragments {
    parts: Vec<[u8; 20]>,
    sequence: Option<u16>,
    previous: Option<u16>,
    errors: u32,
    lenient_tail: bool,
}

impl Fiber0dFragments {
    fn new(lenient_tail: bool) -> Self {
        Self {
            lenient_tail,
            ..Self::default()
        }
    }

    fn feed(&mut self, packet: &[u8]) -> Option<[u8; 40]> {
        if packet.len() != 20 {
            self.parts.clear();
            self.errors += 1;
            return None;
        }
        let mut arr = [0u8; 20];
        arr.copy_from_slice(packet);
        let sequence = u16::from_le_bytes([arr[0], arr[1]]);
        let index = u16::from_le_bytes([arr[2], arr[3]]);

        if index == 0 {
            if !self.parts.is_empty() {
                self.errors += 1;
            }
            self.parts.clear();
            if let Some(prev) = self.previous {
                let delta = sequence.wrapping_sub(prev);
                if delta == 0 || delta >= 0x8000 {
                    self.errors += 1;
                    return None;
                }
                if delta != 1 {
                    self.errors += 1;
                }
            }
            self.sequence = Some(sequence);
            self.parts.push(arr);
            return None;
        }

        if self.parts.is_empty()
            || self.sequence != Some(sequence)
            || usize::from(index) != self.parts.len()
        {
            self.parts.clear();
            self.errors += 1;
            return None;
        }

        self.parts.push(arr);
        if index != 2 {
            return None;
        }

        let first = self.parts[0];
        let second = self.parts[1];
        let third = self.parts[2];
        self.parts.clear();

        if !self.lenient_tail && (third[14..16] != first[0..2] || third[16..20] != second[16..20]) {
            self.errors += 1;
            return None;
        }

        self.previous = Some(sequence);
        let mut frame = [0u8; 40];
        frame[0..16].copy_from_slice(&first[4..20]);
        frame[16..32].copy_from_slice(&second[4..20]);
        frame[32..40].copy_from_slice(&third[4..12]);
        Some(frame)
    }

    fn finish(&mut self) {
        if !self.parts.is_empty() {
            self.parts.clear();
            self.errors += 1;
        }
    }
}

/// Verified BLE `FIBER0D` report translator (keys + G.722.1 voice).
pub struct Fiber0dSession {
    hid: HidReports,
    use_remote_mic: bool,
    decoder: Option<G7221Decoder>,
    fragments: Fiber0dFragments,
    /// Preserved across per-take `fragments` resets: true for the Issue #20 wide-map batch
    /// (`CMZDB30_B304_1601_R01_11588`) whose 3rd fragment tail carries an independent counter and
    /// whose keyboard report sends `hid:7:62` for the voice key.
    lenient_tail: bool,
    pub active: bool,
    pub ending: bool,
    pub toggle_mode: bool,
    /// The voice key (`0xEA`, or `0x3E` on the Issue #20 batch) is down in the remote's keyboard
    /// report. The firmware caps one stream at ~20.8 s: it reports the key released on its voice
    /// channel (`82 03 00`) and stops sending audio ~0.7 s later while the key is still down here.
    /// A held take then reopens the microphone and ends only when the key really comes up.
    voice_key_held: bool,
}

impl Fiber0dSession {
    pub fn new(
        firmware: &str,
        report_map: &[u8],
        use_remote_mic: bool,
    ) -> Result<Self, ProtocolError> {
        if !is_verified_fiber0d(firmware, report_map) {
            return Err(ProtocolError::UnverifiedFiber0d);
        }
        let hid = HidReports::parse(report_map)?;
        let lenient_tail = sha256_hex(report_map) == FIBER0D_WIDE_REPORT_MAP_SHA256
            || has_fiber0d_wide_report_structure(report_map);
        Ok(Self {
            hid,
            use_remote_mic,
            decoder: use_remote_mic.then(G7221Decoder::new),
            fragments: Fiber0dFragments::new(lenient_tail),
            lenient_tail,
            active: false,
            ending: false,
            toggle_mode: false,
            voice_key_held: false,
        })
    }

    fn is_voice_key_usage(&self, code: &str) -> bool {
        code == FIBER0D_VOICE_KEY_USAGE
            || (self.lenient_tail && code == FIBER0D_ALT_VOICE_KEY_USAGE)
    }

    pub fn set_toggle_mode(&mut self, toggle: bool) {
        self.toggle_mode = toggle;
    }

    pub fn key_report_ids(&self) -> BTreeSet<u8> {
        self.hid.key_report_ids()
    }

    pub fn has_report_ids(&self) -> bool {
        self.hid.has_ids
    }

    pub fn fragment_errors(&self) -> u32 {
        self.fragments.errors
    }

    pub fn set_use_remote_mic(&mut self, enabled: bool) -> ReportEvents {
        if enabled == self.use_remote_mic {
            return ReportEvents::default();
        }
        self.use_remote_mic = enabled;
        if enabled {
            if self.decoder.is_none() {
                self.decoder = Some(G7221Decoder::new());
            }
            ReportEvents::default()
        } else {
            let was_streaming = self.active || self.ending;
            let mut ev = self.finish_voice();
            if was_streaming {
                // Explicitly send remote mic-off command (0x00) just like normal voice stop
                // so the remote firmware stops transmitting audio frames when switched to PC mic.
                ev.commands.push(vec![0x00]);
            }
            self.decoder = None;
            ev
        }
    }

    pub fn voice_key(report: u8, data: &[u8]) -> Option<bool> {
        if report == FIBER0D_VOICE_KEY_REPORT
            && data.len() == 20
            && data[0] == 0x82
            && data[1] == 0x03
            && (data[2] == 0 || data[2] == 1)
        {
            Some(data[2] == 1)
        } else {
            None
        }
    }

    pub fn feed(&mut self, report: u8, data: &[u8]) -> ReportEvents {
        if report == FIBER0D_VOICE_KEY_REPORT {
            if self.decoder.is_none() {
                return ReportEvents::default();
            }
            let Some(down) = Self::voice_key(report, data) else {
                return ReportEvents::default();
            };
            let mut restarted = false;
            if self.toggle_mode {
                if !down {
                    // Toggle mode: releasing the voice key keeps the stream active so PCM continues flowing!
                    return ReportEvents::default();
                }
                if self.active {
                    // Second press in Toggle mode: send stop command AND finish cleanly so HUD clears
                    // and the next press can start round 2 without reconnecting.
                    self.fragments.finish();
                    self.active = false;
                    self.ending = false;
                    return ReportEvents {
                        voice: Some(false),
                        commands: vec![vec![0x00]],
                        ..Default::default()
                    };
                }
            } else {
                if !down {
                    if self.voice_key_held && self.active && !self.ending {
                        // The firmware's stream cap, not a release: keep the take and ask for a
                        // new stream (off, then on); it ends when the keyboard report lets go of
                        // the voice key. The new stream starts its own fragment sequence.
                        self.fragments = Fiber0dFragments::new(self.lenient_tail);
                        if let Some(decoder) = self.decoder.as_mut() {
                            decoder.reset();
                        }
                        return ReportEvents {
                            commands: vec![vec![0x00], vec![0x01]],
                            ..Default::default()
                        };
                    }
                    return self.stop_voice();
                }
                if self.ending {
                    // Previous Hold tail hadn't finalized before a rapid re-press: finish it first
                    // and emit an ordered [End, Start] boundary (matching V0.3.2 `ble_dongle_reader.py:1752`)!
                    restarted = self.finish_voice().voice == Some(false);
                } else if self.active {
                    return ReportEvents::default();
                }
            }
            self.active = true;
            self.ending = false;
            self.fragments = Fiber0dFragments::new(self.lenient_tail);
            if let Some(decoder) = self.decoder.as_mut() {
                decoder.reset();
            }
            return ReportEvents {
                voice: Some(true),
                voice_restarted: restarted,
                commands: vec![vec![0x01]],
                ..Default::default()
            };
        }

        if report == FIBER0D_VOICE_FRAME_REPORT {
            let Some(decoder) = self.decoder.as_mut() else {
                return ReportEvents::default();
            };
            if !self.active {
                return ReportEvents::default();
            }
            let prev_errors = self.fragments.errors;
            let frame_opt = self.fragments.feed(data);
            let mut dropped = self.fragments.errors.saturating_sub(prev_errors);
            if let Some(frame) = frame_opt {
                match decoder.decode(&frame) {
                    Ok(pcm) => {
                        return ReportEvents {
                            pcm_16k: pcm.to_vec(),
                            dropped_frames: dropped,
                            ..Default::default()
                        };
                    }
                    Err(_) => {
                        dropped = dropped.saturating_add(1);
                    }
                }
            }
            return ReportEvents {
                dropped_frames: dropped,
                ..Default::default()
            };
        }

        let mut payload = Vec::with_capacity(1 + data.len());
        payload.push(report);
        payload.extend_from_slice(data);
        let Ok(decoded) = self.hid.decode(&payload) else {
            return ReportEvents::default();
        };
        let mut voice_key_up = false;
        for (code, down) in &decoded {
            if self.is_voice_key_usage(code) {
                voice_key_up |= self.voice_key_held && !*down;
                self.voice_key_held = *down;
            }
        }
        let keys = decoded
            .into_iter()
            .filter(|(code, _)| {
                (code.starts_with("hid:7:") || code.starts_with("hid:12:"))
                    && (!self.use_remote_mic || !self.is_voice_key_usage(code))
            })
            .collect();
        // A held take kept past the firmware timeout ends when the key really comes up.
        let mut ev = if voice_key_up && !self.toggle_mode {
            self.stop_voice()
        } else {
            ReportEvents::default()
        };
        ev.keys = keys;
        ev
    }

    pub fn stop_voice(&mut self) -> ReportEvents {
        if !self.active || self.ending {
            return ReportEvents::default();
        }
        self.ending = true;
        ReportEvents {
            commands: vec![vec![0x00]],
            ..Default::default()
        }
    }

    pub fn finish_voice(&mut self) -> ReportEvents {
        self.fragments.finish();
        let was_active = self.active;
        self.active = false;
        self.ending = false;
        ReportEvents {
            voice: was_active.then_some(false),
            ..Default::default()
        }
    }

    pub fn disconnect(&mut self) -> ReportEvents {
        self.hid.clear_state();
        self.voice_key_held = false;
        self.finish_voice()
    }
}

// ---------------------------------------------------------------------------
// BLE Android TV Voice (AB5E0001 / IMA-ADPCM)
// ---------------------------------------------------------------------------

/// After a release ends the stream in toggle mode, the host waits this long before it asks for
/// the latched stream: asking in the same instant races the remote's own stream teardown.
pub const ATV_LATCH_OPEN_DELAY_MS: u64 = 250;
/// A latched MIC_OPEN the remote has not answered within this long is sent again ...
pub const ATV_LATCH_RETRY_MS: u64 = 400;
/// ... up to this many times; after that the take ends instead of waiting on a silent remote.
pub const ATV_LATCH_ATTEMPTS: u8 = 3;
/// START_SEARCH this soon after the remote's own AUDIO_START belongs to the same press.
pub const ATV_SEARCH_FOLLOW_MS: u64 = 1_000;
/// A stream the remote grants this soon after the host gave up on a latch is closed, not used.
pub const ATV_CANCELLED_OPEN_MS: u64 = 1_500;
/// Every latched MIC_OPEN may still be answered this long after it went out. A remote that
/// answers slower than [`ATV_LATCH_RETRY_MS`] answers each retry: the extra AUDIO_STARTs are
/// the same open, not presses (2026-11-30: the `0x011B` batch answered after ~1.1 s and the
/// extra answers ended and restarted the take every 1.3 s).
pub const ATV_LATE_OPEN_ANSWER_MS: u64 = 2_000;

/// Toggle mode between the first release and the stream the host asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AtvLatch {
    /// When to send the next MIC_OPEN (the first one waits [`ATV_LATCH_OPEN_DELAY_MS`]).
    due_ms: u64,
    attempts: u8,
}

/// MIC_OPEN mode byte of latch attempt `n` (1-based): `00` first (what the compatible batch and
/// START_SEARCH remotes answer), then `01` (capture; what Google's own batch answers once the
/// press's stream is closed), alternating.
fn latch_mode(attempt: u8) -> u8 {
    if attempt % 2 == 1 { 0x00 } else { 0x01 }
}

/// Protocol state machine for Android TV Voice (`AB5E0001`) over BLE GATT.
///
/// Stream ids matter: Google's remote (`18D1:9450`) ends a stream only on a MIC_CLOSE naming its
/// exact id (`0x00`/`0xFF` are ignored), ignores every MIC_OPEN while a stream it started is not
/// closed that way, and keeps a stream nobody closed running even across app restarts. So every
/// stream the session used is closed by id when it ends.
pub struct AtvVoiceSession {
    pub use_remote_mic: bool,
    pub version: (u8, u8),
    pub codecs_supported: u16,
    pub frame_size: usize,
    pub sample_rate: u32,
    pub active: bool,
    pub ending: bool,
    pub toggle_mode: bool,
    /// ADPCM nibble order: `ARN9` firmware packs the low nibble first (read from its Device
    /// Information model number); Google's remote packs the high nibble first.
    pub low_nibble_first: bool,
    awaiting_audio_start: bool,
    buf: Vec<u8>,
    pred: i16,
    step_index: usize,
    last_8k_sample: Option<i16>,
    /// Last v1.0 stream id an AUDIO_START (`04 <reason> <codec> <id>`) named.
    stream_id: u8,
    /// Stream feeding the current take, closed by id when the take ends.
    current: Option<u8>,
    /// The current stream is the one a latched MIC_OPEN got (toggle mode, after the release).
    host_granted: bool,
    latch: Option<AtvLatch>,
    /// The press that ended a toggle take opened its own stream: close it when it stops.
    close_on_stop: Option<u8>,
    /// Google's remote follows its own `04 03 02 <id>` with `08`, which belongs to the same press
    /// and must neither re-open nor toggle the stream.
    search_follows_at: Option<u64>,
    cancelled_open_at: Option<u64>,
    /// Latched MIC_OPENs sent but not answered yet, and until when an answer may still come.
    unanswered_opens: u8,
    unanswered_until: u64,
    last_extend_ms: Option<u64>,
    /// Time of the last [`Self::tick`]; drivers that never tick get the old immediate behaviour.
    now_ms: u64,
    ticking: bool,
}

impl AtvVoiceSession {
    pub fn new(use_remote_mic: bool) -> Self {
        Self {
            use_remote_mic,
            version: (1, 0),
            codecs_supported: CODEC_ADPCM_8K | CODEC_ADPCM_16K,
            frame_size: 134,
            sample_rate: 16_000,
            active: false,
            ending: false,
            toggle_mode: false,
            low_nibble_first: false,
            awaiting_audio_start: false,
            buf: Vec::new(),
            pred: 0,
            step_index: 0,
            last_8k_sample: None,
            stream_id: 0,
            current: None,
            host_granted: false,
            latch: None,
            close_on_stop: None,
            search_follows_at: None,
            cancelled_open_at: None,
            unanswered_opens: 0,
            unanswered_until: 0,
            last_extend_ms: None,
            now_ms: 0,
            ticking: false,
        }
    }

    fn is_v1(&self) -> bool {
        self.version.0 >= 1
    }

    pub fn set_toggle_mode(&mut self, toggle: bool) {
        self.toggle_mode = toggle;
    }

    /// Stream id of the take in progress (v1.0), if the remote named one.
    pub fn current_stream(&self) -> Option<u8> {
        self.current
    }

    /// v1.0 GET_CAPS: version 1.0, codecs `00 03` (8 and 16 kHz ADPCM), interaction models `03`
    /// (press-to-talk and hold-to-talk), as Google's remote expects.
    pub fn caps_command() -> Vec<u8> {
        vec![
            TX_GET_CAPS,
            0x01,
            0x00,
            0x00,
            (CODEC_ADPCM_8K | CODEC_ADPCM_16K) as u8,
            0x03,
        ]
    }

    /// v1.0 MIC_CLOSE for one stream id.
    pub fn close_command(id: u8) -> Vec<u8> {
        vec![TX_MIC_CLOSE, id]
    }

    pub fn set_use_remote_mic(&mut self, enabled: bool) -> ReportEvents {
        if enabled == self.use_remote_mic {
            return ReportEvents::default();
        }
        self.use_remote_mic = enabled;
        if !enabled && self.active {
            self.stop_voice()
        } else {
            ReportEvents::default()
        }
    }

    fn open_command(&mut self, mode: u8) -> Vec<u8> {
        if self.is_v1() {
            // v1.0 MIC_OPEN is `0c <mode>`; the codec comes back in AUDIO_START.
            self.sample_rate = if (self.codecs_supported & CODEC_ADPCM_16K) != 0 {
                16_000
            } else {
                8_000
            };
            vec![TX_MIC_OPEN, mode]
        } else {
            self.sample_rate = 8_000;
            vec![TX_MIC_OPEN]
        }
    }

    fn mic_open_command(&mut self) -> Vec<u8> {
        self.open_command(0x00)
    }

    fn close_current(&mut self) -> Option<Vec<u8>> {
        let id = self.current.take()?;
        self.is_v1().then(|| Self::close_command(id))
    }

    pub fn on_ctl(&mut self, data: &[u8]) -> ReportEvents {
        let Some(&opcode) = data.first() else {
            return ReportEvents::default();
        };
        match opcode {
            CTL_CAPS_RESP if data.len() >= 7 => {
                self.version = (data[1], data[2]);
                // v1.0: `0b 01 00 <codecs> <interaction> <frame_size:2> …` (Google FW 26.2 answers
                // `0b 01 00 02 03 00 a0 00 00`); v0.4 carries a 2-byte codec field instead.
                self.codecs_supported = if self.is_v1() {
                    let codecs = u16::from(data[3]);
                    if codecs == 0 && data[4] & 0x03 != 0 { u16::from(data[4] & 0x03) } else { codecs }
                } else if data.len() >= 9 {
                    u16::from_be_bytes([data[3], data[4]])
                } else {
                    self.codecs_supported
                };
                let frame_sz = usize::from(u16::from_be_bytes([data[5], data[6]]));
                if (20..=512).contains(&frame_sz) {
                    self.frame_size = frame_sz;
                }
                ReportEvents::default()
            }
            CTL_START_SEARCH | CTL_MIC_OPEN_REQ => {
                if !self.use_remote_mic {
                    return ReportEvents::default();
                }
                if self
                    .search_follows_at
                    .take()
                    .is_some_and(|at| self.now_ms.saturating_sub(at) <= ATV_SEARCH_FOLLOW_MS)
                {
                    return ReportEvents::default();
                }
                if self.toggle_mode && self.active {
                    return self.stop_voice();
                }
                let cmd = self.mic_open_command();
                if self.active {
                    return ReportEvents {
                        commands: vec![cmd],
                        ..Default::default()
                    };
                }
                self.reset_stream();
                self.active = true;
                self.ending = false;
                self.awaiting_audio_start = true;
                ReportEvents {
                    voice: Some(true),
                    commands: vec![cmd],
                    ..Default::default()
                }
            }
            CTL_AUDIO_START => {
                // v1.0 AUDIO_START is `04 <reason> <codec> <stream id>`.
                let id = (self.is_v1() && data.len() >= 4).then(|| data[3]);
                if let Some(id) = id {
                    self.stream_id = id;
                }
                if !self.use_remote_mic {
                    return ReportEvents::default();
                }
                if self.is_v1() && data.len() >= 4 {
                    if u16::from(data[2]) == CODEC_ADPCM_16K {
                        self.sample_rate = 16_000;
                    } else if u16::from(data[2]) == CODEC_ADPCM_8K {
                        self.sample_rate = 8_000;
                    }
                }
                if self.active {
                    if self.awaiting_audio_start {
                        // The answer to our MIC_OPEN for a START_SEARCH: keep the stream open.
                        self.awaiting_audio_start = false;
                        self.reset_stream();
                        self.current = id.or(self.current);
                        return ReportEvents::default();
                    }
                    if self.latch.is_none() && self.take_late_answer() {
                        // Another answer to a MIC_OPEN we retried: the same open, not a press.
                        return ReportEvents {
                            commands: id
                                .filter(|&i| self.is_v1() && Some(i) != self.current)
                                .map(Self::close_command)
                                .into_iter()
                                .collect(),
                            ..Default::default()
                        };
                    }
                    if let Some(latch) = self.latch {
                        if latch.attempts == 0 {
                            // Before the latched MIC_OPEN went out: the tail of the release (a
                            // ghost start) or a double press; neither ends the take.
                            return ReportEvents::default();
                        }
                        // The stream the latched MIC_OPEN asked for. Google's remote reports it
                        // with the same reason byte as a press, so timing tells them apart.
                        self.latch = None;
                        self.take_late_answer();
                        self.reset_stream();
                        self.current = id;
                        self.host_granted = true;
                        return ReportEvents::default();
                    }
                    if self.toggle_mode {
                        // Second press: end the take; the press's own stream is closed when it
                        // stops.
                        self.close_on_stop = id;
                        let ev = self.stop_voice();
                        self.search_follows_at = Some(self.now_ms);
                        return ev;
                    }
                    self.current = id.or(self.current);
                    return ReportEvents::default();
                }
                if self.take_late_answer() {
                    // An open answered after the take ended: close it, do not start a take.
                    return ReportEvents {
                        commands: id
                            .filter(|_| self.is_v1())
                            .map(Self::close_command)
                            .into_iter()
                            .collect(),
                        ..Default::default()
                    };
                }
                if let (Some(id), Some(at)) = (id, self.cancelled_open_at) {
                    if self.now_ms.saturating_sub(at) <= ATV_CANCELLED_OPEN_MS {
                        // A late answer to a latch the take already gave up on.
                        self.cancelled_open_at = None;
                        return ReportEvents {
                            commands: vec![Self::close_command(id)],
                            ..Default::default()
                        };
                    }
                }
                self.cancelled_open_at = None;
                self.reset_stream();
                self.active = true;
                self.ending = false;
                self.awaiting_audio_start = false;
                self.current = id;
                self.host_granted = false;
                self.close_on_stop = None;
                self.search_follows_at = Some(self.now_ms);
                ReportEvents {
                    voice: Some(true),
                    ..Default::default()
                }
            }
            CTL_AUDIO_SYNC if data.len() >= 7 => {
                self.pred = i16::from_be_bytes([data[4], data[5]]);
                self.step_index = usize::from(data[6]).min(88);
                ReportEvents::default()
            }
            CTL_AUDIO_STOP => {
                self.search_follows_at = None;
                if !self.active {
                    // The press that ended a toggle take released: close its stream by id.
                    return ReportEvents {
                        commands: self
                            .close_on_stop
                            .take()
                            .filter(|_| self.is_v1())
                            .map(Self::close_command)
                            .into_iter()
                            .collect(),
                        ..Default::default()
                    };
                }
                if self.latch.is_some() {
                    // The stream the release ended, already closed; the latch is on its way.
                    return ReportEvents::default();
                }
                if self.toggle_mode && !self.host_granted {
                    // First release in toggle mode: close the stream that ended by its id (or
                    // the remote ignores every MIC_OPEN), then ask for a stream that outlasts it.
                    self.awaiting_audio_start = false;
                    let mut commands: Vec<Vec<u8>> = self.close_current().into_iter().collect();
                    let mut latch = AtvLatch {
                        due_ms: self.now_ms + ATV_LATCH_OPEN_DELAY_MS,
                        attempts: 0,
                    };
                    if !self.ticking {
                        // A driver without a timer: ask right away, once.
                        commands.push(self.open_command(latch_mode(1)));
                        latch.attempts = 1;
                        latch.due_ms = u64::MAX;
                        self.unanswered_opens = 1;
                        self.unanswered_until = self.now_ms + ATV_LATE_OPEN_ANSWER_MS;
                    }
                    self.latch = Some(latch);
                    self.last_extend_ms = None;
                    return ReportEvents {
                        commands,
                        ..Default::default()
                    };
                }
                // Hold mode, or the latched stream ended: the take is over; close its stream.
                let close = self.close_current();
                let mut ev = self.finish_voice();
                ev.commands.extend(close);
                ev
            }
            _ => ReportEvents::default(),
        }
    }

    pub fn on_rx(&mut self, data: &[u8]) -> ReportEvents {
        if !self.use_remote_mic || !self.active || data.is_empty() {
            return ReportEvents::default();
        }
        self.awaiting_audio_start = false;
        let high_nibble_first = !self.low_nibble_first;
        let mut pcm_out = Vec::new();
        if self.is_v1() {
            // v1.0 audio is headerless ADPCM continuing the decoder state (re-seeded by
            // AUDIO_SYNC), so notifications decode as they arrive whatever the frame size
            // (160 bytes on Google FW 26.2, 128 on the `0x011B` compatible batch).
            let (mut samples, next) = decode_ima_adpcm_frame(
                data,
                ImaAdpcmState {
                    predictor: self.pred,
                    step_index: self.step_index as u8,
                },
                high_nibble_first,
            );
            self.pred = next.predictor;
            self.step_index = usize::from(next.step_index);
            if self.sample_rate == 8_000 {
                samples = upsample_8k_to_16k(&samples, self.last_8k_sample);
                if let Some(&last) = samples.last() {
                    self.last_8k_sample = Some(last);
                }
            }
            for s in samples {
                pcm_out.extend_from_slice(&s.to_le_bytes());
            }
            return ReportEvents {
                pcm_16k: pcm_out,
                ..Default::default()
            };
        }
        self.buf.extend_from_slice(data);
        while self.buf.len() >= self.frame_size {
            let frame: Vec<u8> = self.buf.drain(..self.frame_size).collect();
            if frame.len() <= 6 {
                continue;
            }
            let pred = i16::from_be_bytes([frame[3], frame[4]]);
            let step_idx = frame[5];
            let (mut samples, next_state) = decode_ima_adpcm_frame(
                &frame[6..],
                ImaAdpcmState {
                    predictor: pred,
                    step_index: step_idx,
                },
                high_nibble_first,
            );
            self.pred = next_state.predictor;
            self.step_index = usize::from(next_state.step_index);
            if self.sample_rate == 8_000 {
                samples = upsample_8k_to_16k(&samples, self.last_8k_sample);
                if let Some(&last) = samples.last() {
                    self.last_8k_sample = Some(last);
                }
            }
            for s in samples {
                pcm_out.extend_from_slice(&s.to_le_bytes());
            }
        }
        ReportEvents {
            pcm_16k: pcm_out,
            ..Default::default()
        }
    }

    /// The host ends the take (second press, or the runtime): close its stream by id.
    pub fn stop_voice(&mut self) -> ReportEvents {
        let was_active = self.active;
        let latch = self.latch.take();
        if latch.is_some_and(|l| l.attempts > 0) {
            // A latched MIC_OPEN is out: the stream it may still bring is closed on arrival.
            self.cancelled_open_at = Some(self.now_ms);
        }
        self.active = false;
        self.ending = false;
        self.awaiting_audio_start = false;
        self.host_granted = false;
        self.buf.clear();
        self.last_extend_ms = None;
        let close = if !self.is_v1() {
            Some(vec![TX_MIC_CLOSE])
        } else if let Some(id) = self.current.take() {
            Some(Self::close_command(id))
        } else if latch.is_none() {
            Some(Self::close_command(self.stream_id))
        } else {
            None
        };
        ReportEvents {
            voice: was_active.then_some(false),
            commands: close.into_iter().collect(),
            ..Default::default()
        }
    }

    /// Periodic tick (every ~50 ms): sends the latched MIC_OPEN when due (and again while the
    /// remote does not answer), and MIC_EXTEND (`0e <stream id>`) every
    /// [`ATV_MIC_EXTEND_INTERVAL_MS`] so the remote does not end a v1.0 stream at ~60 s. Remotes
    /// that ignore it (the `0x011B` batch) still stop on their own and AUDIO_STOP ends the take.
    pub fn tick(&mut self, now_ms: u64) -> ReportEvents {
        self.now_ms = now_ms;
        self.ticking = true;
        if let Some(mut latch) = self.latch {
            if self.active && now_ms >= latch.due_ms {
                if latch.attempts >= ATV_LATCH_ATTEMPTS {
                    // The remote never answered: end the take rather than leave it silent.
                    self.latch = None;
                    self.cancelled_open_at = Some(now_ms);
                    return self.finish_voice();
                }
                latch.attempts += 1;
                latch.due_ms = now_ms + ATV_LATCH_RETRY_MS;
                self.latch = Some(latch);
                self.unanswered_opens = self.unanswered_opens.saturating_add(1);
                self.unanswered_until = now_ms + ATV_LATE_OPEN_ANSWER_MS;
                let cmd = self.open_command(latch_mode(latch.attempts));
                return ReportEvents {
                    commands: vec![cmd],
                    ..Default::default()
                };
            }
            return ReportEvents::default();
        }
        let Some(id) = self.current.filter(|_| self.active && self.is_v1()) else {
            self.last_extend_ms = None;
            return ReportEvents::default();
        };
        let last = *self.last_extend_ms.get_or_insert(now_ms);
        if now_ms.saturating_sub(last) < ATV_MIC_EXTEND_INTERVAL_MS {
            return ReportEvents::default();
        }
        self.last_extend_ms = Some(now_ms);
        ReportEvents {
            commands: vec![vec![TX_MIC_EXTEND, id]],
            ..Default::default()
        }
    }

    pub fn finish_voice(&mut self) -> ReportEvents {
        let was_active = self.active;
        self.last_extend_ms = None;
        self.active = false;
        self.ending = false;
        self.awaiting_audio_start = false;
        self.host_granted = false;
        self.latch = None;
        self.current = None;
        self.buf.clear();
        ReportEvents {
            voice: was_active.then_some(false),
            ..Default::default()
        }
    }

    pub fn disconnect(&mut self) -> ReportEvents {
        self.close_on_stop = None;
        self.cancelled_open_at = None;
        self.unanswered_opens = 0;
        self.finish_voice()
    }

    /// Count off one answer to a latched MIC_OPEN still in flight; false when none is expected.
    fn take_late_answer(&mut self) -> bool {
        if self.unanswered_opens == 0 || self.now_ms > self.unanswered_until {
            self.unanswered_opens = 0;
            return false;
        }
        self.unanswered_opens -= 1;
        true
    }

    fn reset_stream(&mut self) {
        self.search_follows_at = None;
        self.buf.clear();
        self.pred = 0;
        self.step_index = 0;
        self.last_8k_sample = None;
    }
}

// ---------------------------------------------------------------------------
// Generic BLE 0x1812 HID Session
// ---------------------------------------------------------------------------

/// Decode keyboard (Page 7) and consumer-control (Page 12) reports from any BLE 0x1812 remote.
pub struct GenericBleSession {
    hid: HidReports,
    held: BTreeSet<String>,
}

impl GenericBleSession {
    pub fn new(report_map: &[u8]) -> Result<Self, ProtocolError> {
        if report_map.is_empty() {
            return Err(ProtocolError::EmptyKeyMap);
        }
        let hid = HidReports::parse(report_map)?;
        if !(hid.input_pages.contains(&7) || hid.input_pages.contains(&12)) {
            return Err(ProtocolError::EmptyKeyMap);
        }
        Ok(Self {
            hid,
            held: BTreeSet::new(),
        })
    }

    pub fn key_report_ids(&self) -> BTreeSet<u8> {
        self.hid.key_report_ids()
    }

    pub fn has_report_ids(&self) -> bool {
        self.hid.has_ids
    }

    pub fn feed(&mut self, report: u8, data: &[u8]) -> ReportEvents {
        let payload: Vec<u8> = if self.hid.has_ids {
            let mut v = Vec::with_capacity(1 + data.len());
            v.push(report);
            v.extend_from_slice(data);
            v
        } else {
            data.to_vec()
        };
        let Ok(decoded) = self.hid.decode(&payload) else {
            return ReportEvents::default();
        };
        let mut keys = Vec::new();
        for (code, down) in decoded {
            if code.starts_with("hid:7:") || code.starts_with("hid:12:") {
                if down {
                    self.held.insert(code.clone());
                } else {
                    self.held.remove(&code);
                }
                keys.push((code, down));
            }
        }
        ReportEvents {
            keys,
            ..Default::default()
        }
    }

    pub fn disconnect(&mut self) -> ReportEvents {
        self.hid.clear_state();
        let keys = self
            .held
            .iter()
            .cloned()
            .map(|code| (code, false))
            .collect();
        self.held.clear();
        ReportEvents {
            keys,
            ..Default::default()
        }
    }
}

#[cfg(test)]
mod round1_voice_toggle_tests {
    use super::*;

    #[test]
    fn both_receiver_batches_get_their_own_voice_pipes() {
        use UsbPipeKind::*;
        // XFDAG01_B (the first receiver this project used).
        assert_eq!(
            usb_0416_voice_pipes(&[(0x84, Interrupt), (0x05, Bulk)]),
            Usb0416VoicePipes { in_ep: 0x84, in_bulk: false, out_ep: 0x05, out_bulk: true }
        );
        // XFDA400_B, read from a user's receiver on 2026-11-29: 07 05 82 03 40 00 01 / 07 05 03 03 40 00 10.
        assert_eq!(
            usb_0416_voice_pipes(&[(0x82, Interrupt), (0x03, Interrupt)]),
            Usb0416VoicePipes { in_ep: 0x82, in_bulk: false, out_ep: 0x03, out_bulk: false }
        );
        // No descriptor: the original layout.
        assert_eq!(
            usb_0416_voice_pipes(&[]),
            Usb0416VoicePipes { in_ep: 0x84, in_bulk: false, out_ep: 0x05, out_bulk: true }
        );
        // Control or isochronous endpoints are never picked.
        assert_eq!(usb_0416_voice_pipes(&[(0x81, Other), (0x83, Interrupt)]).in_ep, 0x83);
    }

    /// Keyboard collection of the `0416:0300` (`FIBER0D_U_R01_592_34516`) report map: report 1.
    const FIBER0D_KEYBOARD_MAP: &[u8] = &[
        0x05, 0x01, 0x09, 0x06, 0xA1, 0x01, 0x85, 0x01, 0x05, 0x07, 0x19, 0xE0, 0x29, 0xE7, 0x15,
        0x00, 0x25, 0x01, 0x75, 0x01, 0x95, 0x08, 0x81, 0x02, 0x95, 0x01, 0x75, 0x08, 0x81, 0x01,
        0x95, 0x05, 0x75, 0x01, 0x05, 0x08, 0x19, 0x01, 0x29, 0x05, 0x91, 0x02, 0x95, 0x01, 0x75,
        0x03, 0x91, 0x01, 0x95, 0x06, 0x75, 0x08, 0x15, 0x00, 0x25, 0xFF, 0x05, 0x07, 0x19, 0x00,
        0x29, 0xFF, 0x81, 0x00, 0xC0,
    ];

    /// 2026-11-30, Windows, dongle `0A12:0001`: the remote sent `82 03 00` 20.8 s into a take
    /// while its keyboard report still held `0xEA` and stopped audio 0.7 s later (released 11 s
    /// later, `82 03 00` again then the key up). The take must last until the key comes up.
    #[test]
    fn fiber0d_hold_outlasts_the_firmware_voice_key_timeout() {
        let mut s = Fiber0dSession {
            hid: HidReports::parse(FIBER0D_KEYBOARD_MAP).unwrap(),
            use_remote_mic: true,
            toggle_mode: false,
            decoder: Some(G7221Decoder::new()),
            fragments: Default::default(),
            lenient_tail: false,
            active: false,
            ending: false,
            voice_key_held: false,
        };
        let mut key_pkt = [0u8; 20];
        key_pkt[..3].copy_from_slice(&[0x82, 0x03, 0x01]);
        assert_eq!(s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt).commands, vec![vec![0x01]]);
        // Keyboard report: voice key down (not passed on as a key while the remote mic is used).
        let down = s.feed(1, &[0, 0, 0xEA, 0, 0, 0, 0, 0]);
        assert!(down.keys.is_empty() && down.commands.is_empty());

        // ~20.8 s: the firmware says released and stops streaming, the keyboard report still
        // holds the key: the take stays and the microphone is reopened.
        key_pkt[2] = 0x00;
        let timeout = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(timeout.commands, vec![vec![0x00], vec![0x01]]);
        assert!(timeout.voice.is_none());
        assert!(s.active && !s.ending);

        // Real release: `82 03 00` again (still held, so another reopen), then the key comes up
        // and ends the take.
        assert_eq!(s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt).commands.len(), 2);
        let up = s.feed(1, &[0; 8]);
        assert_eq!(up.commands, vec![vec![0x00]]);
        assert!(s.ending);
        assert_eq!(s.finish_voice().voice, Some(false));

        // Without the keyboard report (key never seen down) `82 03 00` ends the take as before.
        key_pkt[2] = 0x01;
        let _ = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        key_pkt[2] = 0x00;
        assert_eq!(s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt).commands, vec![vec![0x00]]);
    }

    #[test]
    fn fiber0d_toggle_mode_survives_release_and_supports_two_rounds() {
        let mut s = Fiber0dSession {
            hid: HidReports::parse(&[]).unwrap(),
            use_remote_mic: true,
            toggle_mode: true,
            decoder: Some(G7221Decoder::new()),
            fragments: Default::default(),
            lenient_tail: false,
            active: false,
            ending: false,
            voice_key_held: false,
        };
        let mut key_pkt = [0u8; 20];
        key_pkt[..3].copy_from_slice(&[0x82, 0x03, 0x01]);

        // Round 1: press 1 starts voice and sends 0x01
        let r1_down = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(r1_down.voice, Some(true));
        assert_eq!(r1_down.commands, vec![vec![0x01]]);
        assert!(s.active && !s.ending);

        // Release 1 in Toggle mode MUST NOT stop or send 0x00
        key_pkt[2] = 0x00;
        let r1_up = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert!(r1_up.voice.is_none());
        assert!(r1_up.commands.is_empty());
        assert!(s.active && !s.ending);

        // PCM frames keep decoding after release 1!
        let mut f0 = [0u8; 20];
        let mut f1 = [0u8; 20];
        let mut f2 = [0u8; 20];
        f0[0..4].copy_from_slice(&[1, 0, 0, 0]);
        f1[0..4].copy_from_slice(&[1, 0, 1, 0]);
        f2[0..4].copy_from_slice(&[1, 0, 2, 0]);
        f2[14..16].copy_from_slice(&[1, 0]); // matches f0[0..2]
        let mut pcm_bytes = 0usize;
        for frag in [f0, f1, f2] {
            pcm_bytes += s.feed(FIBER0D_VOICE_FRAME_REPORT, &frag).pcm_16k.len();
        }
        assert!(pcm_bytes > 0, "FIBER0D Toggle must continue decoding audio after key release");

        // Press 2 stops and finishes cleanly with 0x00 + voice=Some(false)
        key_pkt[2] = 0x01;
        let r1_stop = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(r1_stop.voice, Some(false));
        assert_eq!(r1_stop.commands, vec![vec![0x00]]);
        assert!(!s.active && !s.ending);

        // Release 2 is a no-op
        key_pkt[2] = 0x00;
        let r1_stop_up = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert!(r1_stop_up.voice.is_none());
        assert!(r1_stop_up.commands.is_empty());

        // Round 2 starts cleanly without reconnect
        key_pkt[2] = 0x01;
        let r2_down = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(r2_down.voice, Some(true));
        assert_eq!(r2_down.commands, vec![vec![0x01]]);
        assert!(s.active);
    }

    #[test]
    fn fiber0d_hold_mode_rapid_repress_during_tail_restarts_cleanly() {
        let mut s = Fiber0dSession {
            hid: HidReports::parse(&[]).unwrap(),
            use_remote_mic: true,
            toggle_mode: false,
            decoder: Some(G7221Decoder::new()),
            fragments: Default::default(),
            lenient_tail: false,
            active: false,
            ending: false,
            voice_key_held: false,
        };
        let mut key_pkt = [0u8; 20];
        key_pkt[..3].copy_from_slice(&[0x82, 0x03, 0x01]);
        assert_eq!(s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt).voice, Some(true));

        key_pkt[2] = 0x00;
        let up = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(up.commands, vec![vec![0x00]]);
        assert!(s.ending && s.active);

        // Rapid re-press before 80ms tail finishes must emit ordered [End, Start] boundary!
        key_pkt[2] = 0x01;
        let next = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(next.voice, Some(true));
        assert!(next.voice_restarted);
        assert_eq!(next.voice_edges(), vec![false, true]);
        assert_eq!(next.commands, vec![vec![0x01]]);
        assert!(s.active && !s.ending);

        // R3-04: Switching away from remote mic while actively recording MUST emit stop command [0x00]!
        let sw = s.set_use_remote_mic(false);
        assert_eq!(sw.voice, Some(false));
        assert_eq!(sw.commands, vec![vec![0x00]]);
        assert!(!s.active && !s.ending);
    }

    /// The real map has to pass the same path the app uses at connect time — `is_verified_fiber0d`
    /// → `select_ble_voice_protocol` → `Fiber0dSession::new` — not a hand-built session, otherwise
    /// a wrong hash constant stays invisible while the device is still rejected in the field.
    #[test]
    fn fiber0d_issue20_real_map_is_accepted_end_to_end() {
        let map = cmzdb30_wide_report_map();
        let firmware = "CMZDB30_B304_1601_R01_11588";

        // The constant must be the hash of the raw GATT bytes, so the known-hash path also hits.
        assert_eq!(sha256_hex(&map), FIBER0D_WIDE_REPORT_MAP_SHA256);
        // The 20-byte layout check alone cannot match this map, so the wide layout must carry it.
        assert!(!has_fiber0d_report_structure(&map));
        assert!(has_fiber0d_wide_report_structure(&map));
        assert!(is_verified_fiber0d(firmware, &map));
        assert_eq!(
            select_ble_voice_protocol(&BleVoiceFingerprint {
                firmware: firmware.to_string(),
                report_map: map.to_vec(),
                atv_voice_service: false,
                notifying_non_input_reports: BTreeSet::new(),
                three_mode_voice_service: false,
            }),
            Some(VoiceProtocolId::Fiber0d)
        );

        // Derived from the map, not passed in: this is the regression the wire test cannot see.
        let mut s = Fiber0dSession::new(firmware, &map, true).expect("wide map is accepted");
        assert!(s.lenient_tail, "wide map must select the lenient tail check");

        let mut key_pkt = [0u8; 20];
        key_pkt[..3].copy_from_slice(&[0x82, 0x03, 0x01]);
        let opened = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(opened.voice, Some(true));

        // Three real 0xFC notifications of frame seq 0x001A, captured from this firmware. The tail
        // is the Issue #20 shape: `second[16..20]` is payload, `third[14..16]` is an independent
        // counter (0x001B) and `third[16..20]` is zero.
        let packets: [[u8; 20]; 3] = [
            [
                0x1A, 0x00, 0x00, 0x00, 0xA5, 0x59, 0xB2, 0x85, 0xD0, 0x4D, 0x3A, 0x1C, 0x18, 0xF0,
                0x94, 0xBA, 0x2C, 0x3A, 0x07, 0xEF,
            ],
            [
                0x1A, 0x00, 0x01, 0x00, 0x7E, 0x90, 0x68, 0xC5, 0x35, 0xF5, 0x7B, 0xF8, 0x15, 0x62,
                0x2A, 0x04, 0x82, 0x99, 0x98, 0x18,
            ],
            [
                0x1A, 0x00, 0x02, 0x00, 0xC0, 0x7D, 0x7E, 0x78, 0x01, 0xCC, 0xE9, 0xBB, 0x00, 0x00,
                0x1B, 0x00, 0x00, 0x00, 0x00, 0x00,
            ],
        ];
        let mut pcm = 0usize;
        let mut drops = 0u32;
        for packet in packets {
            let events = s.feed(FIBER0D_VOICE_FRAME_REPORT, &packet);
            pcm += events.pcm_16k.len();
            drops += events.dropped_frames;
        }
        assert_eq!(pcm, 640, "one G.722.1 frame is 320 samples of 16-bit PCM");
        assert_eq!(drops, 0);
        assert_eq!(s.fragment_errors(), 0);
    }

    /// The Issue #20 Report Map exactly as read from GATT `0x2A4B` (224 bytes).
    fn cmzdb30_wide_report_map() -> [u8; 224] {
        [
            0x05, 0x01, 0x09, 0x06, 0xA1, 0x01, 0x85, 0x01, 0x05, 0x07, 0x19, 0xE0, 0x29, 0xE7,
            0x15, 0x00, 0x25, 0x01, 0x75, 0x01, 0x95, 0x08, 0x81, 0x02, 0x95, 0x01, 0x75, 0x08,
            0x81, 0x01, 0x95, 0x05, 0x75, 0x01, 0x05, 0x08, 0x19, 0x01, 0x29, 0x05, 0x91, 0x02,
            0x95, 0x01, 0x75, 0x03, 0x91, 0x01, 0x95, 0x06, 0x75, 0x08, 0x15, 0x00, 0x25, 0xFF,
            0x05, 0x07, 0x19, 0x00, 0x29, 0xFF, 0x81, 0x00, 0xC0, 0x05, 0x01, 0x09, 0x02, 0xA1,
            0x01, 0x85, 0x02, 0x09, 0x01, 0xA1, 0x00, 0x05, 0x09, 0x19, 0x01, 0x29, 0x03, 0x15,
            0x00, 0x25, 0x01, 0x95, 0x03, 0x75, 0x01, 0x81, 0x02, 0x95, 0x01, 0x75, 0x05, 0x81,
            0x01, 0x05, 0x01, 0x09, 0x30, 0x09, 0x31, 0x09, 0x38, 0x15, 0x81, 0x25, 0x7F, 0x75,
            0x08, 0x95, 0x03, 0x81, 0x06, 0xC0, 0xC0, 0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01, 0x85,
            0x03, 0x19, 0x00, 0x2A, 0x9C, 0x02, 0x15, 0x00, 0x26, 0x9C, 0x02, 0x95, 0x01, 0x75,
            0x10, 0x81, 0x00, 0xC0, 0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01, 0x85, 0xFC, 0x95, 0xFF,
            0x75, 0x08, 0x15, 0x00, 0x26, 0xFF, 0x00, 0x81, 0x00, 0xC0, 0x05, 0x0C, 0x09, 0x01,
            0xA1, 0x01, 0x85, 0xFB, 0x95, 0xFF, 0x75, 0x08, 0x15, 0x00, 0x26, 0xFF, 0x00, 0x81,
            0x00, 0xC0, 0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01, 0x85, 0xF9, 0x95, 0xFF, 0x75, 0x08,
            0x15, 0x00, 0x26, 0xFF, 0x00, 0x81, 0x00, 0xC0, 0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01,
            0x85, 0xF8, 0x95, 0xFF, 0x75, 0x08, 0x15, 0x00, 0x26, 0xFF, 0x00, 0x81, 0x00, 0xC0,
        ]
    }

    /// Issue #20 (`CMZDB30_B304_1601_R01_11588`): 3rd fragment carries an independent counter in
    /// `third[14..16]` and zeros in `third[16..20]` instead of echoing `first[0..2]` / `second[16..20]`,
    /// and the keyboard report sends `hid:7:62` (`0x3E`) for the voice key.
    #[test]
    fn fiber0d_issue20_lenient_tail_survives_reset_and_tracks_hid_7_62() {
        assert!(FIBER0D_KNOWN_REPORT_MAP_SHA256S.contains(&FIBER0D_WIDE_REPORT_MAP_SHA256));
        assert!(is_fiber0d_software_revision("CMZDB30_B304_1601_R01_11588"));

        // Synthetic 3-fragment packet matching the Issue #20 wire tail layout:
        // seq=5 (05 00), index=0/1/2, second[16..20] != 0, third[12..14]=03 00,
        // third[14..16]=34 00 (independent counter != 05 00), third[16..20]=00 00 00 00.
        let mut f0 = [0u8; 20];
        f0[0..4].copy_from_slice(&[0x05, 0x00, 0x00, 0x00]);
        for (i, b) in f0[4..20].iter_mut().enumerate() {
            *b = 0x10 + i as u8;
        }
        let mut f1 = [0u8; 20];
        f1[0..4].copy_from_slice(&[0x05, 0x00, 0x01, 0x00]);
        for (i, b) in f1[4..20].iter_mut().enumerate() {
            *b = 0x20 + i as u8;
        }
        let mut f2 = [0u8; 20];
        f2[0..4].copy_from_slice(&[0x05, 0x00, 0x02, 0x00]);
        for (i, b) in f2[4..12].iter_mut().enumerate() {
            *b = 0x30 + i as u8;
        }
        f2[12..14].copy_from_slice(&[0x03, 0x00]);
        f2[14..16].copy_from_slice(&[0x34, 0x00]);
        f2[16..20].copy_from_slice(&[0x00, 0x00, 0x00, 0x00]);

        // Strict reassembler MUST reject this tail layout with 1 error.
        let mut strict = Fiber0dFragments::new(false);
        assert!(strict.feed(&f0).is_none());
        assert!(strict.feed(&f1).is_none());
        assert!(strict.feed(&f2).is_none());
        assert_eq!(strict.errors, 1);

        // Lenient reassembler MUST recover the exact 40-byte payload with 0 errors.
        let mut lenient = Fiber0dFragments::new(true);
        assert!(lenient.feed(&f0).is_none());
        assert!(lenient.feed(&f1).is_none());
        let frame = lenient.feed(&f2).expect("lenient tail must reassemble 40-byte frame");
        assert_eq!(&frame[0..16], &f0[4..20]);
        assert_eq!(&frame[16..32], &f1[4..20]);
        assert_eq!(&frame[32..40], &f2[4..12]);
        assert_eq!(lenient.errors, 0);

        // Full session test: pressing 0xF8 resets `fragments` yet MUST keep `lenient_tail = true`,
        // and `hid:7:62` (0x3E) MUST track `voice_key_held` and stay suppressed in remote-mic mode.
        let mut s = Fiber0dSession {
            hid: HidReports::parse(FIBER0D_KEYBOARD_MAP).unwrap(),
            use_remote_mic: true,
            toggle_mode: false,
            decoder: Some(G7221Decoder::new()),
            fragments: Fiber0dFragments::new(true),
            lenient_tail: true,
            active: false,
            ending: false,
            voice_key_held: false,
        };
        let mut key_pkt = [0u8; 20];
        key_pkt[..3].copy_from_slice(&[0x82, 0x03, 0x01]);
        let start = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(start.voice, Some(true));
        assert_eq!(start.commands, vec![vec![0x01]]);

        // Keyboard report reports 0x3E (hid:7:62): suppressed in remote-mic mode and marks held.
        let kb_down = s.feed(1, &[0, 0, 0x3E, 0, 0, 0, 0, 0]);
        assert!(kb_down.keys.is_empty());

        // Feed the 3 fragments after press-reset: MUST decode 640 bytes PCM with 0 dropped frames.
        let mut pcm = 0usize;
        let mut drops = 0u32;
        for frag in [f0, f1, f2] {
            let ev = s.feed(FIBER0D_VOICE_FRAME_REPORT, &frag);
            pcm += ev.pcm_16k.len();
            drops += ev.dropped_frames;
        }
        assert_eq!(pcm, 640);
        assert_eq!(drops, 0);

        // 20.8 s firmware stream cap (`82 03 00` while 0x3E is still held): reopens AND keeps lenient_tail!
        key_pkt[2] = 0x00;
        let reopen = s.feed(FIBER0D_VOICE_KEY_REPORT, &key_pkt);
        assert_eq!(reopen.commands, vec![vec![0x00], vec![0x01]]);
        assert!(s.active && !s.ending);
        let mut pcm2 = 0usize;
        for frag in [f0, f1, f2] {
            pcm2 += s.feed(FIBER0D_VOICE_FRAME_REPORT, &frag).pcm_16k.len();
        }
        assert_eq!(pcm2, 640, "reopened stream must retain lenient_tail");

        // Releasing 0x3E on keyboard report ends the held take.
        let kb_up = s.feed(1, &[0; 8]);
        assert!(kb_up.keys.is_empty());
        assert_eq!(kb_up.commands, vec![vec![0x00]]);
        assert!(s.ending);
        assert_eq!(s.finish_voice().voice, Some(false));

        // Switching to PC mic passes `hid:7:62` through as a normal key.
        let _ = s.set_use_remote_mic(false);
        let pc_down = s.feed(1, &[0, 0, 0x3E, 0, 0, 0, 0, 0]);
        assert_eq!(pc_down.keys, vec![("hid:7:62".to_string(), true)]);
    }

    #[test]
    fn atv_toggle_mode_handles_handshake_stop_reopen_and_second_tap() {
        let mut s = AtvVoiceSession::new(true);
        s.set_toggle_mode(true);

        // Press 1: CTL_START_SEARCH -> opens stream and sends TX_MIC_OPEN
        let r1 = s.on_ctl(&[CTL_START_SEARCH]);
        assert_eq!(r1.voice, Some(true));
        assert!(!r1.commands.is_empty());

        // Remote replies CTL_AUDIO_START as handshake confirmation -> MUST NOT stop!
        let hs = s.on_ctl(&[CTL_AUDIO_START, 0x00, CODEC_ADPCM_16K as u8, 0x00]);
        assert!(hs.voice.is_none());
        assert!(s.active);

        // Audio decodes
        assert!(!s.on_rx(&[0u8; 134]).pcm_16k.is_empty());

        // Release 1 sends CTL_AUDIO_STOP -> Toggle keeps stream open & re-requests TX_MIC_OPEN
        let rel = s.on_ctl(&[CTL_AUDIO_STOP]);
        assert!(rel.voice.is_none());
        assert!(!rel.commands.is_empty());
        assert!(s.active);

        // Remote replies CTL_AUDIO_START after re-open -> still keeps stream open and decodes PCM!
        assert!(s.on_ctl(&[CTL_AUDIO_START]).voice.is_none());
        assert!(!s.on_rx(&[0u8; 134]).pcm_16k.is_empty());

        // Press 2: CTL_START_SEARCH stops and emits voice=Some(false) + TX_MIC_CLOSE
        let r2 = s.on_ctl(&[CTL_START_SEARCH]);
        assert_eq!(r2.voice, Some(false));
        assert_eq!(r2.commands, vec![vec![TX_MIC_CLOSE, 0x00]]);
        assert!(!s.active);

        // Direct-start ATV remote in Toggle mode (CTL_AUDIO_START press 1 -> PCM -> press 2 stops)
        assert_eq!(s.on_ctl(&[CTL_AUDIO_START]).voice, Some(true));
        assert!(!s.on_rx(&[0u8; 134]).pcm_16k.is_empty());
        let direct_stop = s.on_ctl(&[CTL_AUDIO_START]);
        assert_eq!(direct_stop.voice, Some(false));
        assert!(!s.active);
        // Google's remote follows each AUDIO_START with 08 from the same press: it must not
        // re-open the stream the second press just closed.
        let trailing = s.on_ctl(&[CTL_START_SEARCH]);
        assert!(trailing.voice.is_none() && trailing.commands.is_empty() && !s.active);
    }

    /// Google's remote (`18D1:9450`) as the remote-mic-app hardware notes log it: the press opens
    /// its own stream, which must be closed by its exact id before a MIC_OPEN is accepted.
    fn google_session(toggle: bool) -> AtvVoiceSession {
        let mut s = AtvVoiceSession::new(true);
        s.set_toggle_mode(toggle);
        let _ = s.tick(0);
        let _ = s.on_ctl(&[0x0B, 0x01, 0x00, 0x02, 0x03, 0x00, 0xA0, 0x00, 0x00]);
        s
    }

    #[test]
    fn atv_hold_release_closes_the_press_stream_by_id() {
        let mut s = google_session(false);
        assert_eq!(s.on_ctl(&[0x04, 0x03, 0x02, 0x32]).voice, Some(true));
        assert!(s.on_ctl(&[CTL_START_SEARCH]).commands.is_empty());
        let stop = s.on_ctl(&[0x00, 0x02]);
        assert_eq!(stop.voice, Some(false));
        assert_eq!(stop.commands, vec![vec![TX_MIC_CLOSE, 0x32]]);
    }

    #[test]
    fn atv_toggle_closes_the_press_then_latches_a_stream_and_ends_on_the_next_press() {
        let mut s = google_session(true);
        let _ = s.tick(1_000);
        assert_eq!(s.on_ctl(&[0x04, 0x03, 0x02, 0x32]).voice, Some(true));
        assert!(s.on_ctl(&[CTL_START_SEARCH]).commands.is_empty());
        assert!(!s.on_rx(&[0x11; 160]).pcm_16k.is_empty());

        // Release: close the press's stream by id; nothing is opened in the same instant.
        let rel = s.on_ctl(&[0x00, 0x02]);
        assert_eq!(rel.voice, None);
        assert_eq!(rel.commands, vec![vec![TX_MIC_CLOSE, 0x32]]);
        assert!(s.active);
        // A ghost start right behind the release is not a second press.
        let _ = s.tick(1_040);
        let ghost = s.on_ctl(&[0x04, 0x00, 0x02, 0x33]);
        assert!(ghost.voice.is_none() && ghost.commands.is_empty() && s.active);

        // 250 ms after the release: MIC_OPEN, again after 400 ms without an answer, alternating
        // the mode byte (the compatible batch answers `00`, Google's own batch `01`).
        assert!(s.tick(1_200).commands.is_empty());
        assert_eq!(s.tick(1_250).commands, vec![vec![TX_MIC_OPEN, 0x00]]);
        assert!(s.tick(1_600).commands.is_empty());
        assert_eq!(s.tick(1_650).commands, vec![vec![TX_MIC_OPEN, 0x01]]);
        // The granted stream carries the same reason byte as a press; it keeps the take going.
        let _ = s.tick(1_690);
        let grant = s.on_ctl(&[0x04, 0x03, 0x02, 0x34]);
        assert!(grant.voice.is_none() && grant.commands.is_empty() && s.active);
        assert!(!s.on_rx(&[0x11; 160]).pcm_16k.is_empty());
        assert!(s.tick(1_700).commands.is_empty(), "no more MIC_OPEN once granted");
        assert_eq!(s.tick(11_700).commands, vec![vec![TX_MIC_EXTEND, 0x34]]);

        // Second press: end the take and close the granted stream; the press's own stream is
        // closed when it is released.
        let _ = s.tick(12_000);
        let end = s.on_ctl(&[0x04, 0x03, 0x02, 0x35]);
        assert_eq!(end.voice, Some(false));
        assert_eq!(end.commands, vec![vec![TX_MIC_CLOSE, 0x34]]);
        assert!(s.on_ctl(&[CTL_START_SEARCH]).commands.is_empty());
        assert_eq!(s.on_ctl(&[0x00, 0x02]).commands, vec![vec![TX_MIC_CLOSE, 0x35]]);
        assert!(!s.active);

        // The next press starts a new take.
        let _ = s.tick(15_000);
        assert_eq!(s.on_ctl(&[0x04, 0x03, 0x02, 0x36]).voice, Some(true));
    }

    #[test]
    fn atv_toggle_ends_the_take_when_the_remote_never_grants_the_latch() {
        let mut s = google_session(true);
        let _ = s.tick(1_000);
        let _ = s.on_ctl(&[0x04, 0x03, 0x02, 0x40]);
        let _ = s.on_ctl(&[0x00, 0x02]);
        assert_eq!(s.tick(1_250).commands, vec![vec![TX_MIC_OPEN, 0x00]]);
        assert_eq!(s.tick(1_650).commands, vec![vec![TX_MIC_OPEN, 0x01]]);
        assert_eq!(s.tick(2_050).commands, vec![vec![TX_MIC_OPEN, 0x00]]);
        let gave_up = s.tick(2_450);
        assert_eq!(gave_up.voice, Some(false));
        assert!(gave_up.commands.is_empty());
        assert!(!s.active);
        // A late answer is closed at once instead of starting a take nobody asked for.
        let _ = s.tick(2_600);
        let late = s.on_ctl(&[0x04, 0x03, 0x02, 0x41]);
        assert_eq!(late.voice, None);
        assert_eq!(late.commands, vec![vec![TX_MIC_CLOSE, 0x41]]);
        assert!(!s.active);
    }

    #[test]
    fn atv_toggle_slow_remote_answering_every_retry_keeps_one_take() {
        // 2026-11-30, `0x011B` batch: the latch was answered ~1.1 s after the first
        // MIC_OPEN, once per MIC_OPEN sent (`04 00`, `04 01`, `04 00`, stream 0). The extra
        // answers used to end the take (closing stream 0) and start another, every 1.3 s.
        let mut s = google_session(true);
        let _ = s.tick(1_000);
        assert_eq!(s.on_ctl(&[0x04, 0x03, 0x02, 0x15]).voice, Some(true));
        let _ = s.tick(4_000);
        assert_eq!(s.on_ctl(&[0x00, 0x02]).commands, vec![vec![TX_MIC_CLOSE, 0x15]]);
        assert_eq!(s.tick(4_250).commands, vec![vec![TX_MIC_OPEN, 0x00]]);
        assert_eq!(s.tick(4_650).commands, vec![vec![TX_MIC_OPEN, 0x01]]);
        assert_eq!(s.tick(5_050).commands, vec![vec![TX_MIC_OPEN, 0x00]]);
        let _ = s.tick(5_300);
        for answer in [[0x04, 0x00, 0x02, 0x00], [0x04, 0x01, 0x02, 0x00], [0x04, 0x00, 0x02, 0x00]] {
            let ev = s.on_ctl(&answer);
            assert!(ev.voice.is_none(), "an answer is not a press");
            assert!(ev.commands.is_empty(), "the granted stream stays open");
            assert!(s.active);
        }
        assert!(!s.on_rx(&[0x11; 128]).pcm_16k.is_empty());
        assert!(s.tick(5_400).commands.is_empty(), "no more MIC_OPEN once granted");

        // The user's next press ends the take and closes the granted stream.
        let _ = s.tick(9_000);
        let end = s.on_ctl(&[0x04, 0x03, 0x02, 0x16]);
        assert_eq!(end.voice, Some(false));
        assert_eq!(end.commands, vec![vec![TX_MIC_CLOSE, 0x00]]);
    }

    #[test]
    fn atv_toggle_answers_after_the_take_gave_up_are_all_closed() {
        let mut s = google_session(true);
        let _ = s.tick(1_000);
        let _ = s.on_ctl(&[0x04, 0x03, 0x02, 0x20]);
        let _ = s.tick(2_000);
        let _ = s.on_ctl(&[0x00, 0x02]);
        assert_eq!(s.tick(2_250).commands.len(), 1);
        assert_eq!(s.tick(2_650).commands.len(), 1);
        assert_eq!(s.tick(3_050).commands.len(), 1);
        assert_eq!(s.tick(3_450).voice, Some(false), "no answer: the take ends");
        // All three answers arrive afterwards: each is closed, none starts a take.
        let _ = s.tick(3_600);
        for answer in [[0x04, 0x00, 0x02, 0x00], [0x04, 0x01, 0x02, 0x00], [0x04, 0x00, 0x02, 0x00]] {
            let ev = s.on_ctl(&answer);
            assert_eq!(ev.voice, None);
            assert_eq!(ev.commands, vec![vec![TX_MIC_CLOSE, 0x00]]);
            assert!(!s.active);
        }
        // A press after that starts a new take as usual.
        let _ = s.tick(6_000);
        assert_eq!(s.on_ctl(&[0x04, 0x03, 0x02, 0x22]).voice, Some(true));
    }

    #[test]
    fn atv_low_nibble_first_firmware_decodes_the_other_nibble_order() {
        let mut high = google_session(false);
        let mut low = google_session(false);
        low.low_nibble_first = true;
        let _ = high.on_ctl(&[0x04, 0x03, 0x02, 0x01]);
        let _ = low.on_ctl(&[0x04, 0x03, 0x02, 0x01]);
        let a = high.on_rx(&[0x17, 0x71, 0x07, 0x70]).pcm_16k;
        let b = low.on_rx(&[0x71, 0x17, 0x70, 0x07]).pcm_16k;
        assert_eq!(a, b);
        assert!(a.iter().any(|&b| b != 0));
    }
}

// ---------------------------------------------------------------------------
// BLE voice protocol recognition (single ordered registry)
// ---------------------------------------------------------------------------

/// What a BLE remote exposes at connect time, gathered by GATT reads only (nothing is written to
/// the remote before a protocol is chosen).
#[derive(Debug, Clone, Default)]
pub struct BleVoiceFingerprint {
    pub firmware: String,
    pub report_map: Vec<u8>,
    /// ATV Voice service with its TX / RX / CTL characteristics.
    pub atv_voice_service: bool,
    /// HID report ids that can notify although their Report Reference is not "input".
    pub notifying_non_input_reports: BTreeSet<u8>,
    /// 3ModeRemote vendor service `c1764e61…` with notify char `…7903` and a CCCD.
    pub three_mode_voice_service: bool,
}

/// Pick the built-in voice protocol for a BLE remote. Checks run from most to least specific and
/// the first match wins; each check is structural only. The chosen session then validates the live
/// voice data (sync words, CRC, sequence) and reports what it cannot decode as dropped frames, so
/// a wrong guess degrades to "keys only" instead of producing noise.
pub fn select_ble_voice_protocol(fp: &BleVoiceFingerprint) -> Option<VoiceProtocolId> {
    if is_verified_fiber0d(&fp.firmware, &fp.report_map) {
        Some(VoiceProtocolId::Fiber0d)
    } else if fp.atv_voice_service {
        Some(VoiceProtocolId::AtvVoice)
    } else if HidMsbcSession::matches(&fp.notifying_non_input_reports) {
        Some(VoiceProtocolId::HidMsbc)
    } else if fp.three_mode_voice_service {
        Some(VoiceProtocolId::ThreeModeSbc)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// 3ModeRemote (`C753:527D`) BLE vendor voice: SBC over GATT notifications
// ---------------------------------------------------------------------------

/// Vendor GATT service `c1764e61-a0bc-4e0c-0dcf-23b4338b7901`，BLE 128-bit UUID 小端字节序。
pub const THREE_MODE_SERVICE_UUID: [u8; 16] = [
    0x01, 0x79, 0x8b, 0x33, 0xb4, 0x23, 0xcf, 0x0d, 0x0c, 0x4e, 0xbc, 0xa0, 0x61, 0x4e, 0x76, 0xc1,
];
/// 语音 notify 特征 `c1764e61-a0bc-4e0c-0dcf-23b4338b7903`（handle 0x0059），同样为小端字节序。
pub const THREE_MODE_VOICE_UUID: [u8; 16] = [
    0x03, 0x79, 0x8b, 0x33, 0xb4, 0x23, 0xcf, 0x0d, 0x0c, 0x4e, 0xbc, 0xa0, 0x61, 0x4e, 0x76, 0xc1,
];
/// 按下语音键：5 字节 ASCII。
pub const THREE_MODE_START: &[u8] = b"START";
/// 松开语音键：8 字节 ASCII。
pub const THREE_MODE_AUDIO_END: &[u8] = b"AUDIOEND";
/// 音频通知：4B 序号(BE) + 4B 毫秒时钟(BE) + 2 × 68B SBC 帧 = 256 样本 = 16 ms。
pub const THREE_MODE_PACKET_LEN: usize = 144;
/// 单帧 SBC：68 字节 = 8 ms = 128 样本。
pub const THREE_MODE_FRAME_LEN: usize = 68;
/// 会话中超过这么久没有任何通知就视作松手（AUDIOEND 丢失兜底），结束本段。
pub const THREE_MODE_IDLE_TIMEOUT_MS: u64 = 400;

/// 3ModeRemote 的语音状态机：
/// - `START`  → `voice: Some(true)`（同时重置 SBC 滤波器状态）
/// - 144B 包  → 拆 2 个 SBC 帧，解码成 16-bit LE PCM 放进 `pcm_16k`（每包 512 字节）
/// - `AUDIOEND` → `voice: Some(false)`
///
/// 与其它协议不同，这只遥控器自己决定何时开/停流：主机不需要向它写任何命令，
/// 只需要写 CCCD `01 00` 把 `…7903` 的 notify 打开。因此 `toggle_mode` 对它无效
///（按住说话：松手即 AUDIOEND，软件无法维持流）。
pub struct ThreeModeVoiceSession {
    use_remote_mic: bool,
    decoder: Option<SbcDecoder>,
    pub active: bool,
    last_seq: Option<u32>,
    last_packet_ms: u64,
}

impl ThreeModeVoiceSession {
    pub fn new(use_remote_mic: bool) -> Self {
        Self {
            use_remote_mic,
            decoder: use_remote_mic.then(SbcDecoder::new),
            active: false,
            last_seq: None,
            last_packet_ms: 0,
        }
    }

    /// Hold-to-talk only：等同于 no-op，保留接口以匹配 collector 的调用形状。
    pub fn set_toggle_mode(&mut self, _toggle: bool) {}

    pub fn set_use_remote_mic(&mut self, enabled: bool) -> ReportEvents {
        if enabled == self.use_remote_mic {
            return ReportEvents::default();
        }
        self.use_remote_mic = enabled;
        if enabled {
            self.decoder = Some(SbcDecoder::new());
            ReportEvents::default()
        } else {
            let was_active = self.active;
            self.decoder = None;
            self.active = false;
            self.last_seq = None;
            ReportEvents {
                voice: was_active.then_some(false),
                ..Default::default()
            }
        }
    }

    /// 喂入一条来自 `…7903` 的 notify。
    pub fn feed(&mut self, payload: &[u8], now_ms: u64) -> ReportEvents {
        if payload == THREE_MODE_START {
            let restarted = self.active;
            self.active = true;
            self.last_seq = None;
            self.last_packet_ms = now_ms;
            if let Some(d) = self.decoder.as_mut() {
                d.reset();
            }
            return ReportEvents {
                voice: Some(true),
                voice_restarted: restarted,
                ..Default::default()
            };
        }
        if payload == THREE_MODE_AUDIO_END {
            if !self.active {
                return ReportEvents::default();
            }
            self.active = false;
            self.last_seq = None;
            return ReportEvents {
                voice: Some(false),
                ..Default::default()
            };
        }
        if !self.active || payload.len() != THREE_MODE_PACKET_LEN {
            return ReportEvents::default();
        }
        self.last_packet_ms = now_ms;
        let Some(decoder) = self.decoder.as_mut() else {
            // 未选择"用遥控器麦克风"：保持会话边界但不输出音频（与 Fiber0d 一致）。
            return ReportEvents::default();
        };
        let seq = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
        let mut dropped = 0u32;
        if let Some(last) = self.last_seq {
            let expect = last.wrapping_add(1);
            if seq != expect {
                // 跳号：中间丢了整包（每包 2 帧 / 16 ms）
                dropped = seq.wrapping_sub(expect);
            }
        }
        self.last_seq = Some(seq);
        let mut pcm = Vec::with_capacity(2 * 128 * 2);
        for off in [8usize, 8 + THREE_MODE_FRAME_LEN] {
            match decoder.decode(&payload[off..off + THREE_MODE_FRAME_LEN]) {
                Ok(samples) => {
                    for s in samples {
                        pcm.extend_from_slice(&s.to_le_bytes());
                    }
                }
                Err(_) => dropped += 1, // 坏帧（CRC/布局）丢 8 ms，计一次丢帧
            }
        }
        ReportEvents {
            pcm_16k: pcm,
            dropped_frames: dropped,
            ..Default::default()
        }
    }

    /// collector 主循环定期调用（约 25 ms 一次）：AUDIOEND 丢失时兜底结束。
    pub fn tick(&mut self, now_ms: u64) -> ReportEvents {
        if self.active && now_ms.saturating_sub(self.last_packet_ms) > THREE_MODE_IDLE_TIMEOUT_MS {
            self.active = false;
            self.last_seq = None;
            return ReportEvents {
                voice: Some(false),
                ..Default::default()
            };
        }
        ReportEvents::default()
    }

    pub fn finish_voice(&mut self) -> ReportEvents {
        let was_active = self.active;
        self.active = false;
        self.last_seq = None;
        ReportEvents {
            voice: was_active.then_some(false),
            ..Default::default()
        }
    }

    pub fn disconnect(&mut self) -> ReportEvents {
        self.finish_voice()
    }
}

#[cfg(test)]
mod three_mode_tests {
    use super::*;

    /// capture/ble-raw-1433.txt, burst_1 帧 31（第一帧浊音）的 68 字节。
    const GOLDEN_FRAME: [u8; 68] = [
        0x9C, 0x31, 0x1E, 0x1D, 0xA6, 0x65, 0x55, 0x54, 0x8E, 0x57, 0x31, 0xC6, 0x6B, 0x22, 0x05,
        0x19, 0xB3, 0x66, 0xCD, 0x68, 0xDD, 0x91, 0x56, 0xA7, 0x71, 0x63, 0x22, 0xF5, 0xDF, 0x28,
        0x9C, 0xE7, 0x8A, 0x5B, 0x30, 0x0A, 0x51, 0x69, 0xB9, 0x64, 0x0D, 0xBA, 0xF9, 0x1D, 0xB5,
        0x4C, 0x86, 0x32, 0xDD, 0x2A, 0x6A, 0x12, 0x6D, 0x87, 0x57, 0x81, 0x55, 0xE6, 0x59, 0xA4,
        0xD7, 0x18, 0x82, 0xEB, 0x59, 0x16, 0xDB, 0x2D,
    ];

    #[test]
    fn start_packet_end_lifecycle() {
        let mut s = ThreeModeVoiceSession::new(true);
        assert_eq!(s.feed(b"START", 0).voice, Some(true));
        let mut pkt = vec![0u8; THREE_MODE_PACKET_LEN];
        pkt[0..4].copy_from_slice(&0u32.to_be_bytes());
        pkt[8..76].copy_from_slice(&GOLDEN_FRAME);
        pkt[76..144].copy_from_slice(&GOLDEN_FRAME);
        let ev = s.feed(&pkt, 16);
        assert_eq!(ev.pcm_16k.len(), 512);
        assert_eq!(ev.dropped_frames, 0);
        assert_eq!(i16::from_le_bytes([ev.pcm_16k[0], ev.pcm_16k[1]]), 0);
        // 第二包 seq=1，正常解码
        pkt[0..4].copy_from_slice(&1u32.to_be_bytes());
        let ev = s.feed(&pkt, 32);
        assert_eq!(ev.pcm_16k.len(), 512);
        assert_eq!(s.feed(b"AUDIOEND", 40).voice, Some(false));
        assert_eq!(s.feed(&pkt, 48).pcm_16k.len(), 0); // 结束后不再收
    }

    #[test]
    fn sequence_gap_and_bad_crc_are_counted() {
        let mut s = ThreeModeVoiceSession::new(true);
        let _ = s.feed(b"START", 0);
        let mut pkt = vec![0u8; THREE_MODE_PACKET_LEN];
        pkt[8..76].copy_from_slice(&GOLDEN_FRAME);
        pkt[76..144].copy_from_slice(&GOLDEN_FRAME);
        pkt[0..4].copy_from_slice(&0u32.to_be_bytes());
        let _ = s.feed(&pkt, 16);
        pkt[0..4].copy_from_slice(&3u32.to_be_bytes()); // 缺 seq 1、2 两包
        let ev = s.feed(&pkt, 32);
        assert_eq!(ev.dropped_frames, 2);
        pkt[0..4].copy_from_slice(&4u32.to_be_bytes());
        pkt[80] ^= 0xFF; // 破坏第二帧 CRC
        let ev = s.feed(&pkt, 48);
        assert_eq!(ev.pcm_16k.len(), 256); // 第一帧仍输出
        assert_eq!(ev.dropped_frames, 1);
    }

    #[test]
    fn idle_timeout_closes_take() {
        let mut s = ThreeModeVoiceSession::new(true);
        let _ = s.feed(b"START", 0);
        assert_eq!(s.tick(100).voice, None);
        assert_eq!(s.tick(500).voice, Some(false));
    }
}


// ---------------------------------------------------------------------------
// BLE mSBC over HID reports (`2717:32B8`)
// ---------------------------------------------------------------------------

pub const HID_MSBC_CONTROL_REPORT: u8 = 5;
pub const HID_MSBC_AUDIO_REPORTS: [u8; 3] = [6, 7, 8];
pub const HID_MSBC_VOICE_KEY_USAGE: &str = "hid:7:62";
/// The remote emits one frame per 7.5 ms connection event; slower intervals lose most frames.
pub const HID_MSBC_CONN_INTERVAL: u16 = 6;
/// End a take when no audio arrived this long after its start (audio starts within ~150 ms).
pub const HID_MSBC_NO_AUDIO_TIMEOUT_MS: u64 = 2_000;
/// End a take when audio stopped this long (frames arrive every 7.5 ms while the key is held).
pub const HID_MSBC_AUDIO_GAP_MS: u64 = 500;
/// After the release the remote still sends what it buffered: keep decoding up to this long,
/// or until [`HID_MSBC_TAIL_QUIET_MS`] pass without a frame.
pub const HID_MSBC_TAIL_MS: u64 = 200;
pub const HID_MSBC_TAIL_QUIET_MS: u64 = 80;
/// HFP H2 header (2 bytes) + 57-byte mSBC frame + 1 padding byte, split into 3 x 20-byte reports.
const H2_FRAME_LEN: usize = 60;
const H2_SEQ: [u8; 4] = [0x08, 0x38, 0xC8, 0xF8];

fn h2_seq_index(frame: &[u8]) -> Option<usize> {
    if frame.len() >= 3 && frame[0] == 0x01 && frame[2] == remotehub_codec_msbc::MSBC_SYNCWORD {
        H2_SEQ.iter().position(|&s| s == frame[1])
    } else {
        None
    }
}

/// Voice remote that streams mSBC over HID: report 5 `01…` / `00…` marks voice start / end
/// (the voice key also sends `hid:7:62`), audio frames rotate over reports 6/7/8. The remote
/// starts and stops the stream itself, so Toggle mode behaves like Hold.
///
/// A take must never outlive the key: report 5 `00` or the voice key's release start a short tail
/// ([`HID_MSBC_TAIL_MS`]) for frames the remote still had buffered; audio that stops
/// ([`HID_MSBC_AUDIO_GAP_MS`]) or never starts ([`HID_MSBC_NO_AUDIO_TIMEOUT_MS`]) ends it too
/// (call [`HidMsbcSession::tick`] periodically).
pub struct HidMsbcSession {
    hid: HidReports,
    decoder: Option<MsbcDecoder>,
    partial: std::collections::BTreeMap<u8, Vec<u8>>,
    last_seq: Option<usize>,
    started_ms: u64,
    last_audio_ms: Option<u64>,
    /// Released: decode the remote's buffered tail until this time.
    ending_until_ms: Option<u64>,
    pub active: bool,
}

impl HidMsbcSession {
    /// Structural fingerprint: control report 5 and audio reports 6/7/8 all notify.
    pub fn matches(notifying_non_input_reports: &BTreeSet<u8>) -> bool {
        notifying_non_input_reports.contains(&HID_MSBC_CONTROL_REPORT)
            && HID_MSBC_AUDIO_REPORTS
                .iter()
                .all(|r| notifying_non_input_reports.contains(r))
    }

    pub fn new(report_map: &[u8], use_remote_mic: bool) -> Result<Self, ProtocolError> {
        let hid = HidReports::parse(report_map)?;
        Ok(Self {
            hid,
            decoder: use_remote_mic.then(MsbcDecoder::new),
            partial: std::collections::BTreeMap::new(),
            last_seq: None,
            started_ms: 0,
            last_audio_ms: None,
            ending_until_ms: None,
            active: false,
        })
    }

    pub fn key_report_ids(&self) -> BTreeSet<u8> {
        self.hid.key_report_ids()
    }

    pub fn has_report_ids(&self) -> bool {
        self.hid.has_ids
    }

    pub fn set_use_remote_mic(&mut self, enabled: bool) -> ReportEvents {
        if enabled == self.decoder.is_some() {
            return ReportEvents::default();
        }
        if enabled {
            self.decoder = Some(MsbcDecoder::new());
            ReportEvents::default()
        } else {
            let ev = self.finish_voice();
            self.decoder = None;
            ev
        }
    }

    pub fn feed(&mut self, report: u8, data: &[u8], now_ms: u64) -> ReportEvents {
        if report == HID_MSBC_CONTROL_REPORT {
            if self.decoder.is_none() {
                return ReportEvents::default();
            }
            return match data.first() {
                Some(1) if !self.active || self.ending_until_ms.is_some() => {
                    // A quick re-press during the tail ends that take first ([End, Start]).
                    let restarted = self.active;
                    self.active = true;
                    self.ending_until_ms = None;
                    self.partial.clear();
                    self.last_seq = None;
                    self.started_ms = now_ms;
                    self.last_audio_ms = None;
                    if let Some(d) = self.decoder.as_mut() {
                        d.reset();
                    }
                    ReportEvents {
                        voice: Some(true),
                        voice_restarted: restarted,
                        ..Default::default()
                    }
                }
                Some(0) => self.begin_tail(now_ms),
                _ => ReportEvents::default(),
            };
        }
        if HID_MSBC_AUDIO_REPORTS.contains(&report) {
            return self.feed_audio(report, data, now_ms);
        }
        let mut payload = Vec::with_capacity(1 + data.len());
        if self.hid.has_ids {
            payload.push(report);
        }
        payload.extend_from_slice(data);
        let Ok(decoded) = self.hid.decode(&payload) else {
            return ReportEvents::default();
        };
        let remote_mic = self.decoder.is_some();
        let voice_key_released = decoded
            .iter()
            .any(|(code, down)| !down && code == HID_MSBC_VOICE_KEY_USAGE);
        let keys = decoded
            .into_iter()
            .filter(|(code, _)| {
                (code.starts_with("hid:7:") || code.starts_with("hid:12:"))
                    && (!remote_mic || code != HID_MSBC_VOICE_KEY_USAGE)
            })
            .collect();
        let mut ev = if voice_key_released && self.active {
            self.begin_tail(now_ms)
        } else {
            ReportEvents::default()
        };
        ev.keys = keys;
        ev
    }

    fn begin_tail(&mut self, now_ms: u64) -> ReportEvents {
        if self.active && self.ending_until_ms.is_none() {
            self.ending_until_ms = Some(now_ms.saturating_add(HID_MSBC_TAIL_MS));
        }
        ReportEvents::default()
    }

    /// End a take whose audio never started or stopped (lost release / out of range).
    pub fn tick(&mut self, now_ms: u64) -> ReportEvents {
        if !self.active {
            return ReportEvents::default();
        }
        if let Some(until) = self.ending_until_ms {
            let quiet = self
                .last_audio_ms
                .is_none_or(|last| now_ms.saturating_sub(last) > HID_MSBC_TAIL_QUIET_MS);
            return if now_ms >= until || quiet {
                self.finish_voice()
            } else {
                ReportEvents::default()
            };
        }
        let stalled = match self.last_audio_ms {
            None => now_ms.saturating_sub(self.started_ms) > HID_MSBC_NO_AUDIO_TIMEOUT_MS,
            Some(last) => now_ms.saturating_sub(last) > HID_MSBC_AUDIO_GAP_MS,
        };
        if stalled {
            self.finish_voice()
        } else {
            ReportEvents::default()
        }
    }

    fn feed_audio(&mut self, report: u8, data: &[u8], now_ms: u64) -> ReportEvents {
        let Some(decoder) = self.decoder.as_mut() else {
            return ReportEvents::default();
        };
        if !self.active {
            return ReportEvents::default();
        }
        self.last_audio_ms = Some(now_ms);
        // Lost frames are counted once, from the H2 sequence gap of the next complete frame; an
        // incomplete frame is simply discarded when the next frame starts on its report.
        let buf = self.partial.entry(report).or_default();
        if h2_seq_index(data).is_some() {
            buf.clear();
        } else if buf.is_empty() {
            return ReportEvents::default();
        }
        buf.extend_from_slice(data);
        // With a raised ATT MTU one notification may carry a whole frame or several.
        let mut ev = ReportEvents::default();
        while buf.len() >= H2_FRAME_LEN {
            let rest = buf.split_off(H2_FRAME_LEN);
            let frame = std::mem::replace(buf, rest);
            let seq = h2_seq_index(&frame);
            if let (Some(prev), Some(cur)) = (self.last_seq, seq) {
                ev.dropped_frames += ((cur + 4 - prev - 1) % 4) as u32;
            }
            self.last_seq = seq;
            match decoder.decode(&frame[2..2 + MSBC_FRAME_LEN]) {
                Ok(pcm) => ev.pcm_16k.extend_from_slice(&pcm),
                Err(_) => ev.dropped_frames += 1,
            }
            if !buf.is_empty() && h2_seq_index(buf).is_none() {
                buf.clear();
            }
        }
        ev
    }

    /// End the current utterance (remote release, host stop or mic switched off).
    pub fn finish_voice(&mut self) -> ReportEvents {
        self.partial.clear();
        self.ending_until_ms = None;
        let was_active = self.active;
        self.active = false;
        ReportEvents {
            voice: was_active.then_some(false),
            ..Default::default()
        }
    }

    pub fn disconnect(&mut self) -> ReportEvents {
        self.hid.clear_state();
        self.finish_voice()
    }
}
