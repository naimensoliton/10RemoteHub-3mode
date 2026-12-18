//! Pure-Rust USB-HCI LE Central + GATT HID-over-GATT (0x1812) + Voice (`FIBER0D` / `ATV Voice`)
//! live collector and scanner for external USB Bluetooth dongles.
//!
//! Mirrors 0.3.2 `ble_dongle_reader.py`:
//! - Auto-selects external USB Bluetooth HCI dongles (`E0/01/01`) without touching built-in radios.
//! - Stages & downloads `0BDA:*` firmware when needed (local/DriverStore first, bundled fallback).
//! - On macOS selects the configuration of a driverless, unconfigured external dongle before claiming.
//! - Enforces 7.5–15 ms voice connection intervals (`VOICE_CONN_INTERVAL_MIN..MAX`).
//! - Discovers `0x1812` HID Report Map + `0x180A` PnP ID/Firmware + `ab5e0001` ATV Voice.
//! - Feeds `Fiber0dSession`, `AtvVoiceSession`, or `GenericBleSession` cleanly into `SourceEvent`.

use crate::diag_log::{DiagLog, NotifyTrace, hex_prefix};
use crate::hci_proto::{
    AclReassembler, GATT_LAYOUT_VERSION,
    L2CAP_CID_LE_SIGNALING, att_reply_for_peer, is_peer_originated_att, le_signal_reply,
    remote_conn_param_reply,
    ATT_ERR_INSUFFICIENT_AUTH, ATT_ERR_INSUFFICIENT_ENC, ATT_ERR_INSUFFICIENT_ENC_KEY_SIZE,
    ATT_OP_EXCHANGE_MTU_REQ, ATT_OP_HANDLE_VALUE_NTF, ATT_OP_READ_BY_GROUP_TYPE_REQ,
    ATT_OP_READ_BY_TYPE_REQ, ATT_OP_READ_REQ, ATT_OP_WRITE_REQ, BleBondRecord, BleBondStore,
    GattLayout, LOCAL_ATT_MTU,
    HCI_EVT_ENCRYPTION_CHANGE,
    HCI_OP_LE_CREATE_CONN, HCI_OP_LE_RAND, HCI_OP_LE_SET_SCAN_ENABLE, HCI_OP_LE_SET_SCAN_PARAMS,
    HCI_OP_READ_BD_ADDR, HCI_OP_READ_LOCAL_VERSION, HCI_OP_RESET, HciError, L2CAP_CID_ATT,
    L2CAP_CID_SMP, SmpAction, SmpJustWorksInitiator, SmpPhase, encode_att_write_cmd,
    encode_fiber0d_cmd_write, encode_hci_command,
    encode_conn_update, encode_le_start_encryption, encode_voice_conn_update, hex_to_fixed,
    is_known_external_bt_dongle, is_known_integrated_bt_device, is_usb_bluetooth_hci,
    parse_att_notification, parse_local_version_resp,
};
#[cfg(target_os = "windows")]
use crate::rtk_firmware::stage_driverstore_firmware;
use crate::rtk_firmware::{
    HCI_OP_RTK_READ_ROM_VERSION, download_rtk_firmware_with, is_rtk_usb_dongle,
    load_rtk_firmware_for_chip, load_rtk_firmware_or_bundled, parse_rtk_rom_version,
};
use nusb::transfer::{ControlOut, ControlType, Direction, EndpointType, Recipient, RequestBuffer};
use remotehub_core::model::RawKeyPacket;
use remotehub_core::protocols::{
    AtvVoiceSession, FIBER0D_VOICE_COMMAND_REPORT, FIBER0D_VOICE_FRAME_REPORT,
    FIBER0D_VOICE_KEY_REPORT, FIBER0D_VOICE_TAIL_MS, Fiber0dSession, GenericBleSession,
    BleVoiceFingerprint, HID_MSBC_AUDIO_REPORTS, HID_MSBC_CONN_INTERVAL, HID_MSBC_CONTROL_REPORT,
    HidMsbcSession, ReportEvents, THREE_MODE_SERVICE_UUID, THREE_MODE_VOICE_UUID,
    ThreeModeVoiceSession, VoiceProtocolId, fallback_ble_pair, parse_pnp_id,
    select_ble_voice_protocol,
};
use remotehub_core::source::{ChannelHealth, HealthCode, SourceEvent, SourceStatus, TransportKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU16, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

/// Encryption with the saved key got no answer, or the link dropped meanwhile: the remote is not
/// really there (a waking remote that went quiet), so pairing again would only wait in vain.
const ENCRYPTION_NO_ANSWER: &str = "等待 BLE 链路加密完成超时";
const ENCRYPTION_LINK_LOST: &str = "BLE 加密阶段连接已断开";
/// One auto-reconnect LE Create Connection runs this long before it is reissued. A sleeping
/// remote only advertises briefly after a key press, and on the `0A12:0001` dongle connections
/// came right after a fresh request while long requests sat idle (a switch back to `2717:32B8`
/// took 21 s), so short back-to-back requests replace the old 10 s ones every 6 s.
const AUTO_RECONNECT_TRY: Duration = Duration::from_secs(4);
/// Verbatim ACL fragmentation/framing anomalies per link in `ble-direct.log`, then counts.
const ACL_ANOMALY_LOG_LINES: u32 = 60;
const HCI_OP_SET_EVENT_MASK: u16 = 0x0C01;
const HCI_OP_LE_SET_EVENT_MASK: u16 = 0x2001;
const HCI_OP_LE_CREATE_CONN_CANCEL: u16 = 0x200E;
const HCI_OP_DISCONNECT: u16 = 0x0406;

const HCI_EVT_DISCONN_COMPLETE: u8 = 0x05;
const HCI_EVT_CMD_COMPLETE: u8 = 0x0E;
const HCI_EVT_LE_META: u8 = 0x3E;
const HCI_LE_SUB_CONN_COMPLETE: u8 = 0x01;
const HCI_LE_SUB_ADV_REPORT: u8 = 0x02;
const HCI_LE_SUB_ENHANCED_CONN_COMPLETE: u8 = 0x0A;
const HCI_LE_SUB_ENHANCED_CONN_COMPLETE_V2: u8 = 0x29;

const ATT_OP_ERROR_RSP: u8 = 0x01;
const ATT_OP_FIND_INFO_REQ: u8 = 0x04;
const ATT_OP_FIND_INFO_RSP: u8 = 0x05;
const ATT_OP_READ_BY_TYPE_RSP: u8 = 0x09;
const ATT_OP_READ_RSP: u8 = 0x0B;
const ATT_OP_READ_BLOB_REQ: u8 = 0x0C;
const ATT_OP_READ_BLOB_RSP: u8 = 0x0D;
const ATT_OP_READ_BY_GROUP_TYPE_RSP: u8 = 0x11;
const ATT_OP_WRITE_RSP: u8 = 0x13;

// ATV Voice 128-bit UUID bytes in little-endian wire order (ab5e0001..0004-5a21-4f05-bc7d-af01f617b664)
const ATV_SVC_LE: [u8; 16] = [
    0x64, 0xb6, 0x17, 0xf6, 0x01, 0xaf, 0x7d, 0xbc, 0x05, 0x4f, 0x21, 0x5a, 0x01, 0x00, 0x5e, 0xab,
];
const ATV_TX_LE: [u8; 16] = [
    0x64, 0xb6, 0x17, 0xf6, 0x01, 0xaf, 0x7d, 0xbc, 0x05, 0x4f, 0x21, 0x5a, 0x02, 0x00, 0x5e, 0xab,
];
const ATV_RX_LE: [u8; 16] = [
    0x64, 0xb6, 0x17, 0xf6, 0x01, 0xaf, 0x7d, 0xbc, 0x05, 0x4f, 0x21, 0x5a, 0x03, 0x00, 0x5e, 0xab,
];
const ATV_CTL_LE: [u8; 16] = [
    0x64, 0xb6, 0x17, 0xf6, 0x01, 0xaf, 0x7d, 0xbc, 0x05, 0x4f, 0x21, 0x5a, 0x04, 0x00, 0x5e, 0xab,
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BleDiscoveredPeer {
    pub address: String,
    pub address_type: String,
    pub name: String,
    pub rssi: i8,
    pub has_hid_uuid: bool,
    pub appearance: Option<u16>,
    /// 2 = sure remote, 1 = maybe remote, 0 = other BLE advertiser
    pub score: u8,
}

/// Score an advertiser from AD structures (matches 0.3.2 `ble_dongle_reader.py`).
pub fn score_ble_advertiser(name: &str, has_hid_uuid: bool, appearance: Option<u16>) -> u8 {
    let remote_app = appearance.is_some_and(|a| matches!(a, 0x0180 | 0x03C0 | 0x03C1 | 0x03C2 | 0x03C4));
    let lower = name.to_ascii_lowercase();
    let strong_name = ["remote", "voice", "fiber"].iter().any(|h| lower.contains(h));
    let weak_name = ["ble", "rc", "tv", "box", "air", "hid"].iter().any(|h| lower.contains(h));
    if has_hid_uuid || (remote_app && strong_name) {
        2
    } else if remote_app || strong_name || weak_name {
        1
    } else {
        0
    }
}

/// Parse BLE AD structures (Length, Type, Value...) into `(name, has_hid_0x1812, appearance)`.
pub fn parse_ad_structures(data: &[u8]) -> (String, bool, Option<u16>) {
    let mut name = String::new();
    let mut has_hid = false;
    let mut appearance = None;
    let mut idx = 0usize;
    while idx < data.len() {
        let len = usize::from(data[idx]);
        if len == 0 || idx + 1 + len > data.len() {
            break;
        }
        let ad_type = data[idx + 1];
        let val = &data[idx + 2..idx + 1 + len];
        match ad_type {
            0x08 | 0x09 => {
                if let Ok(s) = std::str::from_utf8(val) {
                    let trimmed = s.trim();
                    if !trimmed.is_empty() && (ad_type == 0x09 || name.is_empty()) {
                        name = trimmed.to_string();
                    }
                }
            }
            0x02 | 0x03 => {
                for chunk in val.chunks_exact(2) {
                    if u16::from_le_bytes([chunk[0], chunk[1]]) == 0x1812 {
                        has_hid = true;
                    }
                }
            }
            0x19 if val.len() >= 2 => {
                appearance = Some(u16::from_le_bytes([val[0], val[1]]));
            }
            _ => {}
        }
        idx += 1 + len;
    }
    (name, has_hid, appearance)
}

pub fn format_bd_addr_le(bytes: &[u8; 6]) -> String {
    format!(
        "{:02X}:{:02X}:{:02X}:{:02X}:{:02X}:{:02X}",
        bytes[5], bytes[4], bytes[3], bytes[2], bytes[1], bytes[0]
    )
}

pub fn parse_bd_addr_le(text: &str) -> Option<[u8; 6]> {
    let base = text.split('/').next()?.trim();
    let parts: Vec<&str> = base.split(':').collect();
    if parts.len() != 6 {
        return None;
    }
    let mut out = [0u8; 6];
    for i in 0..6 {
        out[5 - i] = u8::from_str_radix(parts[i], 16).ok()?;
    }
    Some(out)
}

const BLE_SOURCE_ID: &str = "ble:dongle";

/// Select which bonded BLE peer to auto-reconnect:
/// - When `preferred` is `Some(addr)`, strictly match ONLY that address (never silently fall back
///   to another bonded remote `A` when the user selected `B` which has not bonded yet!).
/// - When `preferred` is `None`, pick the most recently used bond.
pub fn select_auto_reconnect_target(
    preferred: Option<&str>,
    bonds: &BTreeMap<String, BleBondRecord>,
) -> Option<BleBondRecord> {
    if let Some(pref) = preferred.map(str::trim).filter(|s| !s.is_empty()) {
        return bonds.get(&pref.to_ascii_uppercase()).cloned();
    }
    bonds
        .values()
        .max_by(|a, b| {
            a.last_used_ms
                .cmp(&b.last_used_ms)
                .then_with(|| a.address.cmp(&b.address))
        })
        .cloned()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeConnComplete {
    pub status: u8,
    pub handle: u16,
    pub peer_addr_type: u8,
    pub peer_addr_le: [u8; 6],
}

/// Decode HCI LE Connection Complete (`0x01`), LE Enhanced Connection Complete (`0x0A`), or v2 (`0x29`).
pub fn parse_le_conn_complete(evt: &[u8]) -> Option<LeConnComplete> {
    if evt.len() < 14 || evt[0] != HCI_EVT_LE_META {
        return None;
    }
    let sub = evt[2];
    let min_len = match sub {
        HCI_LE_SUB_CONN_COMPLETE => 14,
        HCI_LE_SUB_ENHANCED_CONN_COMPLETE | HCI_LE_SUB_ENHANCED_CONN_COMPLETE_V2 => 26,
        _ => return None,
    };
    if evt.len() < min_len {
        return None;
    }
    let mut peer_addr_le = [0u8; 6];
    peer_addr_le.copy_from_slice(&evt[8..14]);
    Some(LeConnComplete {
        status: evt[3],
        handle: u16::from_le_bytes([evt[4], evt[5]]) & 0x0FFF,
        peer_addr_type: evt[7],
        peer_addr_le,
    })
}

/// USB Bluetooth HCI candidate descriptor including optional OS-verified physical removability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HciCandidateInfo {
    pub vid: u16,
    pub pid: u16,
    /// `Some(true)` = OS confirmed removable external port, `Some(false)` = fixed/built-in, `None` = unknown.
    pub removable: Option<bool>,
}

/// Select an external USB Bluetooth HCI dongle using OS physical removability and built-in radio
/// protection. Refuses to claim built-in or unverified controllers when removability is unknown.
pub fn select_external_hci_device(candidates: &[HciCandidateInfo]) -> Option<usize> {
    // 1. Prefer an OS-confirmed physically removable, non-integrated USB dongle.
    if let Some(idx) = candidates
        .iter()
        .position(|c| c.removable == Some(true) && !is_known_integrated_bt_device(c.vid, c.pid))
    {
        return Some(idx);
    }
    // 2. When OS removability is unavailable (`None`), ONLY select a known standalone external
    //    USB dongle (never grabbing an unknown unverified built-in radio even in multi-adapter hosts).
    candidates.iter().position(|c| {
        c.removable != Some(false)
            && !is_known_integrated_bt_device(c.vid, c.pid)
            && is_known_external_bt_dongle(c.vid, c.pid)
    })
}

/// Select the index of an external USB Bluetooth HCI dongle, NEVER selecting an integrated-only radio.
pub fn select_external_hci_index(candidates: &[(u16, u16)]) -> Option<usize> {
    let infos: Vec<HciCandidateInfo> = candidates
        .iter()
        .map(|&(vid, pid)| HciCandidateInfo {
            vid,
            pid,
            removable: None,
        })
        .collect();
    select_external_hci_device(&infos)
}

#[cfg(target_os = "linux")]
fn probe_usb_removable(info: &nusb::DeviceInfo) -> Option<bool> {
    let raw = std::fs::read_to_string(info.sysfs_path().join("removable")).ok()?;
    match raw.trim() {
        "removable" => Some(true),
        "fixed" => Some(false),
        _ => None,
    }
}

#[cfg(not(target_os = "linux"))]
fn probe_usb_removable(_info: &nusb::DeviceInfo) -> Option<bool> {
    None
}

fn no_dongle_message() -> &'static str {
    if cfg!(target_os = "windows") {
        "未检测到可用的外接 USB 蓝牙棒（请确认已插入并已切至 WinUSB / 可访问）"
    } else {
        "未检测到可用的外接 USB 蓝牙棒（请确认已插入）"
    }
}

fn claim_failure_message(iface_num: u8, err: &nusb::Error) -> String {
    if cfg!(target_os = "windows") {
        format!(
            "蓝牙棒 HCI 接口 #{iface_num} 被系统占用，请先在设置里为外接蓝牙棒切至 WinUSB ({err})"
        )
    } else if cfg!(target_os = "macos") {
        format!(
            "蓝牙棒暂时打不开：系统没有放出它的蓝牙通信接口 #{iface_num}（{err}）。请拔下蓝牙棒重新插入后再点「扫描」"
        )
    } else {
        format!("蓝牙棒暂时打不开：蓝牙通信接口 #{iface_num} 已被系统蓝牙驱动占用（{err}）")
    }
}

/// Claim the HCI interface. Right after [`select_macos_dongle_configuration`] IOKit publishes the
/// interface nubs asynchronously, so `NotFound` is polled for up to 2 s; the configuration itself is
/// never re-selected here.
fn claim_hci_interface(
    device: &nusb::Device,
    iface_num: u8,
    just_configured: bool,
    cancel: &AtomicBool,
) -> Result<nusb::Interface, nusb::Error> {
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        match device.claim_interface(iface_num) {
            Err(e)
                if just_configured
                    && e.kind() == std::io::ErrorKind::NotFound
                    && Instant::now() < deadline
                    && !cancel.load(Ordering::Acquire) =>
            {
                thread::sleep(Duration::from_millis(100));
            }
            res => return res,
        }
    }
}

/// macOS: select the sole configuration of a driverless, unconfigured external dongle (see
/// [`crate::usb_transport::dongle_configuration_to_select`] for the guards). At most one attempt per
/// plug-in (IORegistry entry id), whether it succeeds or not; a replug starts a new instance.
#[cfg(target_os = "macos")]
fn select_macos_dongle_configuration(
    info: &nusb::DeviceInfo,
    device: &nusb::Device,
) -> Result<bool, String> {
    use crate::usb_transport::{UsbConfigSummary, dongle_configuration_to_select};
    use std::sync::{Mutex, OnceLock};
    static ATTEMPTED: OnceLock<Mutex<HashSet<u64>>> = OnceLock::new();

    let (vid, pid) = (info.vendor_id(), info.product_id());
    let configs: Vec<UsbConfigSummary> = device
        .configurations()
        .map(|c| UsbConfigSummary {
            value: c.configuration_value(),
            interface_classes: c
                .interface_alt_settings()
                .map(|a| (a.class(), a.subclass(), a.protocol()))
                .collect(),
        })
        .collect();
    // Only IOKit's interface nubs count: after the previous owner closed the device, the dongle
    // itself can still answer GET_CONFIGURATION = 1 while macOS has torn the interfaces down, and
    // claiming then fails with "interface not found" until the configuration is selected again.
    let configured = info.interfaces().next().is_some();
    let Some(value) = dongle_configuration_to_select(vid, pid, configured, &configs) else {
        return Ok(false);
    };
    let first_attempt = ATTEMPTED
        .get_or_init(|| Mutex::new(HashSet::new()))
        .lock()
        .map(|mut set| set.insert(info.registry_entry_id()))
        .unwrap_or(false);
    if !first_attempt {
        return Err(format!(
            "蓝牙棒暂时打不开：这次插入后启用 USB 蓝牙棒 ({vid:04X}:{pid:04X}) 没有成功，请拔下蓝牙棒重新插入后再点「扫描」"
        ));
    }
    device.set_configuration(value).map_err(|e| {
        format!(
            "蓝牙棒暂时打不开：系统未能启用 USB 蓝牙棒 ({vid:04X}:{pid:04X})（{e}）。请拔下蓝牙棒重新插入后再点「扫描」"
        )
    })?;
    Ok(true)
}

/// `0x1812` for 16-bit UUIDs, canonical `xxxxxxxx-xxxx-…` for 128-bit (wire order is little-endian).
fn uuid_text(uuid_le: &[u8]) -> String {
    match uuid_le.len() {
        2 => format!("0x{:04X}", u16::from_le_bytes([uuid_le[0], uuid_le[1]])),
        16 => {
            let h: String = uuid_le.iter().rev().map(|b| format!("{b:02x}")).collect();
            format!("{}-{}-{}-{}-{}", &h[0..8], &h[8..12], &h[12..16], &h[16..20], &h[20..32])
        }
        _ => hex_prefix(uuid_le, uuid_le.len()),
    }
}

fn ble_peer_source_id(address: &str) -> String {
    format!("ble:{}", address.to_ascii_uppercase())
}

enum CollectorCmd {
    Scan {
        duration_ms: u64,
        cancel: Arc<AtomicBool>,
        reply: Sender<Result<Vec<BleDiscoveredPeer>, String>>,
    },
    Connect {
        address: String,
        address_type: String,
        name: String,
        cancel: Arc<AtomicBool>,
        deadline: Instant,
        reply: Sender<Result<BleBondRecord, String>>,
    },
    Disconnect,
    SetPreferredAddress(Option<String>),
    SetToggleMode(bool),
    SetUseRemoteMic(bool),
    SetVoice(bool),
}

/// Lightweight cloneable command handle for `BleDongleCollector` that does NOT own the worker
/// `JoinHandle`, preventing self-join deadlocks when callbacks trigger voice commands (R6-09).
#[derive(Clone)]
pub struct BleVoiceHandle {
    cmd_tx: Sender<CollectorCmd>,
}

impl BleVoiceHandle {
    pub fn set_voice_active(&self, active: bool) {
        let _ = self.cmd_tx.send(CollectorCmd::SetVoice(active));
    }
}

/// Background USB Bluetooth HCI dongle supervisor wired into the desktop runtime.
pub struct BleDongleCollector {
    stop: Arc<AtomicBool>,
    cmd_tx: Sender<CollectorCmd>,
    worker: Option<JoinHandle<()>>,
}

impl BleDongleCollector {
    pub fn spawn<F>(config_dir: PathBuf, on_event: F) -> Self
    where
        F: Fn(SourceEvent) + Send + Sync + 'static,
    {
        Self::spawn_with_source(config_dir, move |_, ev| on_event(ev))
    }

    pub fn spawn_with_source<F>(config_dir: PathBuf, on_event: F) -> Self
    where
        F: Fn(&str, SourceEvent) + Send + Sync + 'static,
    {
        let stop = Arc::new(AtomicBool::new(false));
        let (cmd_tx, cmd_rx) = mpsc::channel::<CollectorCmd>();
        let stop_bg = Arc::clone(&stop);
        let cb = Arc::new(on_event);
        let worker = thread::Builder::new()
            .name("remotehub-ble-dongle".to_string())
            .spawn(move || run_ble_supervisor(config_dir, stop_bg, cmd_rx, cb))
            .ok();
        Self {
            stop,
            cmd_tx,
            worker,
        }
    }

    pub fn scan_peers(&self, duration_ms: u64) -> Result<Vec<BleDiscoveredPeer>, String> {
        let clamped = duration_ms.clamp(1500, 12_000);
        let cancel = Arc::new(AtomicBool::new(false));
        let (tx, rx) = mpsc::channel();
        self.cmd_tx
            .send(CollectorCmd::Scan {
                duration_ms: clamped,
                cancel: Arc::clone(&cancel),
                reply: tx,
            })
            .map_err(|_| "蓝牙棒后台服务未运行".to_string())?;
        match rx.recv_timeout(Duration::from_millis(clamped + 4000)) {
            Ok(res) => res,
            Err(_) => {
                cancel.store(true, Ordering::SeqCst);
                Err("蓝牙棒扫描超时，请确认已插入可用的 USB 蓝牙棒".to_string())
            }
        }
    }

    pub fn connect_peer(
        &self,
        address: String,
        address_type: String,
        name: String,
    ) -> Result<BleBondRecord, String> {
        let cancel = Arc::new(AtomicBool::new(false));
        let deadline = Instant::now() + Duration::from_secs(18);
        let (tx, rx) = mpsc::channel();
        self.cmd_tx
            .send(CollectorCmd::Connect {
                address,
                address_type,
                name,
                cancel: Arc::clone(&cancel),
                deadline,
                reply: tx,
            })
            .map_err(|_| "蓝牙棒后台服务未运行".to_string())?;
        match rx.recv_timeout(Duration::from_secs(18)) {
            Ok(res) => res,
            Err(_) => {
                cancel.store(true, Ordering::SeqCst);
                Err("连接 BLE 遥控器超时，请按一下遥控器唤醒后重试".to_string())
            }
        }
    }

    pub fn disconnect(&self) {
        let _ = self.cmd_tx.send(CollectorCmd::Disconnect);
    }

    pub fn set_preferred_address(&self, address: Option<String>) {
        let _ = self.cmd_tx.send(CollectorCmd::SetPreferredAddress(address));
    }

    pub fn set_toggle_mode(&self, toggle: bool) {
        let _ = self.cmd_tx.send(CollectorCmd::SetToggleMode(toggle));
    }

    pub fn set_use_remote_mic(&self, enabled: bool) {
        let _ = self.cmd_tx.send(CollectorCmd::SetUseRemoteMic(enabled));
    }

    pub fn voice_handle(&self) -> BleVoiceHandle {
        BleVoiceHandle {
            cmd_tx: self.cmd_tx.clone(),
        }
    }

    pub fn set_voice_active(&self, active: bool) {
        let _ = self.cmd_tx.send(CollectorCmd::SetVoice(active));
    }

    pub fn stop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        let _ = self.cmd_tx.send(CollectorCmd::Disconnect);
        if let Some(h) = self.worker.take() {
            if h.thread().id() != thread::current().id() {
                let _ = h.join();
            }
        }
    }
}

impl Drop for BleDongleCollector {
    fn drop(&mut self) {
        self.stop();
    }
}

struct UsbHciLink {
    iface: nusb::Interface,
    iface_num: u8,
    cmd_recipient: Recipient,
    ep_evt: u8,
    ep_acl_in: u8,
    ep_acl_out: u8,
    evt_rx: Receiver<Vec<u8>>,
    acl_rx: Receiver<Vec<u8>>,
    link_stop: Arc<AtomicBool>,
    supervisor_stop: Arc<AtomicBool>,
    threads: Vec<JoinHandle<()>>,
    local_bd_addr: [u8; 6],
    diag: DiagLog,
    /// Negotiated ATT MTU for the active connection (starts at 23, raised on Exchange MTU).
    att_mtu: Arc<AtomicU16>,
    /// Set once a transfer to the dongle hangs: the link is dropped instead of retried, because
    /// every timed-out transfer is aborted by the USB controller, and repeating that against an
    /// unresponsive dongle drove a host controller into errors that ended in a kernel panic.
    wedged: AtomicBool,
}

/// Automatic reopen back-off after the dongle stopped answering (10 s, 30 s, 1, 2, then 5 min).
/// User actions (scan, connect) still try at once; a good reset clears it.
static DONGLE_BACKOFF: std::sync::Mutex<(u32, Option<Instant>)> = std::sync::Mutex::new((0, None));
const DONGLE_BACKOFF_STEPS_S: [u64; 5] = [10, 30, 60, 120, 300];
const DONGLE_NOT_ANSWERING: &str = "蓝牙棒没有响应，已暂停对它发送，稍后自动重试；也可以拔下蓝牙棒重新插入";

/// Seconds an automatic reopen still has to wait, if any.
fn dongle_backoff_remaining() -> Option<u64> {
    let st = DONGLE_BACKOFF.lock().ok()?;
    let until = st.1?;
    let now = Instant::now();
    (now < until).then(|| until.duration_since(now).as_secs().max(1))
}

fn note_dongle_wedged() -> u64 {
    let Ok(mut st) = DONGLE_BACKOFF.lock() else {
        return 0;
    };
    let step = DONGLE_BACKOFF_STEPS_S[(st.0 as usize).min(DONGLE_BACKOFF_STEPS_S.len() - 1)];
    st.0 = st.0.saturating_add(1);
    st.1 = Some(Instant::now() + Duration::from_secs(step));
    step
}

fn clear_dongle_backoff() {
    if let Ok(mut st) = DONGLE_BACKOFF.lock() {
        *st = (0, None);
    }
}

/// RAII guard guaranteeing any newly established BLE connection handle is disconnected on every
/// early-return/error/cancellation path until an `ActiveBleConn` takes ownership.
struct PendingConnGuard<'a> {
    link: &'a UsbHciLink,
    handle: Option<u16>,
}

impl<'a> PendingConnGuard<'a> {
    fn new(link: &'a UsbHciLink, handle: u16) -> Self {
        Self {
            link,
            handle: Some(handle),
        }
    }

    fn handle(&self) -> u16 {
        self.handle.unwrap_or(0)
    }

    fn disarm(&mut self) -> u16 {
        self.handle.take().unwrap_or(0)
    }
}

impl Drop for PendingConnGuard<'_> {
    fn drop(&mut self) {
        if let Some(h) = self.handle.take() {
            self.link.disconnect_handle(h);
        }
    }
}

impl UsbHciLink {
    fn is_stopped(&self) -> bool {
        self.link_stop.load(Ordering::Acquire) || self.supervisor_stop.load(Ordering::Acquire)
    }

    fn is_transport_dead(&self) -> bool {
        self.wedged.load(Ordering::Acquire)
            || matches!(self.evt_rx.try_recv(), Err(mpsc::TryRecvError::Disconnected))
            || matches!(self.acl_rx.try_recv(), Err(mpsc::TryRecvError::Disconnected))
    }

    /// A transfer did not complete. When it hung for a second or more while we were not
    /// stopping, the dongle is not answering: mark the link dead (callers drop it) and log once.
    fn note_stuck_transfer(&self, what: &str, started: Instant) {
        if self.is_stopped() || started.elapsed() < Duration::from_secs(1) {
            return;
        }
        if !self.wedged.swap(true, Ordering::AcqRel) {
            self.diag.line(&format!(
                "dongle not answering: {what} hung {} ms; link dropped instead of retried",
                started.elapsed().as_millis()
            ));
        }
    }

    fn open_external(
        config_dir: &Path,
        supervisor_stop: Arc<AtomicBool>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<Self, String> {
        if supervisor_stop.load(Ordering::Acquire)
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            return Err("蓝牙操作已取消".to_string());
        }
        let iter = nusb::list_devices().map_err(|e| format!("无法枚举 USB 蓝牙棒：{e}"))?;
        let mut candidates: Vec<nusb::DeviceInfo> = iter
            .filter(|info| crate::usb_transport::is_candidate_usb_bt_device(info, probe_usb_removable(info)))
            .collect();
        if candidates.is_empty() {
            return Err(no_dongle_message().to_string());
        }
        // Strictly enforce external-dongle policy: NEVER claim or reset a sole built-in radio!
        let infos: Vec<HciCandidateInfo> = candidates
            .iter()
            .map(|d| HciCandidateInfo {
                vid: d.vendor_id(),
                pid: d.product_id(),
                removable: probe_usb_removable(d),
            })
            .collect();
        let Some(ext_idx) = select_external_hci_device(&infos) else {
            return Err("仅检测到内置或无法确认外接属性的蓝牙控制器，为保护系统蓝牙已拒绝接管；请插入外接 USB 蓝牙棒".to_string());
        };
        let info = candidates.remove(ext_idx);
        let vid = info.vendor_id();
        let pid = info.product_id();
        let dev_class = info.class();
        let hinted_hci_iface = info
            .interfaces()
            .find(|i| is_usb_bluetooth_hci(i.class(), i.subclass(), i.protocol()))
            .map(|i| i.interface_number());
        let device = info
            .open()
            .map_err(|e| format!("无法打开 USB 蓝牙棒 ({vid:04X}:{pid:04X})：{e}"))?;
        #[cfg(target_os = "macos")]
        let just_configured = select_macos_dongle_configuration(&info, &device)?;
        #[cfg(not(target_os = "macos"))]
        let just_configured = false;
        // Inspect the active configuration descriptor to locate the exact HCI interface (E0/01/01)
        // on composite adapters even when OS enumeration omitted child interface summaries (R6-18).
        let (hci_iface_num, is_composite_non_bt) = if let Ok(cfg) = device.active_configuration() {
            let mut found_hci: Option<u8> = None;
            let mut iface_count = 0usize;
            for grp in cfg.interfaces() {
                iface_count += 1;
                if found_hci.is_none()
                    && grp.alt_settings().any(|alt| {
                        is_usb_bluetooth_hci(alt.class(), alt.subclass(), alt.protocol())
                    })
                {
                    found_hci = Some(grp.interface_number());
                }
            }
            let num = match found_hci.or(hinted_hci_iface) {
                Some(n) => n,
                None if is_usb_bluetooth_hci(dev_class, info.subclass(), info.protocol()) => 0,
                None => {
                    return Err(format!(
                        "USB 设备 ({vid:04X}:{pid:04X}) 活动配置中未找到蓝牙 HCI 接口 (E0/01/01)"
                    ));
                }
            };
            let composite = !is_usb_bluetooth_hci(dev_class, info.subclass(), info.protocol())
                && (num > 0 || iface_count > 1);
            (num, composite)
        } else {
            let num = hinted_hci_iface.unwrap_or(0);
            let composite =
                !is_usb_bluetooth_hci(dev_class, info.subclass(), info.protocol()) && num > 0;
            (num, composite)
        };
        let cmd_recipient = if is_composite_non_bt {
            Recipient::Interface
        } else {
            Recipient::Device
        };
        let diag = DiagLog::new(config_dir);
        let iface = claim_hci_interface(&device, hci_iface_num, just_configured, cancel)
            .map_err(|e| {
                let msg = claim_failure_message(hci_iface_num, &e);
                diag.line(&format!("dongle {vid:04X}:{pid:04X} claim failed: {msg}"));
                msg
            })?;
        diag.line(&format!(
            "dongle {vid:04X}:{pid:04X} claimed iface #{hci_iface_num} (configuration selected now: {just_configured})"
        ));

        let mut ep_evt: Option<u8> = None;
        let mut ep_acl_in: Option<u8> = None;
        let mut ep_acl_out: Option<u8> = None;
        for alt in iface.descriptors() {
            if alt.alternate_setting() != 0 {
                continue;
            }
            for ep in alt.endpoints() {
                match (ep.direction(), ep.transfer_type()) {
                    (Direction::In, EndpointType::Interrupt) => ep_evt.get_or_insert(ep.address()),
                    (Direction::In, EndpointType::Bulk) => ep_acl_in.get_or_insert(ep.address()),
                    (Direction::Out, EndpointType::Bulk) => ep_acl_out.get_or_insert(ep.address()),
                    _ => continue,
                };
            }
        }
        let (Some(ep_evt), Some(ep_acl_in), Some(ep_acl_out)) = (ep_evt, ep_acl_in, ep_acl_out)
        else {
            return Err(format!(
                "USB 蓝牙棒 ({vid:04X}:{pid:04X}) 接口 #{hci_iface_num} 缺少必需的 HCI 事件/ACL 端点"
            ));
        };

        let link_stop = Arc::new(AtomicBool::new(false));
        let (evt_tx, evt_rx) = mpsc::sync_channel::<Vec<u8>>(128);
        let (acl_tx, acl_rx) = mpsc::sync_channel::<Vec<u8>>(256);
        let mut threads = Vec::new();

        {
            let i_evt = iface.clone();
            let s = Arc::clone(&link_stop);
            let evt_diag = diag.clone();
            if let Ok(h) = thread::Builder::new()
                .name("remotehub-hci-evt".into())
                .spawn(move || {
                    static NEVER: AtomicBool = AtomicBool::new(false);
                    // Stay alive until `link_stop` (set in `UsbHciLink::drop` AFTER teardown/cancel)
                    // so shutdown LE_Create_Connection_Cancel & LE_Set_Scan_Enable(0) receive events (R6-10)!
                    while !s.load(Ordering::Acquire) {
                        let Some(comp) = block_on_cancellable_pair(
                            i_evt.interrupt_in(ep_evt, RequestBuffer::new(260)),
                            &s,
                            &NEVER,
                            None,
                        ) else {
                            break;
                        };
                        match comp.into_result() {
                            Ok(buf) if !buf.is_empty() => {
                                // The controller waits for the host on an LL parameter request.
                                if let Some(cmd) = remote_conn_param_reply(&buf) {
                                    let sent = reply_hci_cmd(&i_evt, cmd_recipient, hci_iface_num, &cmd, &s);
                                    evt_diag.line(&format!(
                                        "peer LL conn param request {} answered (sent={sent})",
                                        hex_prefix(&buf[3..buf.len().min(13)], 10)
                                    ));
                                }
                                let _ = evt_tx.try_send(buf);
                            }
                            Ok(_) => {}
                            Err(_) => break,
                        }
                    }
                })
            {
                threads.push(h);
            }
        }
        let att_mtu = Arc::new(AtomicU16::new(23));
        {
            let i_acl = iface.clone();
            let s = Arc::clone(&link_stop);
            let acl_diag = diag.clone();
            let acl_mtu = Arc::clone(&att_mtu);
            if let Ok(h) = thread::Builder::new()
                .name("remotehub-hci-acl".into())
                .spawn(move || {
                    static NEVER: AtomicBool = AtomicBool::new(false);
                    let mut reassembler = AclReassembler::new();
                    let mut anomalies = 0u32;
                    while !s.load(Ordering::Acquire) {
                        let Some(comp) = block_on_cancellable_pair(
                            i_acl.bulk_in(ep_acl_in, RequestBuffer::new(512)),
                            &s,
                            &NEVER,
                            None,
                        ) else {
                            break;
                        };
                        match comp.into_result() {
                            Ok(buf) if !buf.is_empty() => {
                                let (pdus, notes) = reassembler.push(&buf);
                                for note in notes {
                                    anomalies += 1;
                                    if anomalies <= ACL_ANOMALY_LOG_LINES {
                                        acl_diag.line(&note);
                                    } else if anomalies.is_power_of_two() {
                                        acl_diag.line(&format!("acl anomalies so far: {anomalies}"));
                                    }
                                }
                                for pdu in pdus {
                                    answer_peer_acl(
                                        &pdu,
                                        &PeerReplyPath {
                                            iface: &i_acl,
                                            ep_acl_out,
                                            cmd_recipient,
                                            iface_num: hci_iface_num,
                                            stop: &s,
                                            diag: &acl_diag,
                                            att_mtu: &acl_mtu,
                                        },
                                    );
                                    let _ = acl_tx.try_send(pdu);
                                }
                            }
                            Ok(_) => {}
                            Err(_) => break,
                        }
                    }
                })
            {
                threads.push(h);
            }
        }

        let mut link = Self {
            iface,
            iface_num: hci_iface_num,
            cmd_recipient,
            ep_evt,
            ep_acl_in,
            ep_acl_out,
            evt_rx,
            acl_rx,
            link_stop,
            supervisor_stop,
            threads,
            local_bd_addr: [0u8; 6],
            diag,
            att_mtu,
            wedged: AtomicBool::new(false),
        };
        let _ = (link.ep_evt, link.ep_acl_in);
        link.initialize(vid, pid, config_dir, cancel, outer_deadline)?;
        Ok(link)
    }

    fn send_cmd_shutdown_safe(&self, cmd: &[u8]) -> Result<(), String> {
        static NEVER_STOP: AtomicBool = AtomicBool::new(false);
        let Some(comp) = block_on_cancellable_pair(
            self.iface.control_out(ControlOut {
                control_type: ControlType::Class,
                recipient: self.cmd_recipient,
                request: 0x00,
                value: 0x0000,
                index: u16::from(self.iface_num),
                data: cmd,
            }),
            &self.link_stop,
            &NEVER_STOP,
            Some(Instant::now() + Duration::from_millis(300)),
        ) else {
            return Err("HCI 断连命令发送超时".to_string());
        };
        comp.into_result()
            .map_err(|e| format!("HCI 断连命令发送失败：{e}"))?;
        Ok(())
    }

    /// Shutdown/cancel-safe HCI command-complete exchange (R6-10): ignores `supervisor_stop` and
    /// user `cancel` flags (bounded only by `timeout_ms` + `link_stop`) so scan-disable and
    /// `LE_Create_Connection_Cancel` reliably complete & drain side events even during shutdown!
    fn cmd_complete_shutdown_collecting(
        &self,
        opcode: u16,
        params: &[u8],
        timeout_ms: u64,
    ) -> (Result<Vec<u8>, String>, Vec<Vec<u8>>) {
        let mut side_events = Vec::new();
        let framed_pkt = encode_hci_command(opcode, params);
        if let Err(e) = self.send_cmd_shutdown_safe(&framed_pkt) {
            return (Err(e), side_events);
        }
        let deadline = Instant::now() + Duration::from_millis(timeout_ms);
        while Instant::now() < deadline && !self.link_stop.load(Ordering::Acquire) {
            let rem = deadline.saturating_duration_since(Instant::now());
            match self.evt_rx.recv_timeout(rem.min(Duration::from_millis(50))) {
                Ok(evt) if evt.len() >= 6 && evt[0] == HCI_EVT_CMD_COMPLETE => {
                    let op = u16::from_le_bytes([evt[3], evt[4]]);
                    if op == opcode {
                        return (Ok(evt[5..].to_vec()), side_events);
                    }
                    side_events.push(evt);
                }
                Ok(evt) => side_events.push(evt),
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return (Err("蓝牙棒连接已断开".to_string()), side_events);
                }
            }
        }
        (Err(format!("HCI 关闭命令 0x{opcode:04X} 超时")), side_events)
    }

    fn send_cmd_bounded(
        &self,
        cmd: &[u8],
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let local_deadline = Instant::now() + Duration::from_secs(2);
        let deadline = outer_deadline
            .map(|d| d.min(local_deadline))
            .unwrap_or(local_deadline);
        if self.is_stopped() || cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
            return Err("HCI 命令发送已取消或超时".to_string());
        }
        if self.wedged.load(Ordering::Acquire) {
            return Err(DONGLE_NOT_ANSWERING.to_string());
        }
        let started = Instant::now();
        let Some(comp) = block_on_cancellable_triple(
            self.iface.control_out(ControlOut {
                control_type: ControlType::Class,
                recipient: self.cmd_recipient,
                request: 0x00,
                value: 0x0000,
                index: u16::from(self.iface_num),
                data: cmd,
            }),
            &self.link_stop,
            &self.supervisor_stop,
            cancel,
            Some(deadline),
        ) else {
            let opcode = cmd.get(..2).map_or(0, |b| u16::from_le_bytes([b[0], b[1]]));
            self.note_stuck_transfer(&format!("HCI command 0x{opcode:04X}"), started);
            return Err("HCI 命令发送超时或已停止".to_string());
        };
        comp.into_result()
            .map_err(|e| format!("HCI 命令发送失败：{e}"))?;
        Ok(())
    }

    fn send_cmd(&self, cmd: &[u8]) -> Result<(), String> {
        static NEVER_CANCEL: AtomicBool = AtomicBool::new(false);
        self.send_cmd_bounded(cmd, &NEVER_CANCEL, None)
    }

    fn send_framed_cmd_complete_collecting_bounded(
        &self,
        framed_pkt: &[u8],
        timeout_ms: u64,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> (Result<Vec<u8>, String>, Vec<Vec<u8>>) {
        let mut side_events = Vec::new();
        if framed_pkt.len() < 3 {
            return (Err("HCI 命令帧长度不足".to_string()), side_events);
        }
        let opcode = u16::from_le_bytes([framed_pkt[0], framed_pkt[1]]);
        let local_deadline = Instant::now() + Duration::from_millis(timeout_ms);
        let deadline = outer_deadline
            .map(|d| d.min(local_deadline))
            .unwrap_or(local_deadline);
        if let Err(e) = self.send_cmd_bounded(framed_pkt, cancel, Some(deadline)) {
            return (Err(e), side_events);
        }
        while Instant::now() < deadline {
            if self.is_stopped() || cancel.load(Ordering::Acquire) {
                return (Err("蓝牙操作已取消".to_string()), side_events);
            }
            let rem = deadline.saturating_duration_since(Instant::now());
            match self.evt_rx.recv_timeout(rem.min(Duration::from_millis(60))) {
                Ok(evt) if evt.len() >= 6 && evt[0] == HCI_EVT_CMD_COMPLETE => {
                    let op = u16::from_le_bytes([evt[3], evt[4]]);
                    if op == opcode {
                        return (Ok(evt[5..].to_vec()), side_events);
                    }
                    side_events.push(evt);
                }
                Ok(evt) => {
                    side_events.push(evt);
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return (Err("蓝牙棒连接已断开".to_string()), side_events);
                }
            }
        }
        (Err(format!("HCI 命令 0x{opcode:04X} 超时")), side_events)
    }

    fn send_framed_cmd_complete_bounded(
        &self,
        framed_pkt: &[u8],
        timeout_ms: u64,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<Vec<u8>, String> {
        self.send_framed_cmd_complete_collecting_bounded(
            framed_pkt,
            timeout_ms,
            cancel,
            outer_deadline,
        )
        .0
    }

    fn cmd_complete_bounded(
        &self,
        opcode: u16,
        params: &[u8],
        timeout_ms: u64,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<Vec<u8>, String> {
        let pkt = encode_hci_command(opcode, params);
        self.send_framed_cmd_complete_bounded(&pkt, timeout_ms, cancel, outer_deadline)
    }

    fn cmd_complete(&self, opcode: u16, params: &[u8], timeout_ms: u64) -> Result<Vec<u8>, String> {
        static NEVER_CANCEL: AtomicBool = AtomicBool::new(false);
        self.cmd_complete_bounded(opcode, params, timeout_ms, &NEVER_CANCEL, None)
    }

    fn initialize(
        &mut self,
        vid: u16,
        pid: u16,
        config_dir: &Path,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let reset_resp =
            self.cmd_complete_bounded(HCI_OP_RESET, &[], 1500, cancel, outer_deadline)?;
        if reset_resp.first().copied().unwrap_or(0xFF) != 0x00 {
            return Err(format!(
                "蓝牙棒 HCI Reset 失败 (status=0x{:02X})",
                reset_resp.first().copied().unwrap_or(0xFF)
            ));
        }
        // The dongle answers again: automatic reopens no longer need to back off.
        clear_dongle_backoff();
        if is_rtk_usb_dongle(vid, pid) {
            let lmp_subversion = self
                .cmd_complete_bounded(HCI_OP_READ_LOCAL_VERSION, &[], 800, cancel, outer_deadline)
                .ok()
                .and_then(|raw| parse_local_version_resp(&raw).ok())
                .map(|v| v.lmp_subversion)
                .unwrap_or(0);
            let rom_version = self
                .cmd_complete_bounded(HCI_OP_RTK_READ_ROM_VERSION, &[], 600, cancel, outer_deadline)
                .ok()
                .and_then(|raw| parse_rtk_rom_version(&raw));

            // Stage 0BDA:* DriverStore firmware into local cache on Windows (read-only copy).
            let fw_dir = config_dir.join("firmware");
            #[cfg(target_os = "windows")]
            {
                let driverstore = Path::new(r"C:\Windows\System32\DriverStore\FileRepository");
                let mut dirs = vec![driverstore.to_path_buf()];
                if let Ok(rd) = std::fs::read_dir(driverstore) {
                    for ent in rd.flatten() {
                        let p = ent.path();
                        if p.is_dir() {
                            dirs.push(p);
                        }
                    }
                }
                let _ = stage_driverstore_firmware(&dirs, &fw_dir);
            }
            if self.is_stopped()
                || cancel.load(Ordering::Acquire)
                || outer_deadline.is_some_and(|d| Instant::now() >= d)
            {
                return Err("蓝牙操作已取消".to_string());
            }
            let fw_source = if load_rtk_firmware_for_chip(&fw_dir, lmp_subversion, rom_version, pid).is_ok() {
                "local"
            } else {
                "bundled"
            };
            match load_rtk_firmware_or_bundled(&fw_dir, lmp_subversion, rom_version, pid) {
                Ok((fw_patch, cfg_opt)) => {
                    self.diag.line(&format!(
                        "dongle firmware: lmp=0x{lmp_subversion:04X} rom={rom_version:?} source={fw_source} patch={}B config={}B",
                        fw_patch.len(),
                        cfg_opt.as_ref().map_or(0, Vec::len)
                    ));
                    let mut combined = fw_patch;
                    if let Some(cfg) = cfg_opt {
                        combined.extend_from_slice(&cfg);
                    }
                    download_rtk_firmware_with(&combined, |framed| {
                        self.send_framed_cmd_complete_bounded(framed, 800, cancel, outer_deadline)
                    })?;
                    let post_reset = self.cmd_complete_bounded(
                        HCI_OP_RESET,
                        &[],
                        1500,
                        cancel,
                        outer_deadline,
                    )?;
                    if post_reset.first().copied().unwrap_or(0xFF) != 0x00 {
                        return Err(format!(
                            "蓝牙适配器 ({vid:04X}:{pid:04X}) 固件下载后 Reset 失败 (status=0x{:02X})",
                            post_reset.first().copied().unwrap_or(0xFF)
                        ));
                    }
                }
                Err(crate::rtk_firmware::RtkFirmwareError::MissingFirmware { chip }) => {
                    // Only permit proceeding without firmware download if controller already responds
                    // with a non-zero BD_ADDR (warm / already-initialized dongle).
                    let already_ready = self
                        .cmd_complete_bounded(HCI_OP_READ_BD_ADDR, &[], 600, cancel, outer_deadline)
                        .ok()
                        .is_some_and(|bd| bd.len() >= 7 && bd[0] == 0x00 && bd[1..7].iter().any(|&b| b != 0));
                    if !already_ready {
                        return Err(format!(
                            "USB 蓝牙棒 ({vid:04X}:{pid:04X} / {chip}) 尚未初始化且缺少本地固件文件，请先安装或缓存对应驱动固件"
                        ));
                    }
                }
                Err(err) => {
                    return Err(format!("USB 蓝牙棒 ({vid:04X}:{pid:04X}) 固件匹配失败：{err}"));
                }
            }
        }
        if let Ok(bd) = self.cmd_complete_bounded(HCI_OP_READ_BD_ADDR, &[], 800, cancel, outer_deadline) {
            if bd.len() >= 7 && bd[0] == 0x00 {
                self.local_bd_addr.copy_from_slice(&bd[1..7]);
                self.diag.line(&format!(
                    "dongle bd_addr={}",
                    format_bd_addr_le(&self.local_bd_addr)
                ));
            }
        }
        // Enable standard + LE Meta events (bit 61)
        let _ = self.cmd_complete_bounded(
            HCI_OP_SET_EVENT_MASK,
            &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F],
            800,
            cancel,
            outer_deadline,
        );
        let _ = self.cmd_complete_bounded(
            HCI_OP_LE_SET_EVENT_MASK,
            &[0xFF, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
            800,
            cancel,
            outer_deadline,
        );
        if self.is_stopped()
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            return Err("蓝牙操作已取消".to_string());
        }
        Ok(())
    }

    fn generate_mrand(&self) -> Result<[u8; 16], String> {
        let mut out = [0u8; 16];
        for chunk in 0..2 {
            let mut got_hci = false;
            if let Ok(resp) = self.cmd_complete(HCI_OP_LE_RAND, &[], 500) {
                if resp.len() >= 9 && resp[0] == 0x00 {
                    out[chunk * 8..(chunk + 1) * 8].copy_from_slice(&resp[1..9]);
                    got_hci = true;
                }
            }
            if !got_hci {
                // Use OS cryptographic CSPRNG for any half the controller failed to supply; NEVER use clock!
                getrandom::fill(&mut out[chunk * 8..(chunk + 1) * 8])
                    .map_err(|e| format!("无法获取加密随机数以完成 BLE 配对：{e}"))?;
            }
        }
        Ok(out)
    }

    fn send_l2cap_bounded(
        &self,
        conn_handle: u16,
        cid: u16,
        pdu: &[u8],
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let local_deadline = Instant::now() + Duration::from_secs(2);
        let deadline = outer_deadline
            .map(|d| d.min(local_deadline))
            .unwrap_or(local_deadline);
        if self.is_stopped() || cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
            return Err("L2CAP 发送已取消或超时".to_string());
        }
        if self.wedged.load(Ordering::Acquire) {
            return Err(DONGLE_NOT_ANSWERING.to_string());
        }
        let l2cap_len = pdu.len() as u16;
        let acl_len = (4 + pdu.len()) as u16;
        let mut frame = Vec::with_capacity(8 + pdu.len());
        frame.extend_from_slice(&(conn_handle & 0x0FFF).to_le_bytes());
        frame.extend_from_slice(&acl_len.to_le_bytes());
        frame.extend_from_slice(&l2cap_len.to_le_bytes());
        frame.extend_from_slice(&cid.to_le_bytes());
        frame.extend_from_slice(pdu);
        let started = Instant::now();
        let Some(comp) = block_on_cancellable_triple(
            self.iface.bulk_out(self.ep_acl_out, frame),
            &self.link_stop,
            &self.supervisor_stop,
            cancel,
            Some(deadline),
        ) else {
            self.note_stuck_transfer("ACL send", started);
            return Err("L2CAP 发送超时或已停止".to_string());
        };
        comp.into_result()
            .map_err(|e| format!("L2CAP 发送失败：{e}"))?;
        Ok(())
    }

    fn send_l2cap(&self, conn_handle: u16, cid: u16, pdu: &[u8]) -> Result<(), String> {
        static NEVER_CANCEL: AtomicBool = AtomicBool::new(false);
        self.send_l2cap_bounded(conn_handle, cid, pdu, &NEVER_CANCEL, None)
    }

    fn send_att_bounded(
        &self,
        conn_handle: u16,
        pdu: &[u8],
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        self.send_l2cap_bounded(conn_handle, L2CAP_CID_ATT, pdu, cancel, outer_deadline)
    }

    fn send_att(&self, conn_handle: u16, pdu: &[u8]) -> Result<(), String> {
        self.send_l2cap(conn_handle, L2CAP_CID_ATT, pdu)
    }

    #[allow(clippy::too_many_arguments)]
    fn start_and_await_encryption(
        &self,
        conn_handle: u16,
        rand_bytes: &[u8; 8],
        ediv: u16,
        key: &[u8; 16],
        timeout_ms: u64,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        if self.is_stopped()
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            return Err("连接请求已超时取消".to_string());
        }
        let cmd = encode_le_start_encryption(conn_handle, rand_bytes, ediv, key);
        self.send_cmd_bounded(&cmd, cancel, outer_deadline)?;
        let local_deadline = Instant::now() + Duration::from_millis(timeout_ms);
        let deadline = outer_deadline
            .map(|d| d.min(local_deadline))
            .unwrap_or(local_deadline);
        while Instant::now() < deadline {
            if self.is_stopped() || cancel.load(Ordering::Acquire) {
                return Err("连接请求已超时取消".to_string());
            }
            let rem = deadline.saturating_duration_since(Instant::now());
            match self.evt_rx.recv_timeout(rem.min(Duration::from_millis(60))) {
                Ok(evt) if evt.len() >= 6 && evt[0] == 0x0F => {
                    // HCI Command Status: check if controller rejected LE_Start_Encryption immediately.
                    let status = evt[2];
                    let op = u16::from_le_bytes([evt[4], evt[5]]);
                    if op == crate::hci_proto::HCI_OP_LE_START_ENCRYPTION && status != 0x00 {
                        self.diag.line(&format!(
                            "enc cmd_status h=0x{:04X} status=0x{status:02X}",
                            conn_handle & 0x0FFF
                        ));
                        return Err(format!(
                            "BLE 链路加密命令被拒绝 (status=0x{status:02X})"
                        ));
                    }
                }
                Ok(evt) if evt.len() >= 6 && evt[0] == HCI_EVT_ENCRYPTION_CHANGE => {
                    let status = evt[2];
                    let h = u16::from_le_bytes([evt[3], evt[4]]) & 0x0FFF;
                    let enabled = evt[5];
                    if h == (conn_handle & 0x0FFF) {
                        if status == 0x00 && enabled != 0x00 {
                            return Ok(());
                        }
                        self.diag.line(&format!(
                            "enc change h=0x{h:04X} status=0x{status:02X} enabled={enabled}"
                        ));
                        return Err(format!(
                            "BLE 链路加密失败 (status=0x{status:02X}, enabled={enabled})"
                        ));
                    }
                }
                Ok(evt) if evt.len() >= 5 && evt[0] == HCI_EVT_DISCONN_COMPLETE => {
                    let h = u16::from_le_bytes([evt[3], evt[4]]) & 0x0FFF;
                    if h == (conn_handle & 0x0FFF) {
                        let reason = evt.get(5).copied().unwrap_or(0xFF);
                        self.diag.line(&format!(
                            "enc disconnect h=0x{h:04X} reason=0x{reason:02X}"
                        ));
                        return Err(ENCRYPTION_LINK_LOST.to_string());
                    }
                }
                Ok(_) => {}
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return Err("蓝牙棒连接已断开".to_string());
                }
            }
        }
        Err(ENCRYPTION_NO_ANSWER.to_string())
    }

    fn start_saved_encryption(
        &self,
        conn_handle: u16,
        bond: &BleBondRecord,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let Some(ltk) = hex_to_fixed::<16>(&bond.ltk_hex) else {
            return Ok(());
        };
        let rand_bytes = hex_to_fixed::<8>(&bond.rand_hex).unwrap_or([0u8; 8]);
        self.start_and_await_encryption(
            conn_handle,
            &rand_bytes,
            bond.ediv,
            &ltk,
            3000,
            cancel,
            outer_deadline,
        )
    }

    fn send_initiator_smp_keys(
        &self,
        conn_handle: u16,
        smp: &mut SmpJustWorksInitiator,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let pdus = smp.take_initiator_key_pdus();
        if pdus.is_empty() {
            return Ok(());
        }
        let (init_dist, resp_dist) = smp.negotiated_key_dist();
        self.diag.line(&format!(
            "smp tx init_keys count={} (init_dist=0x{init_dist:02X} resp_dist=0x{resp_dist:02X})",
            pdus.len()
        ));
        for pdu in pdus {
            self.send_l2cap_bounded(conn_handle, L2CAP_CID_SMP, &pdu, cancel, outer_deadline)?;
        }
        // Brief settle so the remote flushes its NVRAM bond record before GATT traffic begins.
        thread::sleep(Duration::from_millis(100));
        Ok(())
    }

    fn process_smp_pdu(
        &self,
        conn_handle: u16,
        pdu: &[u8],
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        if let Some(&op) = pdu.first() {
            match op {
                crate::hci_proto::SMP_OP_PAIRING_RSP => {
                    self.diag.line(&format!("smp rx pairing_rsp {}", hex_prefix(pdu, 7)));
                }
                crate::hci_proto::SMP_OP_PAIRING_FAILED => {
                    let reason = pdu.get(1).copied().unwrap_or(0xFF);
                    self.diag.line(&format!("smp rx pairing_failed reason=0x{reason:02X}"));
                }
                crate::hci_proto::SMP_OP_SECURITY_REQ => {
                    let auth = pdu.get(1).copied().unwrap_or(0);
                    self.diag.line(&format!("smp rx security_req auth=0x{auth:02X}"));
                }
                crate::hci_proto::SMP_OP_ENCRYPTION_INFO => {
                    self.diag.line("smp rx enc_info");
                }
                crate::hci_proto::SMP_OP_MASTER_IDENT => {
                    self.diag.line("smp rx master_ident");
                }
                crate::hci_proto::SMP_OP_IDENT_INFO => {
                    self.diag.line("smp rx ident_info");
                }
                crate::hci_proto::SMP_OP_IDENT_ADDR_INFO => {
                    let atype = pdu.get(1).copied().unwrap_or(0xFF);
                    self.diag.line(&format!("smp rx ident_addr type=0x{atype:02X}"));
                }
                _ => {}
            }
        }
        match smp.on_smp_pdu(pdu) {
            SmpAction::None => Ok(()),
            SmpAction::SendSmp(resp) => {
                self.send_l2cap_bounded(conn_handle, L2CAP_CID_SMP, &resp, cancel, outer_deadline)
            }
            SmpAction::StartEncryption { stk } => {
                self.start_and_await_encryption(
                    conn_handle,
                    &[0u8; 8],
                    0,
                    &stk,
                    3500,
                    cancel,
                    outer_deadline,
                )?;
                let _ = smp.on_encryption_change(0x00, 0x01);
                if smp.negotiated_key_dist().1 == 0 {
                    self.send_initiator_smp_keys(conn_handle, smp, cancel, outer_deadline)?;
                }
                Ok(())
            }
            SmpAction::Encrypted => Ok(()),
            SmpAction::BondReady {
                ltk_hex,
                ediv,
                rand_hex,
            } => {
                *bond_out = Some((ltk_hex, ediv, rand_hex));
                self.send_initiator_smp_keys(conn_handle, smp, cancel, outer_deadline)?;
                Ok(())
            }
            SmpAction::Failed(reason) => Err(format!("BLE SMP 配对被拒绝 (reason=0x{reason:02X})")),
        }
    }

    fn run_justworks_pairing(
        &self,
        conn_handle: u16,
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        timeout_ms: u64,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        if self.is_stopped()
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            return Err("连接请求已超时取消".to_string());
        }
        if matches!(smp.phase, SmpPhase::Idle | SmpPhase::Failed(_)) {
            let preq = smp.start_pairing();
            self.diag
                .line(&format!("smp tx pairing_req {}", hex_prefix(&preq, preq.len())));
            self.send_l2cap_bounded(conn_handle, L2CAP_CID_SMP, &preq, cancel, outer_deadline)?;
        }
        let local_deadline = Instant::now() + Duration::from_millis(timeout_ms);
        let deadline = outer_deadline
            .map(|d| d.min(local_deadline))
            .unwrap_or(local_deadline);
        let mut encrypted_at: Option<Instant> = None;
        while Instant::now() < deadline {
            if self.is_stopped() || cancel.load(Ordering::Acquire) {
                return Err("连接请求已超时取消".to_string());
            }
            if smp.phase == SmpPhase::Bonded {
                return Ok(());
            }
            if smp.phase == SmpPhase::Encrypted {
                // Allow a short window for responder LTK + Master Ident (+ optional IRK/Identity Addr)
                // key distribution after encryption, then finalize Phase 3 and transmit initiator keys.
                let since = encrypted_at.get_or_insert_with(Instant::now);
                if since.elapsed() >= Duration::from_millis(450) {
                    if let SmpAction::BondReady {
                        ltk_hex,
                        ediv,
                        rand_hex,
                    } = smp.finish_phase3_timeout()
                    {
                        *bond_out = Some((ltk_hex, ediv, rand_hex));
                    }
                    self.send_initiator_smp_keys(conn_handle, smp, cancel, outer_deadline)?;
                    return Ok(());
                }
            }
            let rem = deadline.saturating_duration_since(Instant::now());
            match self.acl_rx.recv_timeout(rem.min(Duration::from_millis(60))) {
                Ok(acl) if acl.len() >= 9 => {
                    let h = u16::from_le_bytes([acl[0], acl[1]]) & 0x0FFF;
                    let cid = u16::from_le_bytes([acl[6], acl[7]]);
                    if h == (conn_handle & 0x0FFF) && cid == L2CAP_CID_SMP {
                        self.process_smp_pdu(
                            conn_handle,
                            &acl[8..],
                            smp,
                            bond_out,
                            cancel,
                            outer_deadline,
                        )?;
                    }
                }
                Ok(_) => {}
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => return Err("BLE 连接已断开".into()),
            }
        }
        if matches!(smp.phase, SmpPhase::Encrypted | SmpPhase::Bonded) {
            Ok(())
        } else {
            Err("BLE 首次安全配对超时".to_string())
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn att_exchange_with_smp(
        &self,
        conn_handle: u16,
        req: &[u8],
        timeout_ms: u64,
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<Vec<u8>, String> {
        for attempt in 0..2 {
            if self.is_stopped()
                || cancel.load(Ordering::Acquire)
                || outer_deadline.is_some_and(|d| Instant::now() >= d)
            {
                return Err("连接请求已超时取消".to_string());
            }
            self.send_att_bounded(conn_handle, req, cancel, outer_deadline)?;
            let local_deadline = Instant::now() + Duration::from_millis(timeout_ms);
            let deadline = outer_deadline
                .map(|d| d.min(local_deadline))
                .unwrap_or(local_deadline);
            let mut got_rsp: Option<Vec<u8>> = None;
            while Instant::now() < deadline {
                if self.is_stopped() || cancel.load(Ordering::Acquire) {
                    return Err("连接请求已超时取消".to_string());
                }
                let rem = deadline.saturating_duration_since(Instant::now());
                match self.acl_rx.recv_timeout(rem.min(Duration::from_millis(60))) {
                    Ok(acl) if acl.len() >= 9 => {
                        let h = u16::from_le_bytes([acl[0], acl[1]]) & 0x0FFF;
                        let cid = u16::from_le_bytes([acl[6], acl[7]]);
                        if h != (conn_handle & 0x0FFF) {
                            continue;
                        }
                        if cid == L2CAP_CID_SMP {
                            self.process_smp_pdu(
                                conn_handle,
                                &acl[8..],
                                smp,
                                bond_out,
                                cancel,
                                outer_deadline,
                            )?;
                        } else if cid == L2CAP_CID_ATT {
                            let pdu = &acl[8..];
                            // Requests/indications from the remote (answered by the ACL reader)
                            // are not our response; taking one desynchronised every later read.
                            if !pdu.is_empty() && !is_peer_originated_att(pdu[0]) {
                                got_rsp = Some(pdu.to_vec());
                                break;
                            }
                        }
                    }
                    Ok(_) => {}
                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        return Err("BLE 连接已断开".into());
                    }
                }
            }
            let Some(rsp) = got_rsp else {
                if cancel.load(Ordering::Acquire)
                    || outer_deadline.is_some_and(|d| Instant::now() >= d)
                {
                    return Err("连接请求已超时取消".into());
                }
                return Err("GATT 请求超时".into());
            };
            // If ATT returned Insufficient Authentication/Encryption (0x05/0x0C/0x0F), complete JustWorks
            // SMP pairing + link encryption and transparently retry the protected GATT request once!
            let is_sec_err = rsp.len() >= 5
                && rsp[0] == ATT_OP_ERROR_RSP
                && matches!(
                    rsp[4],
                    ATT_ERR_INSUFFICIENT_AUTH
                        | ATT_ERR_INSUFFICIENT_ENC_KEY_SIZE
                        | ATT_ERR_INSUFFICIENT_ENC
                );
            if is_sec_err && attempt == 0 {
                self.run_justworks_pairing(
                    conn_handle,
                    smp,
                    bond_out,
                    5000,
                    cancel,
                    outer_deadline,
                )?;
                continue;
            }
            return Ok(rsp);
        }
        Err("GATT 加密请求失败".into())
    }

    fn scan_peers(
        &self,
        duration_ms: u64,
        cancel: &AtomicBool,
    ) -> Result<Vec<BleDiscoveredPeer>, String> {
        let total_deadline = Instant::now() + Duration::from_millis(duration_ms.saturating_add(1600));
        if self.is_stopped() || cancel.load(Ordering::Acquire) {
            return Err("蓝牙扫描已取消".to_string());
        }
        // Active scan, interval=48 (30ms), window=48 (30ms), own=public, filter=all
        let p_rsp = self.cmd_complete_bounded(
            HCI_OP_LE_SET_SCAN_PARAMS,
            &[0x01, 0x30, 0x00, 0x30, 0x00, 0x00, 0x00],
            800,
            cancel,
            Some(total_deadline),
        )?;
        if p_rsp.first().copied().unwrap_or(0xFF) != 0x00 {
            return Err(format!(
                "设置蓝牙扫描参数失败 (status=0x{:02X})",
                p_rsp.first().copied().unwrap_or(0xFF)
            ));
        }
        // Recheck cancel right before enabling scan; once we transmit LE_SET_SCAN_ENABLE(1),
        // ALWAYS send shutdown-safe disable-scan on ANY exit path (including cancel/timeout while
        // awaiting Command Complete!) so the radio is never left scanning (R6-10).
        if self.is_stopped() || cancel.load(Ordering::Acquire) {
            return Err("蓝牙扫描已取消".to_string());
        }
        struct ScanDisableGuard<'a> {
            link: &'a UsbHciLink,
            armed: bool,
        }
        impl Drop for ScanDisableGuard<'_> {
            fn drop(&mut self) {
                if self.armed {
                    let _ = self.link.cmd_complete_shutdown_collecting(
                        HCI_OP_LE_SET_SCAN_ENABLE,
                        &[0x00, 0x00],
                        300,
                    );
                }
            }
        }
        let mut scan_guard = ScanDisableGuard {
            link: self,
            armed: true,
        };
        let en_rsp = self.cmd_complete_bounded(
            HCI_OP_LE_SET_SCAN_ENABLE,
            &[0x01, 0x00],
            800,
            cancel,
            Some(total_deadline),
        )?;
        let en_status = en_rsp.first().copied().unwrap_or(0xFF);
        // 0x0C (Command Disallowed) can occur if scan was already enabled; other failures are real errors.
        if en_status != 0x00 && en_status != 0x0C {
            scan_guard.armed = false;
            return Err(format!("启动蓝牙扫描失败 (status=0x{en_status:02X})"));
        }

        let mut peers: BTreeMap<String, BleDiscoveredPeer> = BTreeMap::new();
        let deadline = Instant::now() + Duration::from_millis(duration_ms);
        let mut transport_err: Option<String> = None;
        while Instant::now() < deadline {
            if self.is_stopped() || cancel.load(Ordering::Acquire) {
                break;
            }
            let rem = deadline.saturating_duration_since(Instant::now());
            match self.evt_rx.recv_timeout(rem.min(Duration::from_millis(80))) {
                Ok(evt) => {
                    // Parse ALL batched advertising reports in the LE Advertising Report event (R5-20)
                    for (addr, addr_type, ad, rssi) in parse_le_adv_reports(&evt) {
                        let (name, has_hid, app) = parse_ad_structures(ad);
                        let entry = peers.entry(addr.clone()).or_insert(BleDiscoveredPeer {
                            address: addr,
                            address_type: addr_type.to_string(),
                            name: String::new(),
                            rssi,
                            has_hid_uuid: false,
                            appearance: None,
                            score: 0,
                        });
                        if !name.is_empty() {
                            entry.name = name;
                        }
                        entry.has_hid_uuid |= has_hid;
                        if app.is_some() {
                            entry.appearance = app;
                        }
                        entry.rssi = rssi;
                        entry.score = score_ble_advertiser(
                            &entry.name,
                            entry.has_hid_uuid,
                            entry.appearance,
                        );
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    transport_err = Some("USB 蓝牙棒已断开，扫描中止".to_string());
                    break;
                }
            }
        }
        // Explicitly verify LE_Set_Scan_Enable(0) succeeds on normal completion (R7-11) while
        // keeping `scan_guard` armed for every early-return/cancel/error exit path!
        scan_guard.armed = false;
        let (dis_res, _) =
            self.cmd_complete_shutdown_collecting(HCI_OP_LE_SET_SCAN_ENABLE, &[0x00, 0x00], 500);
        if let Some(err) = transport_err {
            return Err(err);
        }
        if self.is_stopped() || cancel.load(Ordering::Acquire) {
            return Err("蓝牙扫描已取消".to_string());
        }
        let dis_rsp = dis_res.map_err(|e| format!("停止蓝牙扫描失败：{e}"))?;
        let dis_status = dis_rsp.first().copied().unwrap_or(0xFF);
        // Require explicit HCI Success (0x00) for disabling the scan we just enabled; treating
        // 0x0C (Command Disallowed) as success can hide an active/stuck scan state (R8-07)!
        if dis_status != 0x00 {
            return Err(format!("停止蓝牙扫描失败 (status=0x{dis_status:02X})"));
        }

        let mut out: Vec<BleDiscoveredPeer> = peers
            .into_values()
            .filter(|p| p.score > 0 || !p.name.is_empty())
            .collect();
        out.sort_by(|a, b| b.score.cmp(&a.score).then_with(|| b.rssi.cmp(&a.rssi)));
        for p in &mut out {
            if p.name.is_empty() {
                p.name = format!("BLE 设备 ({})", p.address);
            }
        }
        Ok(out)
    }

    fn le_connect(
        &self,
        addr_le: [u8; 6],
        is_random: bool,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<u16, String> {
        self.att_mtu.store(23, Ordering::Relaxed);
        // Drain stale HCI events / ACL packets left over from any prior disconnected attempt so
        // they cannot spoof a disconnect or ATT response on a reused connection handle (0x0010).
        while self.evt_rx.try_recv().is_ok() {}
        while self.acl_rx.try_recv().is_ok() {}
        let mut p = Vec::with_capacity(25);
        p.extend_from_slice(&0x0060u16.to_le_bytes()); // scan interval
        p.extend_from_slice(&0x0030u16.to_le_bytes()); // scan window
        p.push(0x00); // initiator filter policy
        p.push(if is_random { 0x01 } else { 0x00 }); // peer address type
        p.extend_from_slice(&addr_le);
        p.push(0x00); // own address type
        p.extend_from_slice(&6u16.to_le_bytes()); // min interval 7.5ms
        p.extend_from_slice(&12u16.to_le_bytes()); // max interval 15ms
        p.extend_from_slice(&0u16.to_le_bytes()); // latency
        p.extend_from_slice(&200u16.to_le_bytes()); // supervision timeout 2000ms
        p.extend_from_slice(&0u16.to_le_bytes());
        p.extend_from_slice(&0u16.to_le_bytes());
        let want_type = u8::from(is_random);
        let default_deadline = Instant::now() + Duration::from_secs(10);
        let deadline = outer_deadline
            .map(|d| d.min(default_deadline))
            .unwrap_or(default_deadline);
        self.send_cmd_bounded(
            &encode_hci_command(HCI_OP_LE_CREATE_CONN, &p),
            cancel,
            Some(deadline),
        )?;
        let mut cancelled_reason: Option<&'static str> = None;
        while Instant::now() < deadline {
            if self.is_stopped() || cancel.load(Ordering::Acquire) {
                cancelled_reason = Some("已取消连接 BLE 遥控器");
                break;
            }
            match self.evt_rx.recv_timeout(Duration::from_millis(80)) {
                Ok(evt) => {
                    if let Some(cc) = parse_le_conn_complete(&evt) {
                        if cc.status != 0 {
                            if cc.peer_addr_le == addr_le
                                || cc.peer_addr_le == [0u8; 6]
                            {
                                return Err(format!(
                                    "BLE 建立连接失败 (status=0x{:02X})",
                                    cc.status
                                ));
                            }
                            continue;
                        }
                        if cc.peer_addr_le != addr_le || (cc.peer_addr_type & 0x01) != want_type {
                            // Unexpected / stale peer completed — disconnect it immediately and keep waiting!
                            self.disconnect_handle(cc.handle);
                            continue;
                        }
                        // Connection already starts at 7.5–15 ms (min=6, max=12 above). Do NOT fire
                        // an unawaited LE_Connection_Update right here: starting an LL instant
                        // procedure collides with `HCI_LE_Start_Encryption` (LL_ENC_REQ) sent right
                        // after `le_connect` on reconnect! `subscribe_gatt_layout` adjusts the
                        // working interval cleanly once encryption and GATT setup finish.
                        return Ok(cc.handle);
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return Err("USB 蓝牙棒连接已断开".to_string());
                }
            }
        }
        // Cancel the outstanding LE_Create_Connection procedure via the shutdown-safe command & event
        // channel (which works even when `supervisor_stop` or `cancel` is already set, R6-10!) and
        // drain for 300ms so a racing LE_Connection_Complete can NEVER leak an orphan handle!
        let (_, side_events) =
            self.cmd_complete_shutdown_collecting(HCI_OP_LE_CREATE_CONN_CANCEL, &[], 500);
        for evt in side_events {
            if let Some(cc) = parse_le_conn_complete(&evt) {
                if cc.status == 0 {
                    self.disconnect_handle(cc.handle);
                }
            }
        }
        let drain_until = Instant::now() + Duration::from_millis(300);
        while Instant::now() < drain_until {
            let rem = drain_until.saturating_duration_since(Instant::now());
            match self.evt_rx.recv_timeout(rem.min(Duration::from_millis(40))) {
                Ok(evt) => {
                    if let Some(cc) = parse_le_conn_complete(&evt) {
                        if cc.status == 0 {
                            self.disconnect_handle(cc.handle);
                            break;
                        }
                        // 0x02 (Unknown Connection Identifier) confirms cancel finished with no active link;
                        // ignore any other unrelated error status and keep draining!
                        if cc.status == 0x02 {
                            break;
                        }
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
        }
        Err(cancelled_reason
            .unwrap_or("等待 BLE 遥控器响应连接超时")
            .to_string())
    }

    #[allow(clippy::too_many_arguments)]
    fn read_long_value_checked(
        &self,
        conn_handle: u16,
        attr_handle: u16,
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        let req = [ATT_OP_READ_REQ, (attr_handle & 0xFF) as u8, (attr_handle >> 8) as u8];
        let rsp = self.att_exchange_with_smp(
            conn_handle,
            &req,
            1200,
            smp,
            bond_out,
            cancel,
            outer_deadline,
        )?;
        if rsp.first().copied() != Some(ATT_OP_READ_RSP) {
            let err_code = rsp.get(4).copied().unwrap_or(0xFF);
            return Err(format!(
                "读取 GATT 句柄 0x{attr_handle:04X} 失败 (att_err=0x{err_code:02X})"
            ));
        }
        out.extend_from_slice(&rsp[1..]);
        let mut offset = out.len() as u16;
        // An ATT Read / Read Blob Response only indicates more bytes follow when it completely
        // fills the negotiated ATT MTU (`mtu` bytes including the 1-byte opcode). Hardcoding 23
        // caused extra Read Blob requests past EOF when MTU=247 (which made `18D1:9450` 0x011B
        // return its 214-byte HID Report Map a second time, doubling report bit lengths and
        // breaking every key report with `ReportTruncated`).
        while att_read_needs_continuation(rsp.len(), self.att_mtu.load(Ordering::Relaxed))
            && offset < 1024
        {
            let blob_req = [
                ATT_OP_READ_BLOB_REQ,
                (attr_handle & 0xFF) as u8,
                (attr_handle >> 8) as u8,
                (offset & 0xFF) as u8,
                (offset >> 8) as u8,
            ];
            let brsp = self.att_exchange_with_smp(
                conn_handle,
                &blob_req,
                1200,
                smp,
                bond_out,
                cancel,
                outer_deadline,
            )?;
            if brsp.first().copied() == Some(ATT_OP_ERROR_RSP) {
                // Invalid Offset (0x07) marks exact boundary EOF when total length is a multiple of MTU-1
                if brsp.get(4).copied() == Some(0x07) {
                    break;
                }
                let err_code = brsp.get(4).copied().unwrap_or(0xFF);
                return Err(format!(
                    "续读 GATT 句柄 0x{attr_handle:04X} 失败 (att_err=0x{err_code:02X})"
                ));
            }
            if brsp.first().copied() != Some(ATT_OP_READ_BLOB_RSP) || brsp.len() <= 1 {
                break;
            }
            out.extend_from_slice(&brsp[1..]);
            offset = out.len() as u16;
            if !att_read_needs_continuation(brsp.len(), self.att_mtu.load(Ordering::Relaxed)) {
                break;
            }
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_long_value(
        &self,
        conn_handle: u16,
        attr_handle: u16,
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Vec<u8> {
        self.read_long_value_checked(
            conn_handle,
            attr_handle,
            smp,
            bond_out,
            cancel,
            outer_deadline,
        )
        .unwrap_or_default()
    }

    #[allow(clippy::too_many_arguments)]
    fn write_handle(
        &self,
        conn_handle: u16,
        attr_handle: u16,
        value: &[u8],
        smp: &mut SmpJustWorksInitiator,
        bond_out: &mut Option<(String, u16, String)>,
        cancel: &AtomicBool,
        outer_deadline: Option<Instant>,
    ) -> Result<(), String> {
        let mut req = Vec::with_capacity(3 + value.len());
        req.push(ATT_OP_WRITE_REQ);
        req.extend_from_slice(&attr_handle.to_le_bytes());
        req.extend_from_slice(value);
        let rsp = self.att_exchange_with_smp(
            conn_handle,
            &req,
            1000,
            smp,
            bond_out,
            cancel,
            outer_deadline,
        )?;
        if rsp.first().copied() == Some(ATT_OP_WRITE_RSP) {
            Ok(())
        } else {
            let err_code = rsp.get(4).copied().unwrap_or(0xFF);
            Err(format!("GATT 写入句柄 0x{attr_handle:04X} 失败 (att_err=0x{err_code:02X})"))
        }
    }

    fn disconnect_handle(&self, conn_handle: u16) {
        let mut p = Vec::with_capacity(3);
        p.extend_from_slice(&conn_handle.to_le_bytes());
        p.push(0x13); // Remote User Terminated
        // Use shutdown-safe control_out so stopping the supervisor still cleanly sends HCI_Disconnect!
        let _ = self.send_cmd_shutdown_safe(&encode_hci_command(HCI_OP_DISCONNECT, &p));
    }
}

impl Drop for UsbHciLink {
    fn drop(&mut self) {
        if self.wedged.load(Ordering::Acquire) {
            let wait = note_dongle_wedged();
            self.diag.line(&format!(
                "dongle link closed after it stopped answering; automatic retry in {wait} s"
            ));
        }
        self.link_stop.store(true, Ordering::SeqCst);
        for h in &self.threads {
            h.thread().unpark();
        }
        for h in self.threads.drain(..) {
            let _ = h.join();
        }
    }
}

enum ActiveBleSession {
    Fiber0d {
        session: Box<Fiber0dSession>,
        cmd_handle: Option<u16>,
        cmd_props: Option<u8>,
    },
    Atv {
        hid: GenericBleSession,
        voice: AtvVoiceSession,
        tx_handle: u16,
        rx_handle: u16,
        ctl_handle: u16,
    },
    Generic(GenericBleSession),
    HidMsbc(Box<HidMsbcSession>),
    Sbc3Mode {
        hid: GenericBleSession,
        voice: ThreeModeVoiceSession,
        voice_handle: u16,
    },
}

impl ActiveBleSession {
    fn kind(&self) -> &'static str {
        match self {
            Self::Fiber0d { .. } => "fiber0d",
            Self::Atv { .. } => "atv-voice",
            Self::Generic(_) => "generic-hid",
            Self::HidMsbc(_) => "hid-msbc",
            Self::Sbc3Mode { .. } => "three-mode-voice",
        }
    }

    fn voice_protocol(&self) -> Option<VoiceProtocolId> {
        match self {
            Self::Fiber0d { .. } => Some(VoiceProtocolId::Fiber0d),
            Self::Atv { .. } => Some(VoiceProtocolId::AtvVoice),
            Self::HidMsbc(_) => Some(VoiceProtocolId::HidMsbc),
            Self::Sbc3Mode { .. } => Some(VoiceProtocolId::ThreeModeSbc),
            Self::Generic(_) => None,
        }
    }

    fn has_subscribed_key_channel(
        &self,
        subscribed_report_ids: &HashSet<u8>,
        hid_cccd_subscribed: usize,
    ) -> bool {
        let (has_rids, key_rids) = match self {
            ActiveBleSession::Fiber0d { session, .. } => {
                (session.has_report_ids(), session.key_report_ids())
            }
            ActiveBleSession::Atv { hid, .. } | ActiveBleSession::Generic(hid) => {
                (hid.has_report_ids(), hid.key_report_ids())
            }
            ActiveBleSession::HidMsbc(session) => (session.has_report_ids(), session.key_report_ids()),
            ActiveBleSession::Sbc3Mode { hid, .. } => (hid.has_report_ids(), hid.key_report_ids()),
        };
        if has_rids {
            !key_rids.is_empty()
                && key_rids
                    .iter()
                    .any(|rid| subscribed_report_ids.contains(rid))
        } else {
            hid_cccd_subscribed > 0
        }
    }
}

struct ActiveBleConn {
    handle: u16,
    address: String,
    vid: u16,
    pid: u16,
    voice_ready: bool,
    report_handles: HashMap<u16, u8>,
    session: ActiveBleSession,
    smp: SmpJustWorksInitiator,
    fiber0d_tail_deadline: Option<Instant>,
    /// Battery Level value handle: its notifications are battery readings, not reports.
    battery_handle: Option<u16>,
    /// No usable level at connect: read again at this time (a Read Request answered in the
    /// session loop, so no key or voice notification is swallowed by a blocking exchange).
    battery_reread_at: Option<Instant>,
    battery_reads: u8,
    battery_read_pending: bool,
    trace: NotifyTrace,
}

struct DiscoveredGatt {
    report_map: Vec<u8>,
    report_handles: HashMap<u16, u8>,
    subscribed_report_ids: HashSet<u8>,
    cmd_handle: Option<u16>,
    cmd_props: Option<u8>,
    hid_cccd_subscribed: usize,
    fiber0d_voice_ready: bool,
    atv_voice_ready: bool,
    pnp_raw: Vec<u8>,
    firmware: String,
    atv_handles: Option<(u16, u16, u16)>,
    voice_protocol: Option<VoiceProtocolId>,
    hid_msbc_voice_ready: bool,
    three_mode_voice_handle: Option<u16>,
    three_mode_voice_ready: bool,
    /// Battery level read at connect (0–100), when the remote has a readable Battery Service.
    battery: Option<u8>,
    layout: GattLayout,
    from_cache: bool,
    new_bond: Option<(String, u16, String)>,
}

/// Full GATT walk: services, HID reports (with Report References), DIS and ATV Voice handles.
/// Vendor services are only logged for unrecognized remotes or with `REMOTEHUB_BLE_SNIFF_ALL`.
fn scan_gatt_layout(
    link: &UsbHciLink,
    conn_handle: u16,
    smp: &mut SmpJustWorksInitiator,
    bond_slot: &mut Option<(String, u16, String)>,
    cancel: &AtomicBool,
    outer_deadline: Option<Instant>,
) -> Result<GattLayout, String> {
    let check_cancelled = || -> Result<(), String> {
        if link.is_stopped()
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            Err("连接请求已超时取消".to_string())
        } else {
            Ok(())
        }
    };

    let mut hid_range: Option<(u16, u16)> = None;
    let mut dis_range: Option<(u16, u16)> = None;
    let mut battery_range: Option<(u16, u16)> = None;
    let mut atv_range: Option<(u16, u16)> = None;
    let mut three_mode_range: Option<(u16, u16)> = None;
    // Non-standard services, subscribed for the diagnostic log only (never decoded).
    let mut vendor_ranges: Vec<(u16, u16, Vec<u8>)> = Vec::new();
    let mut new_bond = bond_slot.take();
    let mut report_map_handle = None;
    let mut firmware_handle = None;
    let diag = &link.diag;
    let sniff_all = std::env::var_os("REMOTEHUB_BLE_SNIFF_ALL").is_some();
    diag.line(&format!("gatt discovery start conn=0x{conn_handle:04X}"));

    // 1. Primary Services discovery (0x2800)
    let mut start = 0x0001u16;
    while start < 0xFFFF {
        check_cancelled()?;
        let req = [
            ATT_OP_READ_BY_GROUP_TYPE_REQ,
            (start & 0xFF) as u8,
            (start >> 8) as u8,
            0xFF,
            0xFF,
            0x00,
            0x28,
        ];
        let rsp = match link.att_exchange_with_smp(
            conn_handle,
            &req,
            1200,
            smp,
            &mut new_bond,
            cancel,
            outer_deadline,
        ) {
            Ok(r) => r,
            Err(e) => {
                check_cancelled()?;
                if start == 0x0001 {
                    return Err(e);
                }
                break;
            }
        };
        if rsp.len() < 2 || rsp[0] == ATT_OP_ERROR_RSP || rsp[0] != ATT_OP_READ_BY_GROUP_TYPE_RSP {
            break;
        }
        let item_len = usize::from(rsp[1]);
        if item_len < 6 {
            break;
        }
        let mut last_end = start;
        for chunk in rsp[2..].chunks_exact(item_len) {
            let sh = u16::from_le_bytes([chunk[0], chunk[1]]);
            let eh = u16::from_le_bytes([chunk[2], chunk[3]]);
            last_end = eh;
            let uuid = &chunk[4..];
            diag.line(&format!("service 0x{sh:04X}-0x{eh:04X} {}", uuid_text(uuid)));
            if uuid.len() == 2 {
                match u16::from_le_bytes([uuid[0], uuid[1]]) {
                    0x1812 => hid_range = Some((sh, eh)),
                    0x180A => dis_range = Some((sh, eh)),
                    0x180F => battery_range = Some((sh, eh)),
                    0x1800 | 0x1801 => {}
                    _ => vendor_ranges.push((sh, eh, uuid.to_vec())),
                }
            } else if uuid.len() == 16 && uuid == ATV_SVC_LE {
                atv_range = Some((sh, eh));
            } else if uuid.len() == 16 && uuid == THREE_MODE_SERVICE_UUID {
                three_mode_range = Some((sh, eh));
            } else {
                vendor_ranges.push((sh, eh, uuid.to_vec()));
            }
        }
        if last_end == 0xFFFF || last_end < start {
            break;
        }
        start = last_end + 1;
    }

    let Some((hid_start, hid_end)) = hid_range else {
        return Err("已连接 BLE 设备不包含 HID 遥控器服务 (0x1812)".to_string());
    };

    // Helper: discover characteristics (0x2803) within a service range; returns Err on transport/timeout/cancel failure.
    let discover_chars = |s: u16,
                          e: u16,
                          smp: &mut SmpJustWorksInitiator,
                          new_bond: &mut Option<(String, u16, String)>|
     -> Result<Vec<(u16, u8, u16, Vec<u8>)>, String> {
        let mut out = Vec::new();
        let mut cur = s;
        while cur <= e {
            check_cancelled()?;
            let req = [
                ATT_OP_READ_BY_TYPE_REQ,
                (cur & 0xFF) as u8,
                (cur >> 8) as u8,
                (e & 0xFF) as u8,
                (e >> 8) as u8,
                0x03,
                0x28,
            ];
            let rsp = link.att_exchange_with_smp(
                conn_handle,
                &req,
                1200,
                smp,
                new_bond,
                cancel,
                outer_deadline,
            )?;
            if rsp.first().copied() == Some(ATT_OP_ERROR_RSP) {
                // Attribute Not Found (0x0A) terminates normal GATT pagination.
                if rsp.get(4).copied() == Some(0x0A) {
                    break;
                }
                return Err(format!(
                    "GATT 特征发现失败 (att_err=0x{:02X})",
                    rsp.get(4).copied().unwrap_or(0xFF)
                ));
            }
            if rsp.len() < 2 || rsp[0] != ATT_OP_READ_BY_TYPE_RSP {
                break;
            }
            let item_len = usize::from(rsp[1]);
            if item_len < 7 {
                break;
            }
            let mut last = cur;
            for chunk in rsp[2..].chunks_exact(item_len) {
                let decl_h = u16::from_le_bytes([chunk[0], chunk[1]]);
                let props = chunk[2];
                let val_h = u16::from_le_bytes([chunk[3], chunk[4]]);
                let uuid = chunk[5..].to_vec();
                last = decl_h;
                out.push((decl_h, props, val_h, uuid));
            }
            if last >= e || last < cur {
                break;
            }
            cur = last + 1;
        }
        Ok(out)
    };

    // Helper: discover 16-bit descriptors (0x2902 CCCD, 0x2908 Report Reference, etc.) across [start..=end]
    let discover_descriptors_16 = |start: u16,
                                   end: u16,
                                   smp: &mut SmpJustWorksInitiator,
                                   new_bond: &mut Option<(String, u16, String)>|
     -> Result<Vec<(u16, u16)>, String> {
        let mut out = Vec::new();
        let mut cur = start;
        while cur <= end {
            check_cancelled()?;
            let req = [
                ATT_OP_FIND_INFO_REQ,
                (cur & 0xFF) as u8,
                (cur >> 8) as u8,
                (end & 0xFF) as u8,
                (end >> 8) as u8,
            ];
            let rsp = match link.att_exchange_with_smp(
                conn_handle,
                &req,
                1000,
                smp,
                new_bond,
                cancel,
                outer_deadline,
            ) {
                Ok(r) => r,
                Err(_) => {
                    check_cancelled()?;
                    break;
                }
            };
            if rsp.len() < 6 || rsp[0] != ATT_OP_FIND_INFO_RSP {
                break;
            }
            let fmt = rsp[1];
            let mut last = cur;
            if fmt == 0x01 {
                for pair in rsp[2..].chunks_exact(4) {
                    let dh = u16::from_le_bytes([pair[0], pair[1]]);
                    let du = u16::from_le_bytes([pair[2], pair[3]]);
                    last = dh;
                    out.push((dh, du));
                }
            } else if fmt == 0x02 {
                for item in rsp[2..].chunks_exact(18) {
                    last = u16::from_le_bytes([item[0], item[1]]);
                }
            } else {
                break;
            }
            if last >= end || last < cur {
                break;
            }
            cur = last + 1;
        }
        Ok(out)
    };

    let mut report_map = Vec::new();
    let mut report_handles = HashMap::new();
    let mut cmd_handle = None;
    let mut cmd_props = None;
    let mut hid_cccds: Vec<(u16, u8)> = Vec::new();
    let mut notifying_non_input: Vec<(u16, u8, Vec<u16>)> = Vec::new();
    let hid_chars = discover_chars(hid_start, hid_end, smp, &mut new_bond)?;
    for (idx, &(_decl_h, props, val_h, ref uuid)) in hid_chars.iter().enumerate() {
        check_cancelled()?;
        let next_start = hid_chars
            .get(idx + 1)
            .map(|c| c.0.saturating_sub(1))
            .unwrap_or(hid_end);
        if uuid.len() == 2 {
            let u16_id = u16::from_le_bytes([uuid[0], uuid[1]]);
            if u16_id == 0x2A4B {
                report_map_handle = Some(val_h);
                report_map = link.read_long_value_checked(
                    conn_handle,
                    val_h,
                    smp,
                    &mut new_bond,
                    cancel,
                    outer_deadline,
                )?;
            } else if u16_id == 0x2A4D {
                let mut report_id = 0u8;
                let mut report_type = 1u8;
                let mut char_cccds = Vec::new();
                if val_h < next_start {
                    for (dh, du) in discover_descriptors_16(val_h + 1, next_start, smp, &mut new_bond)? {
                        if du == 0x2902 {
                            char_cccds.push(dh);
                        } else if du == 0x2908 {
                            let rr = link.read_long_value(
                                conn_handle,
                                dh,
                                smp,
                                &mut new_bond,
                                cancel,
                                outer_deadline,
                            );
                            check_cancelled()?;
                            if rr.len() >= 2 {
                                report_id = rr[0];
                                report_type = rr[1];
                            }
                        }
                    }
                }
                diag.line(&format!(
                    "hid report h=0x{val_h:04X} id={report_id} type={report_type} props=0x{props:02X} cccd={}",
                    char_cccds.len()
                ));
                if report_type == 1 {
                    report_handles.insert(val_h, report_id);
                    for dh in char_cccds {
                        hid_cccds.push((dh, report_id));
                    }
                } else {
                    // Some voice remotes notify on reports whose Report Reference says
                    // feature/output; they are subscribed only once a protocol claims them.
                    if !char_cccds.is_empty() {
                        notifying_non_input.push((val_h, report_id, char_cccds));
                    }
                    if report_id == FIBER0D_VOICE_COMMAND_REPORT {
                        cmd_handle = Some(val_h);
                        cmd_props = Some(props);
                    }
                }
            }
        }
    }

    diag.line(&format!(
        "hid report map {}B {}",
        report_map.len(),
        hex_prefix(&report_map, report_map.len())
    ));
    if report_map.is_empty() {
        return Err("BLE 遥控器未提供有效的 HID Report Map，无法解码按键".to_string());
    }

    let mut pnp_raw = Vec::new();
    let mut firmware = String::new();
    // Firmware Revision String (0x2A26), used only when the remote has no Software Revision.
    let mut firmware_rev: Option<(u16, String)> = None;
    if let Some((ds, de)) = dis_range {
        check_cancelled()?;
        if let Ok(dis_chars) = discover_chars(ds, de, smp, &mut new_bond) {
            for (_decl, _props, val_h, uuid) in dis_chars {
                check_cancelled()?;
                if uuid.len() == 2 {
                    match u16::from_le_bytes([uuid[0], uuid[1]]) {
                        0x2A50 => {
                            pnp_raw = link.read_long_value(
                                conn_handle,
                                val_h,
                                smp,
                                &mut new_bond,
                                cancel,
                                outer_deadline,
                            );
                            check_cancelled()?;
                        }
                        // 0.3.x identified remotes by the Software Revision String; the
                        // 0416:0300 voice remote puts its build name there and only
                        // "BLE5.0" in the Firmware Revision String.
                        0x2A28 => {
                            firmware_handle = Some(val_h);
                            let raw = link.read_long_value(
                                conn_handle,
                                val_h,
                                smp,
                                &mut new_bond,
                                cancel,
                                outer_deadline,
                            );
                            check_cancelled()?;
                            firmware = dis_text(&raw);
                        }
                        0x2A26 => {
                            let raw = link.read_long_value(
                                conn_handle,
                                val_h,
                                smp,
                                &mut new_bond,
                                cancel,
                                outer_deadline,
                            );
                            check_cancelled()?;
                            firmware_rev = Some((val_h, dis_text(&raw)));
                        }
                        _ => {}
                    }
                }
            }
        }
        check_cancelled()?;
    }
    if firmware_handle.is_none() {
        if let Some((h, text)) = firmware_rev {
            firmware_handle = Some(h);
            firmware = text;
        }
    }

    let mut battery_handle = None;
    let mut battery_cccds = Vec::new();
    if let Some((bs, be)) = battery_range {
        check_cancelled()?;
        if let Ok(chars) = discover_chars(bs, be, smp, &mut new_bond) {
            for (idx, &(_decl, _props, val_h, ref uuid)) in chars.iter().enumerate() {
                if uuid.as_slice() != [0x19, 0x2A] {
                    continue;
                }
                battery_handle = Some(val_h);
                let next_end = chars.get(idx + 1).map(|c| c.0.saturating_sub(1)).unwrap_or(be);
                if val_h < next_end {
                    for (dh, du) in discover_descriptors_16(val_h + 1, next_end, smp, &mut new_bond)
                        .unwrap_or_default()
                    {
                        if du == 0x2902 {
                            battery_cccds.push(dh);
                        }
                    }
                }
                break;
            }
        }
        check_cancelled()?;
    }

    let mut atv_handles = None;
    let mut atv_rx_cccds = Vec::new();
    let mut atv_ctl_cccds = Vec::new();
    if let Some((as_, ae)) = atv_range {
        check_cancelled()?;
        if let Ok(chars) = discover_chars(as_, ae, smp, &mut new_bond) {
            let mut tx = None;
            let mut rx = None;
            let mut ctl = None;
            for (idx, &(_decl, _props, val_h, ref uuid)) in chars.iter().enumerate() {
                check_cancelled()?;
                let next_end = chars.get(idx + 1).map(|c| c.0.saturating_sub(1)).unwrap_or(ae);
                if uuid.as_slice() == ATV_TX_LE {
                    tx = Some(val_h);
                } else if uuid.as_slice() == ATV_RX_LE {
                    rx = Some(val_h);
                    if val_h < next_end {
                        for (dh, du) in discover_descriptors_16(val_h + 1, next_end, smp, &mut new_bond)? {
                            if du == 0x2902 {
                                atv_rx_cccds.push(dh);
                            }
                        }
                    }
                } else if uuid.as_slice() == ATV_CTL_LE {
                    ctl = Some(val_h);
                    if val_h < next_end {
                        for (dh, du) in discover_descriptors_16(val_h + 1, next_end, smp, &mut new_bond)? {
                            if du == 0x2902 {
                                atv_ctl_cccds.push(dh);
                            }
                        }
                    }
                }
            }
            if let (Some(t), Some(r), Some(c)) = (tx, rx, ctl) {
                atv_handles = Some((t, r, c));
            }
        }
        check_cancelled()?;
    }

    let mut three_mode_voice_handle = None;
    let mut three_mode_voice_cccds = Vec::new();
    if let Some((ts, te)) = three_mode_range {
        check_cancelled()?;
        if let Ok(chars) = discover_chars(ts, te, smp, &mut new_bond) {
            for (idx, &(_decl, _props, val_h, ref cuuid)) in chars.iter().enumerate() {
                if cuuid.as_slice() != THREE_MODE_VOICE_UUID {
                    continue;
                }
                three_mode_voice_handle = Some(val_h);
                let next_end = chars.get(idx + 1).map(|c| c.0.saturating_sub(1)).unwrap_or(te);
                if val_h < next_end {
                    for (dh, du) in discover_descriptors_16(val_h + 1, next_end, smp, &mut new_bond)
                        .unwrap_or_default()
                    {
                        if du == 0x2902 {
                            three_mode_voice_cccds.push(dh);
                        }
                    }
                }
                break;
            }
        }
        check_cancelled()?;
    }

    // Vendor services only matter for remotes no built-in protocol recognizes.
    let protocol = select_ble_voice_protocol(&BleVoiceFingerprint {
        firmware: firmware.clone(),
        report_map: report_map.clone(),
        atv_voice_service: atv_handles.is_some(),
        notifying_non_input_reports: notifying_non_input.iter().map(|r| r.1).collect(),
        three_mode_voice_service: three_mode_voice_handle.is_some()
            && !three_mode_voice_cccds.is_empty(),
    });
    if protocol.is_none() || sniff_all {
        for (vs, ve, vuuid) in &vendor_ranges {
            check_cancelled()?;
            let chars = discover_chars(*vs, *ve, smp, &mut new_bond).unwrap_or_default();
            for (idx, (decl_h, _props, val_h, cuuid)) in chars.iter().enumerate() {
                check_cancelled()?;
                let next_end = chars.get(idx + 1).map(|c| c.0.saturating_sub(1)).unwrap_or(*ve);
                let mut cccds = Vec::new();
                if *val_h < next_end {
                    for (dh, du) in discover_descriptors_16(val_h + 1, next_end, smp, &mut new_bond)
                        .unwrap_or_default()
                    {
                        if du == 0x2902 {
                            cccds.push(dh);
                        }
                    }
                }
                let mut subscribed = Vec::new();
                for dh in cccds {
                    check_cancelled()?;
                    let ok = link
                        .write_handle(conn_handle, dh, &[0x01, 0x00], smp, &mut new_bond, cancel, outer_deadline)
                        .is_ok();
                    subscribed.push(format!("0x{dh:04X}:{}", if ok { "on" } else { "fail" }));
                }
                diag.line(&format!(
                    "vendor {} char decl=0x{decl_h:04X} val=0x{val_h:04X} {} cccd=[{}]",
                    uuid_text(vuuid),
                    uuid_text(cuuid),
                    subscribed.join(",")
                ));
            }
        }
        check_cancelled()?;
    }
    *bond_slot = new_bond;
    let mut input_reports: Vec<(u16, u8)> = report_handles.into_iter().collect();
    input_reports.sort_unstable();
    Ok(GattLayout {
        version: GATT_LAYOUT_VERSION,
        report_map,
        report_map_handle,
        firmware_handle,
        input_reports,
        input_cccds: hid_cccds,
        notifying_non_input,
        cmd_handle,
        cmd_props,
        firmware,
        pnp_raw,
        atv_handles,
        atv_rx_cccds,
        atv_ctl_cccds,
        battery_handle,
        battery_cccds,
        three_mode_voice_handle,
        three_mode_voice_cccds,
    })
}

/// Subscribe the key (and voice) channels of a known layout and pick the voice protocol.
fn subscribe_gatt_layout(
    link: &UsbHciLink,
    conn_handle: u16,
    layout: GattLayout,
    smp: &mut SmpJustWorksInitiator,
    bond_slot: &mut Option<(String, u16, String)>,
    cancel: &AtomicBool,
    outer_deadline: Option<Instant>,
) -> Result<DiscoveredGatt, String> {
    let check_cancelled = || -> Result<(), String> {
        if link.is_stopped()
            || cancel.load(Ordering::Acquire)
            || outer_deadline.is_some_and(|d| Instant::now() >= d)
        {
            Err("连接请求已超时取消".to_string())
        } else {
            Ok(())
        }
    };
    let diag = &link.diag;
    let sniff_all = std::env::var_os("REMOTEHUB_BLE_SNIFF_ALL").is_some();
    let mut new_bond = bond_slot.take();
    let GattLayout {
        report_map,
        input_reports,
        input_cccds: hid_cccds,
        notifying_non_input,
        cmd_handle,
        cmd_props,
        firmware,
        pnp_raw,
        atv_handles,
        atv_rx_cccds,
        atv_ctl_cccds,
        battery_handle,
        battery_cccds,
        three_mode_voice_handle,
        three_mode_voice_cccds,
        ..
    } = layout.clone();
    let mut report_handles: HashMap<u16, u8> = input_reports.into_iter().collect();

    let mut hid_cccd_subscribed = 0usize;
    let mut subscribed_report_ids: HashSet<u8> = HashSet::new();
    for &(cccd, rid) in &hid_cccds {
        check_cancelled()?;
        if link
            .write_handle(
                conn_handle,
                cccd,
                &[0x01, 0x00],
                smp,
                &mut new_bond,
                cancel,
                outer_deadline,
            )
            .is_ok()
        {
            hid_cccd_subscribed += 1;
            subscribed_report_ids.insert(rid);
        }
        check_cancelled()?;
    }
    if report_handles.is_empty() || hid_cccd_subscribed == 0 {
        return Err("BLE 遥控器未发现可用的 HID 按键通知通道或订阅失败".to_string());
    }

    let mut atv_rx_ok = false;
    for &cccd in &atv_rx_cccds {
        check_cancelled()?;
        if link
            .write_handle(
                conn_handle,
                cccd,
                &[0x01, 0x00],
                smp,
                &mut new_bond,
                cancel,
                outer_deadline,
            )
            .is_ok()
        {
            atv_rx_ok = true;
        }
        check_cancelled()?;
    }
    let mut atv_ctl_ok = false;
    for &cccd in &atv_ctl_cccds {
        check_cancelled()?;
        if link
            .write_handle(
                conn_handle,
                cccd,
                &[0x01, 0x00],
                smp,
                &mut new_bond,
                cancel,
                outer_deadline,
            )
            .is_ok()
        {
            atv_ctl_ok = true;
        }
        check_cancelled()?;
    }
    let mut three_mode_voice_ready = false;
    if three_mode_voice_handle.is_some() {
        for &cccd in &three_mode_voice_cccds {
            check_cancelled()?;
            if link
                .write_handle(conn_handle, cccd, &[0x01, 0x00], smp, &mut new_bond, cancel, outer_deadline)
                .is_ok()
            {
                three_mode_voice_ready = true;
            }
            check_cancelled()?;
        }
    }
    let voice_protocol = select_ble_voice_protocol(&BleVoiceFingerprint {
        firmware: firmware.clone(),
        report_map: report_map.clone(),
        atv_voice_service: atv_handles.is_some(),
        notifying_non_input_reports: notifying_non_input.iter().map(|r| r.1).collect(),
        three_mode_voice_service: three_mode_voice_ready,
    });
    let mut hid_msbc_voice_ready = false;
    if voice_protocol == Some(VoiceProtocolId::HidMsbc) || sniff_all {
        let mut msbc_subscribed: HashSet<u8> = HashSet::new();
        for (val_h, rid, cccds) in &notifying_non_input {
            for &dh in cccds {
                check_cancelled()?;
                if link
                    .write_handle(conn_handle, dh, &[0x01, 0x00], smp, &mut new_bond, cancel, outer_deadline)
                    .is_ok()
                {
                    report_handles.insert(*val_h, *rid);
                    subscribed_report_ids.insert(*rid);
                    msbc_subscribed.insert(*rid);
                }
            }
        }
        hid_msbc_voice_ready = msbc_subscribed.contains(&HID_MSBC_CONTROL_REPORT)
            && HID_MSBC_AUDIO_REPORTS.iter().all(|r| msbc_subscribed.contains(r));
    }
    // Setup ran at 7.5 ms; mSBC needs it to stay there (one frame per connection event),
    // the other protocols relax to the 7.5–15 ms voice range.
    let _ = link.send_cmd(&if voice_protocol == Some(VoiceProtocolId::HidMsbc) {
        encode_conn_update(conn_handle, HID_MSBC_CONN_INTERVAL, HID_MSBC_CONN_INTERVAL)
    } else {
        encode_voice_conn_update(conn_handle)
    });

    // Battery: best effort (some remotes only answer once the link is encrypted).
    for &cccd in &battery_cccds {
        check_cancelled()?;
        let _ = link.write_handle(conn_handle, cccd, &[0x01, 0x00], smp, &mut new_bond, cancel, outer_deadline);
    }
    let battery = match battery_handle {
        Some(h) => {
            check_cancelled()?;
            let raw = link.read_long_value(conn_handle, h, smp, &mut new_bond, cancel, outer_deadline);
            check_cancelled()?;
            // 0 is "not measured yet"; the connection asks again a little later.
            raw.first().copied().filter(|&p| (1..=100).contains(&p))
        }
        None => None,
    };

    let atv_voice_ready = atv_handles.is_some() && atv_rx_ok && atv_ctl_ok;
    let fiber0d_voice_ready = cmd_handle.is_some()
        && subscribed_report_ids.contains(&FIBER0D_VOICE_KEY_REPORT)
        && subscribed_report_ids.contains(&FIBER0D_VOICE_FRAME_REPORT);
    diag.line(&format!(
        "gatt done: hid reports={} subscribed={hid_cccd_subscribed} firmware={firmware:?} pnp={} protocol={voice_protocol:?} atv_voice={atv_voice_ready} fiber0d_voice={fiber0d_voice_ready} hid_msbc_voice={hid_msbc_voice_ready} three_mode={three_mode_voice_ready} battery={battery:?}",
        report_handles.len(),
        hex_prefix(&pnp_raw, pnp_raw.len()),
    ));

    Ok(DiscoveredGatt {
        report_map,
        report_handles,
        subscribed_report_ids,
        cmd_handle,
        cmd_props,
        hid_cccd_subscribed,
        fiber0d_voice_ready,
        atv_voice_ready,
        pnp_raw,
        firmware,
        atv_handles,
        voice_protocol,
        hid_msbc_voice_ready,
        three_mode_voice_handle,
        three_mode_voice_ready,
        battery,
        layout,
        from_cache: false,
        new_bond,
    })
}

/// Reconnects with a cached layout validate it (Report Map prefix and firmware revision, two
/// reads) and subscribe straight from it; anything unexpected falls back to a full walk.
fn discover_hid_and_voice_gatt(
    link: &UsbHciLink,
    conn_handle: u16,
    smp: &mut SmpJustWorksInitiator,
    cancel: &AtomicBool,
    outer_deadline: Option<Instant>,
    cached: Option<&GattLayout>,
) -> Result<DiscoveredGatt, String> {
    let mut bond_slot = None;
    let t0 = Instant::now();
    if let Some(layout) = cached {
        let check = cached_layout_matches(link, conn_handle, layout, smp, &mut bond_slot, cancel, outer_deadline);
        if let CachedLayoutCheck::Unreachable(e) = check {
            // A just-woken remote often misses the first read; a full walk would time out the
            // same way, so let the 0.5 s auto-reconnect retry try the cache again instead.
            return Err(format!("缓存校验读取失败：{e}"));
        }
        if check == CachedLayoutCheck::Match {
            match subscribe_gatt_layout(
                link,
                conn_handle,
                layout.clone(),
                smp,
                &mut bond_slot,
                cancel,
                outer_deadline,
            ) {
                Ok(mut g) => {
                    link.diag.line(&format!(
                        "gatt from cached layout in {} ms",
                        t0.elapsed().as_millis()
                    ));
                    g.from_cache = true;
                    return Ok(g);
                }
                Err(e) => {
                    if link.is_stopped()
                        || cancel.load(Ordering::Acquire)
                        || outer_deadline.is_some_and(|d| Instant::now() >= d)
                    {
                        return Err(e);
                    }
                    link.diag.line(&format!("cached gatt layout rejected ({e}); full discovery"));
                }
            }
        } else {
            link.diag.line("cached gatt layout does not match; full discovery");
        }
    }
    let layout = scan_gatt_layout(link, conn_handle, smp, &mut bond_slot, cancel, outer_deadline)?;
    let g = subscribe_gatt_layout(link, conn_handle, layout, smp, &mut bond_slot, cancel, outer_deadline)?;
    link.diag.line(&format!("full gatt discovery in {} ms", t0.elapsed().as_millis()));
    Ok(g)
}

#[derive(Debug, PartialEq, Eq)]
enum CachedLayoutCheck {
    Match,
    /// The remote answered but differently (ATT error or other bytes): walk GATT again.
    Mismatch,
    /// No answer (timeout / link error): the link is not ready yet.
    Unreachable(String),
}

/// Read back the Report Map prefix and the firmware revision and compare them with the cache.
fn cached_layout_matches(
    link: &UsbHciLink,
    conn_handle: u16,
    layout: &GattLayout,
    smp: &mut SmpJustWorksInitiator,
    bond_slot: &mut Option<(String, u16, String)>,
    cancel: &AtomicBool,
    outer_deadline: Option<Instant>,
) -> CachedLayoutCheck {
    if layout.version != GATT_LAYOUT_VERSION {
        return CachedLayoutCheck::Mismatch;
    }
    let mut read = |handle: u16| -> Result<Option<Vec<u8>>, String> {
        let req = [ATT_OP_READ_REQ, (handle & 0xFF) as u8, (handle >> 8) as u8];
        let rsp =
            link.att_exchange_with_smp(conn_handle, &req, 1200, smp, bond_slot, cancel, outer_deadline)?;
        Ok((rsp.first() == Some(&ATT_OP_READ_RSP)).then(|| rsp[1..].to_vec()))
    };
    let Some(map_handle) = layout.report_map_handle else {
        return CachedLayoutCheck::Mismatch;
    };
    let prefix = match read(map_handle) {
        Ok(Some(p)) => p,
        Ok(None) => return CachedLayoutCheck::Mismatch,
        Err(e) => return CachedLayoutCheck::Unreachable(e),
    };
    if prefix.is_empty() || !layout.report_map.starts_with(&prefix) {
        return CachedLayoutCheck::Mismatch;
    }
    let firmware_ok = match layout.firmware_handle {
        Some(h) => match read(h) {
            Ok(raw) => raw.is_some_and(|raw| dis_text(&raw) == layout.firmware),
            Err(e) => return CachedLayoutCheck::Unreachable(e),
        },
        None => layout.firmware.is_empty(),
    };
    if firmware_ok {
        CachedLayoutCheck::Match
    } else {
        CachedLayoutCheck::Mismatch
    }
}


/// Device Information text value: UTF-8 without the NUL padding some remotes send.
fn dis_text(raw: &[u8]) -> String {
    String::from_utf8_lossy(raw)
        .trim_matches(|c: char| c == '\0' || c.is_whitespace())
        .to_string()
}

/// Build the session for the protocol chosen by `select_ble_voice_protocol`; a protocol that cannot
/// be set up falls back to keys-only generic HID. Returns the session and whether its voice channel
/// is subscribed.
/// Remotes answer 0 % until they measured; ask again after this long, a few times.
const BATTERY_REREAD_DELAY: Duration = Duration::from_secs(4);
const BATTERY_REREADS: u8 = 3;

fn battery_reread_at(battery: Option<u8>, handle: Option<u16>) -> Option<Instant> {
    (battery.is_none() && handle.is_some()).then(|| Instant::now() + BATTERY_REREAD_DELAY)
}

fn build_ble_session(
    gatt: &DiscoveredGatt,
    use_remote_mic: bool,
    toggle_mode: bool,
    link: &UsbHciLink,
    conn_handle: u16,
) -> Option<(ActiveBleSession, bool)> {
    match gatt.voice_protocol {
        Some(VoiceProtocolId::Fiber0d) => {
            if let Ok(mut s) = Fiber0dSession::new(&gatt.firmware, &gatt.report_map, use_remote_mic) {
                s.set_toggle_mode(toggle_mode);
                let session = ActiveBleSession::Fiber0d {
                    session: Box::new(s),
                    cmd_handle: gatt.cmd_handle,
                    cmd_props: gatt.cmd_props,
                };
                return Some((session, gatt.fiber0d_voice_ready));
            }
        }
        Some(VoiceProtocolId::AtvVoice) => {
            if let (Some((tx, rx, ctl)), Ok(hid)) =
                (gatt.atv_handles, GenericBleSession::new(&gatt.report_map))
            {
                let mut voice = AtvVoiceSession::new(use_remote_mic);
                voice.set_toggle_mode(toggle_mode);
                let caps = AtvVoiceSession::caps_command();
                let _ = link.send_att(conn_handle, &encode_att_write_cmd(tx, &caps));
                let session = ActiveBleSession::Atv {
                    hid,
                    voice,
                    tx_handle: tx,
                    rx_handle: rx,
                    ctl_handle: ctl,
                };
                return Some((session, gatt.atv_voice_ready));
            }
        }
        Some(VoiceProtocolId::HidMsbc) => {
            if let Ok(s) = HidMsbcSession::new(&gatt.report_map, use_remote_mic) {
                return Some((ActiveBleSession::HidMsbc(Box::new(s)), gatt.hid_msbc_voice_ready));
            }
        }
        Some(VoiceProtocolId::ThreeModeSbc) => {
            if let (Some(vh), Ok(hid)) =
                (gatt.three_mode_voice_handle, GenericBleSession::new(&gatt.report_map))
            {
                let mut voice = ThreeModeVoiceSession::new(use_remote_mic);
                voice.set_toggle_mode(toggle_mode);
                return Some((
                    ActiveBleSession::Sbc3Mode { hid, voice, voice_handle: vh },
                    gatt.three_mode_voice_ready,
                ));
            }
        }
        Some(VoiceProtocolId::Usb04160602 | VoiceProtocolId::UsbAudioMic) | None => {}
    }
    GenericBleSession::new(&gatt.report_map)
        .ok()
        .map(|hid| (ActiveBleSession::Generic(hid), false))
}

type SourcedEventCallback = Arc<dyn Fn(&str, SourceEvent) + Send + Sync>;

fn teardown_active_conn(
    active_conn: &mut Option<ActiveBleConn>,
    link: Option<&UsbHciLink>,
    send_hci_disconnect: bool,
    hint: String,
    on_event: &SourcedEventCallback,
) -> bool {
    let Some(mut conn) = active_conn.take() else {
        return false;
    };
    let peer_sid = ble_peer_source_id(&conn.address);
    if send_hci_disconnect {
        if let Some(l) = link {
            l.disconnect_handle(conn.handle);
        }
    }
    let ev = match &mut conn.session {
        ActiveBleSession::Fiber0d { session, .. } => session.disconnect(),
        ActiveBleSession::Atv { hid, voice, .. } => {
            let mut e = hid.disconnect();
            let ve = voice.disconnect();
            if ve.voice.is_some() {
                e.voice = ve.voice;
            }
            e
        }
        ActiveBleSession::Generic(hid) => hid.disconnect(),
        ActiveBleSession::HidMsbc(session) => session.disconnect(),
        ActiveBleSession::Sbc3Mode { hid, voice, .. } => {
            let mut e = hid.disconnect();
            let ve = voice.disconnect();
            if ve.voice.is_some() {
                e.voice = ve.voice;
            }
            e
        }
    };
    // Do NOT emit synthetic `SourceEvent::Key { down: false }` on disconnect — feeding a normal
    // release into the gesture engine would fire mapped single-click actions (e.g. play/pause)!
    // Instead, emit VoiceEnd (if streaming) and `SourceEvent::Disconnected`, which cancels all
    // pending gestures and releases OS-held modifiers/mouse/repeat keys without executing clicks.
    for edge in ev.voice_edges() {
        if !edge {
            on_event(&peer_sid, SourceEvent::VoiceEnd);
        }
    }
    on_event(
        &peer_sid,
        SourceEvent::StatusChanged(SourceStatus {
            source_id: peer_sid.clone(),
            transport: TransportKind::BleDirect,
            keys: ChannelHealth::Unavailable {
                code: HealthCode::WaitingForDevice,
                hint,
            },
            voice: ChannelHealth::NotApplicable,
            exclusive_keys: false,
        }),
    );
    on_event(&peer_sid, SourceEvent::Disconnected);
    true
}

fn run_ble_supervisor(
    config_dir: PathBuf,
    stop: Arc<AtomicBool>,
    cmd_rx: Receiver<CollectorCmd>,
    on_event: SourcedEventCallback,
) {
    let bond_path = config_dir.join("ble-bonds.json");
    // Monotonic clock for protocol sessions that time out a take (`HidMsbcSession::tick`).
    let session_epoch = Instant::now();
    let session_ms = || session_epoch.elapsed().as_millis() as u64;
    let mut link: Option<UsbHciLink> = None;
    let mut active_conn: Option<ActiveBleConn> = None;
    let mut last_auto_try = Instant::now() - Duration::from_secs(10);
    // Auto-reconnect requests since the remote was last connected.
    let mut auto_tries = 0u32;
    let mut user_disconnected = false;
    let mut preferred_address: Option<String> = None;
    let mut toggle_mode = false;
    let mut use_remote_mic = true;
    // Last scan/connect the user asked for: the dongle stays open shortly after, so an add flow
    // does not re-initialise it between steps, then is released when no BLE remote is in use.
    let mut last_user_op: Option<Instant> = None;

    while !stop.load(Ordering::Relaxed) {
        // 1. Handle user/runtime commands
        while let Ok(cmd) = cmd_rx.try_recv() {
            if matches!(cmd, CollectorCmd::Scan { .. } | CollectorCmd::Connect { .. }) {
                last_user_op = Some(Instant::now());
            }
            match cmd {
                CollectorCmd::Scan {
                    duration_ms,
                    cancel,
                    reply,
                } => {
                    if cancel.load(Ordering::Acquire) {
                        let _ = reply.send(Err("蓝牙扫描已取消".to_string()));
                        continue;
                    }
                    let scan_deadline = Instant::now() + Duration::from_millis(duration_ms + 3500);
                    let _ = teardown_active_conn(
                        &mut active_conn,
                        link.as_ref(),
                        true,
                        "正在扫描周边 BLE 遥控器…".into(),
                        &on_event,
                    );
                    if link.as_ref().is_some_and(UsbHciLink::is_transport_dead) {
                        link = None;
                    }
                    if link.is_none() {
                        match UsbHciLink::open_external(
                            &config_dir,
                            Arc::clone(&stop),
                            &cancel,
                            Some(scan_deadline),
                        ) {
                            Ok(l) => link = Some(l),
                            Err(e) => {
                                let _ = reply.send(Err(e));
                                continue;
                            }
                        }
                    }
                    let res = link.as_ref().unwrap().scan_peers(duration_ms, &cancel);
                    if res.is_err() && link.as_ref().is_some_and(UsbHciLink::is_transport_dead) {
                        link = None;
                    }
                    let _ = reply.send(res);
                }
                CollectorCmd::Connect {
                    address,
                    address_type,
                    name,
                    cancel,
                    deadline,
                    reply,
                } => {
                    if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                        let _ = reply.send(Err("连接请求已超时取消".to_string()));
                        continue;
                    }
                    let _ = teardown_active_conn(
                        &mut active_conn,
                        link.as_ref(),
                        true,
                        "正在连接新的 BLE 遥控器…".into(),
                        &on_event,
                    );
                    if link.as_ref().is_some_and(UsbHciLink::is_transport_dead) {
                        link = None;
                    }
                    if link.is_none() {
                        match UsbHciLink::open_external(
                            &config_dir,
                            Arc::clone(&stop),
                            &cancel,
                            Some(deadline),
                        ) {
                            Ok(l) => link = Some(l),
                            Err(e) => {
                                let _ = reply.send(Err(e));
                                continue;
                            }
                        }
                    }
                    let Some(addr_le) = parse_bd_addr_le(&address) else {
                        let _ = reply.send(Err("无效的蓝牙设备地址".to_string()));
                        continue;
                    };
                    let mut store = match BleBondStore::load(&bond_path) {
                        Ok(s) => s,
                        Err(e) => {
                            let _ = reply.send(Err(format!(
                                "读取 BLE 配对库失败，已阻止覆盖现有记录：{e}"
                            )));
                            continue;
                        }
                    };
                    let l = link.as_ref().unwrap();
                    let is_random = address_type.eq_ignore_ascii_case("random");
                    let addr_upper = address.to_ascii_uppercase();
                    let existing_bond = store.bonds.get(&addr_upper).cloned();
                    let mut repaired_bond: Option<(String, u16, String)> = None;
                    // On explicit user pairing/connect, retry once if a stale bond is rejected
                    // with HCI 0x06 (PIN/Key Missing — many remotes ignore SMP PairingReq on a
                    // link that already failed LL_ENC_REQ!) or if the air link fails to sync (0x3E).
                    let mut skip_saved_enc = false;
                    let mut final_setup: Result<(u16, SmpJustWorksInitiator, DiscoveredGatt), String> =
                        Err("连接请求已超时取消".to_string());
                    for connect_try in 0..3 {
                        if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                            final_setup = Err("连接请求已超时取消".to_string());
                            break;
                        }
                        let mrand = match l.generate_mrand() {
                            Ok(m) => m,
                            Err(e) => {
                                final_setup = Err(e);
                                break;
                            }
                        };
                        let mut smp = SmpJustWorksInitiator::new(
                            0x00,
                            l.local_bd_addr,
                            u8::from(is_random),
                            addr_le,
                            mrand,
                        );
                        repaired_bond = None;
                        let ch = match l.le_connect(addr_le, is_random, &cancel, Some(deadline)) {
                            Ok(c) => c,
                            Err(e) => {
                                final_setup = Err(e);
                                break;
                            }
                        };
                        let mut conn_guard = PendingConnGuard::new(l, ch);
                        let mut retry_fresh_link = false;
                        let setup_res = (|| -> Result<DiscoveredGatt, String> {
                            if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                                return Err("连接请求已超时取消".to_string());
                            }
                            let use_saved = !skip_saved_enc
                                && existing_bond.as_ref().is_some_and(|b| !b.ltk_hex.is_empty());
                            if use_saved {
                                if let Some(ref b) = existing_bond {
                                    if let Err(e) = l.start_saved_encryption(
                                        conn_guard.handle(),
                                        b,
                                        &cancel,
                                        Some(deadline),
                                    ) {
                                        l.diag.line(&format!(
                                            "pairing {address}: saved encryption failed ({e}), retrying on fresh link"
                                        ));
                                        if e.contains("status=0x06") {
                                            skip_saved_enc = true;
                                        }
                                        if connect_try < 2
                                            && (e.contains("status=0x06")
                                                || e == ENCRYPTION_LINK_LOST)
                                        {
                                            retry_fresh_link = true;
                                        }
                                        return Err(e);
                                    }
                                }
                            }
                            // Bond up front like an Android TV host when we hold no valid key yet.
                            if !use_saved && !matches!(smp.phase, SmpPhase::Encrypted | SmpPhase::Bonded) {
                                match l.run_justworks_pairing(
                                    conn_guard.handle(),
                                    &mut smp,
                                    &mut repaired_bond,
                                    5000,
                                    &cancel,
                                    Some(deadline),
                                ) {
                                    Ok(()) => l.diag.line(&format!(
                                        "pairing {address}: bonded up front (key stored: {})",
                                        repaired_bond.is_some()
                                    )),
                                    Err(e) => {
                                        if connect_try < 2 && e == ENCRYPTION_LINK_LOST {
                                            retry_fresh_link = true;
                                            return Err(e);
                                        }
                                        l.diag.line(&format!(
                                            "pairing {address}: up-front bonding failed, continuing unencrypted: {e}"
                                        ));
                                    }
                                }
                            }
                            if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                                return Err("连接请求已超时取消".to_string());
                            }
                            discover_hid_and_voice_gatt(
                                l,
                                conn_guard.handle(),
                                &mut smp,
                                &cancel,
                                Some(deadline),
                                None,
                            )
                        })();
                        match setup_res {
                            Ok(g) => {
                                let live_h = conn_guard.disarm();
                                final_setup = Ok((live_h, smp, g));
                                break;
                            }
                            Err(e) => {
                                drop(conn_guard);
                                if retry_fresh_link && Instant::now() < deadline {
                                    thread::sleep(Duration::from_millis(160));
                                    continue;
                                }
                                final_setup = Err(e);
                                break;
                            }
                        }
                    }
                    let (ch, smp, gatt) = match final_setup {
                        Ok(tuple) => tuple,
                        Err(e) => {
                            if l.is_transport_dead() {
                                link = None;
                            }
                            let _ = reply.send(Err(e));
                            continue;
                        }
                    };
                    let mut conn_guard = PendingConnGuard::new(l, ch);
                    if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                        drop(conn_guard);
                        let _ = reply.send(Err("连接请求已超时取消".to_string()));
                        continue;
                    }
                    let (_, pnp_vid, pnp_pid, _) = parse_pnp_id(&gatt.pnp_raw);
                    let (vid, pid) = if pnp_vid != 0 || pnp_pid != 0 {
                        (pnp_vid, pnp_pid)
                    } else {
                        fallback_ble_pair(&address)
                    };
                    let Some((session, voice_ready)) =
                        build_ble_session(&gatt, use_remote_mic, toggle_mode, l, conn_guard.handle())
                    else {
                        drop(conn_guard);
                        let _ = reply.send(Err("无法解析 BLE 遥控器按键表".into()));
                        continue;
                    };
                    let voice_proto = session.voice_protocol().map(|p| p.as_str().to_string());
                    if !session.has_subscribed_key_channel(
                        &gatt.subscribed_report_ids,
                        gatt.hid_cccd_subscribed,
                    ) {
                        drop(conn_guard);
                        let _ = reply.send(Err(
                            "BLE 遥控器按键通知通道订阅失败（未订阅到任何有效按键报告）"
                                .to_string(),
                        ));
                        continue;
                    }

                    let now_ms = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .map(|d| d.as_millis() as u64)
                        .unwrap_or(0);
                    let prev = store.bonds.get(&addr_upper);
                    let (ltk_hex, ediv, rand_hex) = match gatt.new_bond.or(repaired_bond) {
                        Some(b) => b,
                        None => (
                            prev.map(|p| p.ltk_hex.clone()).unwrap_or_default(),
                            prev.map(|p| p.ediv).unwrap_or(0),
                            prev.map(|p| p.rand_hex.clone()).unwrap_or_default(),
                        ),
                    };
                    let rec = BleBondRecord {
                        address: addr_upper.clone(),
                        address_type: if is_random { "random" } else { "public" }.into(),
                        name,
                        vendor: vid,
                        product: pid,
                        ltk_hex,
                        ediv,
                        rand_hex,
                        voice_protocol: voice_proto,
                        last_used_ms: now_ms,
                        gatt_layout: Some(gatt.layout.clone()),
                    };
                    store.upsert(rec.clone());
                    if let Err(err) = store.save(&bond_path) {
                        drop(conn_guard);
                        let _ = reply.send(Err(format!("保存 BLE 配对密钥失败：{err}")));
                        continue;
                    }
                    if cancel.load(Ordering::Acquire) || Instant::now() >= deadline {
                        drop(conn_guard);
                        let _ = reply.send(Err("连接请求已超时取消".to_string()));
                        continue;
                    }

                    let live_ch = conn_guard.disarm();
                    let _ = gatt.hid_cccd_subscribed;
                    let peer_sid = ble_peer_source_id(&rec.address);
                    user_disconnected = false;
                    preferred_address = Some(rec.address.clone());
                    l.diag.line(&format!(
                        "connected {} {vid:04X}:{pid:04X} session={} voice_ready={voice_ready} (pairing)",
                        rec.address,
                        session.kind()
                    ));
                    active_conn = Some(ActiveBleConn {
                        handle: live_ch,
                        address: rec.address.clone(),
                        vid,
                        pid,
                        voice_ready,
                        report_handles: gatt.report_handles,
                        session,
                        smp,
                        fiber0d_tail_deadline: None,
                        battery_handle: gatt.layout.battery_handle,
                        battery_reread_at: battery_reread_at(gatt.battery, gatt.layout.battery_handle),
                        battery_reads: 0,
                        battery_read_pending: false,
                        trace: NotifyTrace::new(l.diag.clone()),
                    });
                    on_event(
                        &peer_sid,
                        SourceEvent::StatusChanged(SourceStatus {
                            source_id: peer_sid.clone(),
                            transport: TransportKind::BleDirect,
                            keys: ChannelHealth::Ready,
                            voice: if voice_ready {
                                ChannelHealth::Ready
                            } else {
                                ChannelHealth::NotApplicable
                            },
                            exclusive_keys: true,
                        }),
                    );
                    if let Some(p) = gatt.battery {
                        on_event(&peer_sid, SourceEvent::Battery(p));
                    }
                    let _ = reply.send(Ok(rec));
                }
                CollectorCmd::Disconnect => {
                    user_disconnected = true;
                    let tore_down = teardown_active_conn(
                        &mut active_conn,
                        link.as_ref(),
                        true,
                        "已手动断开 BLE 遥控器连接。".into(),
                        &on_event,
                    );
                    if !tore_down {
                        on_event(
                            BLE_SOURCE_ID,
                            SourceEvent::StatusChanged(SourceStatus {
                                source_id: BLE_SOURCE_ID.to_string(),
                                transport: TransportKind::BleDirect,
                                keys: ChannelHealth::Unavailable {
                                    code: HealthCode::WaitingForDevice,
                                    hint: "已手动断开 BLE 遥控器连接。".into(),
                                },
                                voice: ChannelHealth::NotApplicable,
                                exclusive_keys: false,
                            }),
                        );
                    }
                }
                CollectorCmd::SetToggleMode(toggle) => {
                    toggle_mode = toggle;
                    if let Some(conn) = active_conn.as_mut() {
                        match &mut conn.session {
                            ActiveBleSession::Fiber0d { session, .. } => {
                                session.set_toggle_mode(toggle);
                            }
                            ActiveBleSession::Atv { voice, .. } => {
                                voice.set_toggle_mode(toggle);
                            }
                            // The remote starts/stops the mSBC stream itself: always Hold.
                            ActiveBleSession::Generic(_) | ActiveBleSession::HidMsbc(_) => {}
                            ActiveBleSession::Sbc3Mode { voice, .. } => {
                                voice.set_toggle_mode(toggle);
                            }
                        }
                    }
                }
                CollectorCmd::SetUseRemoteMic(enabled) => {
                    use_remote_mic = enabled;
                    if let (Some(l), Some(conn)) = (link.as_ref(), active_conn.as_mut()) {
                        let peer_sid = ble_peer_source_id(&conn.address);
                        match &mut conn.session {
                            ActiveBleSession::Fiber0d {
                                session,
                                cmd_handle,
                                cmd_props,
                            } => {
                                let ev = session.set_use_remote_mic(enabled);
                                if let Some(h) = *cmd_handle {
                                    for c in &ev.commands {
                                        let (pdu, _) = encode_fiber0d_cmd_write(h, *cmd_props, c);
                                        let _ = l.send_att(conn.handle, &pdu);
                                    }
                                }
                                if !enabled {
                                    conn.fiber0d_tail_deadline = None;
                                }
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            ActiveBleSession::Atv {
                                voice, tx_handle, ..
                            } => {
                                let ev = voice.set_use_remote_mic(enabled);
                                for c in &ev.commands {
                                    let _ = l.send_att(
                                        conn.handle,
                                        &encode_att_write_cmd(*tx_handle, c),
                                    );
                                }
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            ActiveBleSession::HidMsbc(session) => {
                                let ev = session.set_use_remote_mic(enabled);
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            ActiveBleSession::Sbc3Mode { voice, .. } => {
                                let ev = voice.set_use_remote_mic(enabled);
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            ActiveBleSession::Generic(_) => {}
                        }
                    }
                }
                CollectorCmd::SetPreferredAddress(addr) => {
                    let normalized = addr
                        .map(|a| a.trim().to_ascii_uppercase())
                        .filter(|a| !a.is_empty());
                    if let Some(ref target) = normalized {
                        if let Ok(mut store) = BleBondStore::load(&bond_path) {
                            if let Some(rec) = store.bonds.get_mut(target) {
                                rec.last_used_ms = std::time::SystemTime::now()
                                    .duration_since(std::time::UNIX_EPOCH)
                                    .map(|d| d.as_millis() as u64)
                                    .unwrap_or(0);
                                let _ = store.save(&bond_path);
                            }
                        }
                    }
                    // Only the remote in use stays connected: switching to another BLE remote or
                    // to a non-BLE one (no preferred address) ends the current link.
                    let should_switch = match (&normalized, &active_conn) {
                        (Some(target), Some(conn)) => !conn.address.eq_ignore_ascii_case(target),
                        (None, Some(_)) => true,
                        _ => false,
                    };
                    preferred_address = normalized;
                    if should_switch {
                        let hint = if preferred_address.as_ref().is_some_and(|t| {
                            BleBondStore::load(&bond_path)
                                .ok()
                                .is_some_and(|s| s.bonds.contains_key(t))
                        }) {
                            "正在切换到新的 BLE 遥控器…".to_string()
                        } else if preferred_address.is_none() {
                            "已切换到其他遥控器，蓝牙遥控器已断开。".to_string()
                        } else {
                            "已断开旧 BLE 遥控器，请配对并连接当前选中的 BLE 遥控器。".to_string()
                        };
                        let _ = teardown_active_conn(
                            &mut active_conn,
                            link.as_ref(),
                            true,
                            hint,
                            &on_event,
                        );
                        user_disconnected = false;
                        last_auto_try = Instant::now() - Duration::from_secs(10);
                    }
                }
                CollectorCmd::SetVoice(active) => {
                    if let (Some(l), Some(conn)) = (link.as_ref(), active_conn.as_mut()) {
                        let peer_sid = ble_peer_source_id(&conn.address);
                        match &mut conn.session {
                            ActiveBleSession::Fiber0d {
                                session,
                                cmd_handle,
                                cmd_props,
                            } => {
                                let ev = if active {
                                    let mut pkt = [0u8; 20];
                                    pkt[0] = 0x82;
                                    pkt[1] = 0x03;
                                    pkt[2] = 1;
                                    session.feed(FIBER0D_VOICE_KEY_REPORT, &pkt)
                                } else {
                                    let mut stop_ev = session.stop_voice();
                                    let fin_ev = session.finish_voice();
                                    if fin_ev.voice.is_some() {
                                        stop_ev.voice = fin_ev.voice;
                                    }
                                    conn.fiber0d_tail_deadline = None;
                                    stop_ev
                                };
                                if let Some(h) = *cmd_handle {
                                    for c in &ev.commands {
                                        let (pdu, _) = encode_fiber0d_cmd_write(h, *cmd_props, c);
                                        let _ = l.send_att(conn.handle, &pdu);
                                    }
                                }
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            ActiveBleSession::Atv {
                                voice, tx_handle, ..
                            } => {
                                let ev = if active {
                                    voice.on_ctl(&[0x08])
                                } else {
                                    voice.stop_voice()
                                };
                                for c in &ev.commands {
                                    let _ = l.send_att(
                                        conn.handle,
                                        &encode_att_write_cmd(*tx_handle, c),
                                    );
                                }
                                emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                            }
                            // The host cannot open this remote's microphone; it can only end the
                            // utterance (time limit / app stop).
                            ActiveBleSession::HidMsbc(session) => {
                                if !active {
                                    let ev = session.finish_voice();
                                    emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                                }
                            }
                            ActiveBleSession::Sbc3Mode { voice, .. } => {
                                if !active {
                                    let ev = voice.finish_voice();
                                    emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                                }
                            }
                            ActiveBleSession::Generic(_) => {}
                        }
                    }
                }
            }
        }

        // 2. Drain live ACL notifications, SMP bonding keys, Hold voice tail & HCI disconnect events
        let mut transport_lost = false;
        let mut peer_disconnected = false;
        if let (Some(l), Some(conn)) = (link.as_ref(), active_conn.as_mut()) {
            let peer_sid = ble_peer_source_id(&conn.address);
            conn.trace.flush_stale(Instant::now());
            if let (Some(at), Some(h)) = (conn.battery_reread_at, conn.battery_handle) {
                if Instant::now() >= at && !conn.battery_read_pending {
                    conn.battery_reread_at = None;
                    conn.battery_reads += 1;
                    conn.battery_read_pending =
                        l.send_att(conn.handle, &[ATT_OP_READ_REQ, (h & 0xFF) as u8, (h >> 8) as u8]).is_ok();
                }
            }
            if let ActiveBleSession::HidMsbc(session) = &mut conn.session {
                let ev = session.tick(session_ms());
                if !ev.is_empty() {
                    emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                }
            }
            if let ActiveBleSession::Sbc3Mode { voice, .. } = &mut conn.session {
                let ev = voice.tick(session_ms());
                if !ev.is_empty() {
                    emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                }
            }
            if let ActiveBleSession::Atv { voice, tx_handle, .. } = &mut conn.session {
                // MIC_EXTEND keeps a v1.0 stream open past the remote's ~60 s limit.
                for c in &voice.tick(session_ms()).commands {
                    let _ = l.send_att(conn.handle, &encode_att_write_cmd(*tx_handle, c));
                }
            }
            if let Some(deadline) = conn.fiber0d_tail_deadline {
                if Instant::now() >= deadline {
                    conn.fiber0d_tail_deadline = None;
                    if let ActiveBleSession::Fiber0d { session, .. } = &mut conn.session {
                        let ev = session.finish_voice();
                        emit_ble_events(&peer_sid, conn.vid, conn.pid, ev, None, &on_event);
                    }
                }
            }

            loop {
                match l.evt_rx.try_recv() {
                    Ok(evt) => {
                        if evt.len() >= 5 && evt[0] == HCI_EVT_DISCONN_COMPLETE {
                            let h = u16::from_le_bytes([evt[3], evt[4]]) & 0x0FFF;
                            if h == conn.handle {
                                peer_disconnected = true;
                                // 0x13 = remote ended (sleep), 0x08 = supervision timeout (range).
                                l.diag.line(&format!(
                                    "disconnected {} reason=0x{:02X}",
                                    conn.address,
                                    evt.get(5).copied().unwrap_or(0)
                                ));
                            }
                        } else if evt.len() >= 6 && evt[0] == HCI_EVT_ENCRYPTION_CHANGE {
                            let h = u16::from_le_bytes([evt[3], evt[4]]) & 0x0FFF;
                            if h == conn.handle {
                                let _ = conn.smp.on_encryption_change(evt[2], evt[5]);
                            }
                        } else if evt.len() >= 12 && evt[0] == HCI_EVT_LE_META && evt[2] == 0x03 {
                            // LE Connection Update Complete: record what the remote accepted.
                            let interval = u16::from_le_bytes([evt[6], evt[7]]);
                            let latency = u16::from_le_bytes([evt[8], evt[9]]);
                            l.diag.line(&format!(
                                "conn update status=0x{:02X} interval={:.2}ms latency={latency}",
                                evt[3],
                                f32::from(interval) * 1.25
                            ));
                        }
                    }
                    Err(mpsc::TryRecvError::Empty) => break,
                    Err(mpsc::TryRecvError::Disconnected) => {
                        transport_lost = true;
                        break;
                    }
                }
            }

            if !peer_disconnected && !transport_lost {
                match l.acl_rx.recv_timeout(Duration::from_millis(25)) {
                    Ok(acl) if acl.len() >= 9 => {
                        let h = u16::from_le_bytes([acl[0], acl[1]]) & 0x0FFF;
                        let cid = u16::from_le_bytes([acl[6], acl[7]]);
                        if h == conn.handle && cid == L2CAP_CID_SMP {
                            static NEVER_CANCEL: AtomicBool = AtomicBool::new(false);
                            let mut bond_out = None;
                            if l.process_smp_pdu(
                                conn.handle,
                                &acl[8..],
                                &mut conn.smp,
                                &mut bond_out,
                                &NEVER_CANCEL,
                                None,
                            )
                            .is_ok()
                            {
                                if let Some((ltk_hex, ediv, rand_hex)) = bond_out {
                                    let save_res = BleBondStore::load(&bond_path).and_then(|mut store| {
                                        let Some(rec) = store.bonds.get_mut(conn.address.as_str()) else {
                                            return Err(HciError::Io(
                                                "未找到对应的 BLE 配对记录，无法更新密钥".to_string(),
                                            ));
                                        };
                                        rec.ltk_hex = ltk_hex;
                                        rec.ediv = ediv;
                                        rec.rand_hex = rand_hex;
                                        store.save(&bond_path)?;
                                        Ok(())
                                    });
                                    if let Err(err) = save_res {
                                        on_event(
                                            &peer_sid,
                                            SourceEvent::StatusChanged(SourceStatus {
                                                source_id: peer_sid.clone(),
                                                transport: TransportKind::BleDirect,
                                                keys: ChannelHealth::Degraded {
                                                    code: HealthCode::IoError,
                                                    hint: format!("更新 BLE 配对密钥失败：{err}"),
                                                },
                                                voice: if conn.voice_ready {
                                                    ChannelHealth::Ready
                                                } else {
                                                    ChannelHealth::NotApplicable
                                                },
                                                exclusive_keys: true,
                                            }),
                                        );
                                    }
                                }
                            }
                        } else if h == conn.handle
                            && cid == L2CAP_CID_ATT
                            && conn.battery_read_pending
                            && matches!(acl.get(8), Some(&ATT_OP_READ_RSP) | Some(&ATT_OP_ERROR_RSP))
                        {
                            // The answer to the battery re-read sent above.
                            conn.battery_read_pending = false;
                            let level = (acl[8] == ATT_OP_READ_RSP)
                                .then(|| acl.get(9).copied())
                                .flatten()
                                .filter(|&p| (1..=100).contains(&p));
                            l.diag.line(&format!("battery re-read {}: {level:?}", conn.battery_reads));
                            match level {
                                Some(p) => on_event(&peer_sid, SourceEvent::Battery(p)),
                                None if conn.battery_reads < BATTERY_REREADS => {
                                    conn.battery_reread_at = Some(Instant::now() + BATTERY_REREAD_DELAY);
                                }
                                None => {}
                            }
                        } else if h == conn.handle && cid == L2CAP_CID_ATT {
                            if let Ok((val_h, payload)) = parse_att_notification(&acl[8..]) {
                                conn.trace.record(
                                    val_h,
                                    conn.report_handles.get(&val_h).copied(),
                                    payload,
                                    Instant::now(),
                                );
                                if conn.battery_handle == Some(val_h) {
                                    if let Some(&p) = payload.first().filter(|&&p| (1..=100).contains(&p)) {
                                        on_event(&peer_sid, SourceEvent::Battery(p));
                                    }
                                } else {
                                    match &mut conn.session {
                                        ActiveBleSession::Fiber0d {
                                            session,
                                            cmd_handle,
                                            cmd_props,
                                        } => {
                                            if let Some(&rid) = conn.report_handles.get(&val_h) {
                                                let ev = session.feed(rid, payload);
                                                if let Some(ch_h) = *cmd_handle {
                                                    for c in &ev.commands {
                                                        let (pdu, is_req) =
                                                            encode_fiber0d_cmd_write(ch_h, *cmd_props, c);
                                                        l.diag.line(&format!(
                                                            "fiber0d tx {} op={} props={:?} (after rid={rid} {})",
                                                            hex_prefix(c, c.len()),
                                                            if is_req { "req" } else { "cmd" },
                                                            cmd_props.map(|p| format!("0x{p:02X}")),
                                                            hex_prefix(payload, 3)
                                                        ));
                                                        let _ = l.send_att(conn.handle, &pdu);
                                                    }
                                                }
                                                if session.ending && conn.fiber0d_tail_deadline.is_none() {
                                                    conn.fiber0d_tail_deadline = Some(
                                                        Instant::now()
                                                            + Duration::from_millis(FIBER0D_VOICE_TAIL_MS),
                                                    );
                                                } else if !session.ending {
                                                    conn.fiber0d_tail_deadline = None;
                                                }
                                                emit_ble_events(
                                                    &peer_sid,
                                                    conn.vid,
                                                    conn.pid,
                                                    ev,
                                                    Some((rid, payload)),
                                                    &on_event,
                                                );
                                            }
                                        }
                                        ActiveBleSession::Atv {
                                            hid,
                                            voice,
                                            tx_handle,
                                            rx_handle,
                                            ctl_handle,
                                        } => {
                                            if val_h == *rx_handle {
                                                let ev = voice.on_rx(payload);
                                                emit_ble_events(
                                                    &peer_sid, conn.vid, conn.pid, ev, None, &on_event,
                                                );
                                            } else if val_h == *ctl_handle {
                                                let ev = voice.on_ctl(payload);
                                                for c in &ev.commands {
                                                    let _ = l.send_att(
                                                        conn.handle,
                                                        &encode_att_write_cmd(*tx_handle, c),
                                                    );
                                                }
                                                emit_ble_events(
                                                    &peer_sid, conn.vid, conn.pid, ev, None, &on_event,
                                                );
                                            } else if let Some(&rid) = conn.report_handles.get(&val_h) {
                                                let ev = hid.feed(rid, payload);
                                                emit_ble_events(
                                                    &peer_sid,
                                                    conn.vid,
                                                    conn.pid,
                                                    ev,
                                                    Some((rid, payload)),
                                                    &on_event,
                                                );
                                            }
                                        }
                                        ActiveBleSession::HidMsbc(session) => {
                                            if let Some(&rid) = conn.report_handles.get(&val_h) {
                                                let ev = session.feed(rid, payload, session_ms());
                                                // Audio reports never carry keys: skip raw capture.
                                                let raw = (!HID_MSBC_AUDIO_REPORTS.contains(&rid))
                                                    .then_some((rid, payload));
                                                emit_ble_events(
                                                    &peer_sid, conn.vid, conn.pid, ev, raw, &on_event,
                                                );
                                            }
                                        }
                                        ActiveBleSession::Sbc3Mode { hid, voice, voice_handle } => {
                                            if val_h == *voice_handle {
                                                let ev = voice.feed(payload, session_ms());
                                                emit_ble_events(
                                                    &peer_sid, conn.vid, conn.pid, ev, None, &on_event,
                                                );
                                            } else if let Some(&rid) = conn.report_handles.get(&val_h) {
                                                let ev = hid.feed(rid, payload);
                                                emit_ble_events(
                                                    &peer_sid,
                                                    conn.vid,
                                                    conn.pid,
                                                    ev,
                                                    Some((rid, payload)),
                                                    &on_event,
                                                );
                                            }
                                        }
                                        ActiveBleSession::Generic(hid) => {
                                            if let Some(&rid) = conn.report_handles.get(&val_h) {
                                                let ev = hid.feed(rid, payload);
                                                emit_ble_events(
                                                    &peer_sid,
                                                    conn.vid,
                                                    conn.pid,
                                                    ev,
                                                    Some((rid, payload)),
                                                    &on_event,
                                                );
                                            }
                                        }
                                    }
                                }
                            } else if matches!(conn.session, ActiveBleSession::Fiber0d { .. }) {
                                match acl.get(8).copied() {
                                    Some(ATT_OP_WRITE_RSP) => {
                                        l.diag.line("fiber0d write rsp ok");
                                    }
                                    Some(ATT_OP_ERROR_RSP) if acl.len() >= 13 => {
                                        let req_op = acl[9];
                                        let err_h = u16::from_le_bytes([acl[10], acl[11]]);
                                        let err_code = acl[12];
                                        l.diag.line(&format!(
                                            "fiber0d att err req=0x{req_op:02X} h=0x{err_h:04X} err=0x{err_code:02X}"
                                        ));
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    Ok(_) | Err(mpsc::RecvTimeoutError::Timeout) => {}
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        transport_lost = true;
                    }
                }
            }
        }
        // A dongle that stopped answering ends the session instead of being retried.
        if active_conn.is_some() && link.as_ref().is_some_and(|l| l.wedged.load(Ordering::Acquire)) {
            transport_lost = true;
        }
        if transport_lost {
            let _ = teardown_active_conn(
                &mut active_conn,
                None,
                false,
                "USB 蓝牙棒已拔出或断开，请重新插入蓝牙棒。".into(),
                &on_event,
            );
            link = None;
            continue;
        }
        if peer_disconnected {
            let _ = teardown_active_conn(
                &mut active_conn,
                None,
                false,
                "BLE 遥控器已断开，按遥控器任意键唤醒或重新连接。".into(),
                &on_event,
            );
            continue;
        }
        if active_conn.is_some() {
            continue;
        }
        // Also detect USB dongle removal while idle so stale links are cleared immediately!
        if link.as_ref().is_some_and(UsbHciLink::is_transport_dead) {
            link = None;
        }
        // No BLE remote in use: talk to no remote and give the dongle back once the user's last
        // scan/connect is a minute old.
        if preferred_address.is_none()
            && link.is_some()
            && last_user_op.is_none_or(|t| t.elapsed() >= Duration::from_secs(60))
        {
            if let Some(l) = link.as_ref() {
                l.diag.line("dongle released: no BLE remote in use");
            }
            link = None;
        }
        {
            // Auto-reconnect only the remote in use; with none in use, no remote is contacted.
            if preferred_address.is_some()
                && !user_disconnected
                && last_auto_try.elapsed() >= AUTO_RECONNECT_TRY
            {
                last_auto_try = Instant::now();
                if let Ok(store) = BleBondStore::load(&bond_path) {
                    let chosen =
                        select_auto_reconnect_target(preferred_address.as_deref(), &store.bonds);
                    if let Some(rec) = chosen {
                        let no_cancel = AtomicBool::new(false);
                        let auto_deadline = Instant::now() + Duration::from_secs(18);
                        // After the dongle stopped answering, reopen it only on the back-off
                        // schedule; every failed reopen aborts another transfer on the bus.
                        if link.is_none() && dongle_backoff_remaining().is_none() {
                            if let Ok(l) = UsbHciLink::open_external(
                                &config_dir,
                                Arc::clone(&stop),
                                &no_cancel,
                                Some(auto_deadline),
                            ) {
                                link = Some(l);
                            }
                        }
                        if let (Some(l), Some(addr_le)) =
                            (link.as_ref(), parse_bd_addr_le(&rec.address))
                        {
                            let is_random = rec.address_type.eq_ignore_ascii_case("random");
                            let Ok(mrand) = l.generate_mrand() else {
                                if l.is_transport_dead() {
                                    link = None;
                                }
                                continue;
                            };
                            let mut smp = SmpJustWorksInitiator::new(
                                0x00,
                                l.local_bd_addr,
                                u8::from(is_random),
                                addr_le,
                                mrand,
                            );
                            let mut repaired_bond: Option<(String, u16, String)> = None;
                            let attempt_started = Instant::now();
                            auto_tries += 1;
                            let Ok(ch) = l.le_connect(
                                addr_le,
                                is_random,
                                &no_cancel,
                                Some(auto_deadline.min(attempt_started + AUTO_RECONNECT_TRY)),
                            ) else {
                                // The first misses after losing the remote, then a count now and
                                // then: shows how long a reconnect waited for the remote.
                                if auto_tries <= 3 || auto_tries % 60 == 0 {
                                    l.diag.line(&format!(
                                        "auto-reconnect {} try {auto_tries}: no answer in {} ms",
                                        rec.address,
                                        attempt_started.elapsed().as_millis()
                                    ));
                                }
                                if l.is_transport_dead() {
                                    link = None;
                                }
                                continue;
                            };
                            let mut conn_guard = Some(PendingConnGuard::new(l, ch));
                            let gatt_res = (|| -> Result<DiscoveredGatt, String> {
                                let saved = if rec.ltk_hex.is_empty() {
                                    Ok(())
                                } else {
                                    l.start_saved_encryption(
                                        conn_guard.as_ref().unwrap().handle(),
                                        &rec,
                                        &no_cancel,
                                        Some(auto_deadline),
                                    )
                                };
                                if let Err(e) = saved {
                                    l.diag.line(&format!(
                                        "auto-reconnect {} saved encryption failed: {e}",
                                        rec.address
                                    ));
                                    // Pair again ONLY when the remote explicitly refused the saved
                                    // key (HCI status 0x06 = PIN or Key Missing); transient link
                                    // drops, timeouts, or LL collisions retry the connection right away.
                                    if !e.contains("status=0x06") {
                                        return Err(e);
                                    }
                                    // Drop the link that just failed LL_ENC_REQ(0x06) and open a
                                    // fresh LE connection before running SMP Pairing Request;
                                    // remotes like Chromecast (18D1:9450) ignore SMP on a link
                                    // whose encryption already failed with 0x06.
                                    drop(conn_guard.take());
                                    std::thread::sleep(Duration::from_millis(160));
                                    let fresh_ch = l
                                        .le_connect(
                                            addr_le,
                                            is_random,
                                            &no_cancel,
                                            Some(auto_deadline),
                                        )
                                        .map_err(|err| err.to_string())?;
                                    conn_guard = Some(PendingConnGuard::new(l, fresh_ch));
                                    let fresh_mrand =
                                        l.generate_mrand().map_err(|err| err.to_string())?;
                                    smp = SmpJustWorksInitiator::new(
                                        0x00,
                                        l.local_bd_addr,
                                        u8::from(is_random),
                                        addr_le,
                                        fresh_mrand,
                                    );
                                    l.run_justworks_pairing(
                                        conn_guard.as_ref().unwrap().handle(),
                                        &mut smp,
                                        &mut repaired_bond,
                                        5000,
                                        &no_cancel,
                                        Some(auto_deadline),
                                    )?;
                                }
                                discover_hid_and_voice_gatt(
                                    l,
                                    conn_guard.as_ref().unwrap().handle(),
                                    &mut smp,
                                    &no_cancel,
                                    Some(auto_deadline),
                                    rec.gatt_layout.as_ref(),
                                )
                            })();
                            if let Err(e) = &gatt_res {
                                // The remote was awake (it connected): retry right away.
                                l.diag.line(&format!(
                                    "auto-reconnect {} failed after {} ms: {e}",
                                    rec.address,
                                    attempt_started.elapsed().as_millis()
                                ));
                                last_auto_try = Instant::now() - AUTO_RECONNECT_TRY + Duration::from_millis(500);
                            }
                            if let Ok(gatt) = gatt_res {
                                let Some(mut conn_guard) = conn_guard.take() else {
                                    continue;
                                };
                                let (_, pnp_vid, pnp_pid, _) = parse_pnp_id(&gatt.pnp_raw);
                                let (vid, pid) = if pnp_vid != 0 || pnp_pid != 0 {
                                    (pnp_vid, pnp_pid)
                                } else {
                                    fallback_ble_pair(&rec.address)
                                };
                                let session_opt = build_ble_session(
                                    &gatt,
                                    use_remote_mic,
                                    toggle_mode,
                                    l,
                                    conn_guard.handle(),
                                );
                                if let Some((sess, voice_ready)) = session_opt {
                                    if !sess.has_subscribed_key_channel(
                                        &gatt.subscribed_report_ids,
                                        gatt.hid_cccd_subscribed,
                                    ) {
                                        drop(conn_guard);
                                        continue;
                                    }
                                    let peer_sid = ble_peer_source_id(&rec.address);
                                    let mut bond_save_err: Option<String> = None;
                                    if let Some((ltk_hex, ediv, rand_hex)) =
                                        gatt.new_bond.or(repaired_bond)
                                    {
                                        let save_res =
                                            BleBondStore::load(&bond_path).and_then(|mut st| {
                                                let Some(r) =
                                                    st.bonds.get_mut(rec.address.as_str())
                                                else {
                                                    return Err(HciError::Io(
                                                        "未找到对应的 BLE 配对记录，无法更新修复密钥"
                                                            .to_string(),
                                                    ));
                                                };
                                                r.ltk_hex = ltk_hex;
                                                r.ediv = ediv;
                                                r.rand_hex = rand_hex;
                                                st.save(&bond_path)?;
                                                Ok(())
                                            });
                                        if let Err(err) = save_res {
                                            bond_save_err = Some(err.to_string());
                                        }
                                    }
                                    // Record a protocol recognized after pairing (e.g. built in by
                                    // a later version) so the app can adopt it for this remote.
                                    let detected =
                                        sess.voice_protocol().map(|p| p.as_str().to_string());
                                    let new_protocol =
                                        detected.is_some() && detected != rec.voice_protocol;
                                    if new_protocol || !gatt.from_cache {
                                        if let Ok(mut st) = BleBondStore::load(&bond_path) {
                                            if let Some(r) = st.bonds.get_mut(rec.address.as_str()) {
                                                if new_protocol {
                                                    r.voice_protocol = detected;
                                                }
                                                // Fresh full discovery: cache it for the next wake-up.
                                                if !gatt.from_cache {
                                                    r.gatt_layout = Some(gatt.layout.clone());
                                                }
                                                let _ = st.save(&bond_path);
                                            }
                                        }
                                    }
                                    l.diag.line(&format!(
                                        "auto-reconnect {} ready in {} ms (cached layout: {}, try {auto_tries})",
                                        rec.address,
                                        attempt_started.elapsed().as_millis(),
                                        gatt.from_cache
                                    ));
                                    auto_tries = 0;
                                    let live_ch = conn_guard.disarm();
                                    l.diag.line(&format!(
                                        "connected {} {vid:04X}:{pid:04X} session={} voice_ready={voice_ready} (auto-reconnect)",
                                        rec.address,
                                        sess.kind()
                                    ));
                                    active_conn = Some(ActiveBleConn {
                                        handle: live_ch,
                                        address: rec.address.clone(),
                                        vid,
                                        pid,
                                        voice_ready,
                                        report_handles: gatt.report_handles,
                                        session: sess,
                                        smp,
                                        fiber0d_tail_deadline: None,
                                        battery_handle: gatt.layout.battery_handle,
                                        battery_reread_at: battery_reread_at(gatt.battery, gatt.layout.battery_handle),
                                        battery_reads: 0,
                                        battery_read_pending: false,
                                        trace: NotifyTrace::new(l.diag.clone()),
                                    });
                                    on_event(
                                        &peer_sid,
                                        SourceEvent::StatusChanged(SourceStatus {
                                            source_id: peer_sid.clone(),
                                            transport: TransportKind::BleDirect,
                                            keys: if let Some(err) = bond_save_err {
                                                ChannelHealth::Degraded {
                                                    code: HealthCode::IoError,
                                                    hint: format!(
                                                        "BLE 已重连，但保存修复密钥失败：{err}"
                                                    ),
                                                }
                                            } else {
                                                ChannelHealth::Ready
                                            },
                                            voice: if voice_ready {
                                                ChannelHealth::Ready
                                            } else {
                                                ChannelHealth::NotApplicable
                                            },
                                            exclusive_keys: true,
                                        }),
                                    );
                                    if let Some(p) = gatt.battery {
                                        on_event(&peer_sid, SourceEvent::Battery(p));
                                    }
                                }
                            } else if l.is_transport_dead() {
                                drop(conn_guard);
                                link = None;
                            }
                        }
                    }
                }
            }
            thread::sleep(Duration::from_millis(60));
        }
    }
    // Always disconnect any active BLE handle cleanly BEFORE dropping `link` on supervisor shutdown (R5-10)!
    let _ = teardown_active_conn(
        &mut active_conn,
        link.as_ref(),
        true,
        "BLE 后台服务已停止。".into(),
        &on_event,
    );
}

/// Parse ALL batched advertising reports from an HCI LE Advertising Report Meta event (R5-20).
/// Returns `(address_str, addr_type_str, ad_payload_slice, rssi)` for every valid report.
pub fn parse_le_adv_reports(evt: &[u8]) -> Vec<(String, &'static str, &[u8], i8)> {
    let mut out = Vec::new();
    if evt.len() < 4 || evt[0] != HCI_EVT_LE_META || evt[2] != HCI_LE_SUB_ADV_REPORT {
        return out;
    }
    let num_reports = usize::from(evt[3]);
    let mut pos = 4usize;
    for _ in 0..num_reports {
        // Each report: event_type (1) + addr_type (1) + addr (6) + data_len (1) + data (data_len) + rssi (1)
        if pos + 9 > evt.len() {
            break;
        }
        let addr_type = if evt[pos + 1] == 0 { "public" } else { "random" };
        let addr_bytes: [u8; 6] = evt[pos + 2..pos + 8].try_into().unwrap_or([0; 6]);
        let data_len = usize::from(evt[pos + 8]);
        let rssi_idx = pos + 9 + data_len;
        if rssi_idx >= evt.len() {
            break;
        }
        let ad = &evt[pos + 9..rssi_idx];
        let rssi = evt[rssi_idx] as i8;
        out.push((format_bd_addr_le(&addr_bytes), addr_type, ad, rssi));
        pos = rssi_idx + 1;
    }
    out
}

fn emit_ble_events(
    source_id: &str,
    vid: u16,
    pid: u16,
    ev: ReportEvents,
    raw_report: Option<(u8, &[u8])>,
    on_event: &SourcedEventCallback,
) {
    let raw_hex = raw_report.map(|(rid, bytes)| {
        let mut s = String::with_capacity(bytes.len() * 2);
        for b in bytes {
            use std::fmt::Write as _;
            let _ = write!(&mut s, "{b:02x}");
        }
        (rid, s)
    });
    let voice_edges = ev.voice_edges();
    let dropped_frames = ev.dropped_frames;
    for (trigger, down) in ev.keys {
        let parsed = RawKeyPacket::parse_hid_trigger(&trigger);
        let raw_packet = raw_hex.as_ref().map(|(rid, hex)| RawKeyPacket {
            source: "captured".into(),
            transport: "ble_direct".into(),
            vendor: vid,
            product: pid,
            interface: None,
            report_id: Some(*rid),
            usage_page: parsed.map(|(p, _)| p),
            usage: parsed.map(|(_, u)| u),
            press_hex: if down { hex.clone() } else { String::new() },
            release_hex: if !down { hex.clone() } else { String::new() },
        });
        on_event(
            source_id,
            SourceEvent::Key {
                trigger,
                down,
                raw_packet,
            },
        );
    }
    if dropped_frames > 0 {
        on_event(source_id, SourceEvent::VoiceDropped(dropped_frames));
    }
    for edge in voice_edges {
        if edge {
            on_event(source_id, SourceEvent::VoiceStart);
        } else {
            on_event(source_id, SourceEvent::VoiceEnd);
        }
    }
    if !ev.pcm_16k.is_empty() {
        on_event(source_id, SourceEvent::VoicePcm16k(ev.pcm_16k));
    }
}

/// Where the reader threads send answers to the remote.
struct PeerReplyPath<'a> {
    iface: &'a nusb::Interface,
    ep_acl_out: u8,
    cmd_recipient: Recipient,
    iface_num: u8,
    stop: &'a AtomicBool,
    diag: &'a DiagLog,
    att_mtu: &'a AtomicU16,
}

/// Send one HCI command from a reader thread (bounded to 1 s).
fn reply_hci_cmd(iface: &nusb::Interface, recipient: Recipient, iface_num: u8, cmd: &[u8], stop: &AtomicBool) -> bool {
    static NEVER: AtomicBool = AtomicBool::new(false);
    block_on_cancellable_pair(
        iface.control_out(ControlOut {
            control_type: ControlType::Class,
            recipient,
            request: 0x00,
            value: 0x0000,
            index: u16::from(iface_num),
            data: cmd,
        }),
        stop,
        &NEVER,
        Some(Instant::now() + Duration::from_secs(1)),
    )
    .is_some_and(|c| c.into_result().is_ok())
}

/// Send one single-fragment L2CAP PDU from a reader thread (bounded to 1 s).
fn reply_l2cap(path: &PeerReplyPath<'_>, handle: u16, cid: u16, pdu: &[u8]) -> bool {
    static NEVER: AtomicBool = AtomicBool::new(false);
    let mut frame = Vec::with_capacity(8 + pdu.len());
    frame.extend_from_slice(&(handle & 0x0FFF).to_le_bytes());
    frame.extend_from_slice(&((4 + pdu.len()) as u16).to_le_bytes());
    frame.extend_from_slice(&(pdu.len() as u16).to_le_bytes());
    frame.extend_from_slice(&cid.to_le_bytes());
    frame.extend_from_slice(pdu);
    block_on_cancellable_pair(
        path.iface.bulk_out(path.ep_acl_out, frame),
        path.stop,
        &NEVER,
        Some(Instant::now() + Duration::from_secs(1)),
    )
    .is_some_and(|c| c.into_result().is_ok())
}

/// Answer what the remote starts on its own in one reassembled L2CAP PDU: ATT requests and
/// indications (as an empty GATT server) and LE signaling requests (parameter updates are
/// accepted and applied). Runs on the ACL reader so every phase - connect, discovery, pairing,
/// session - answers at once; the packet is still forwarded unchanged.
fn answer_peer_acl(acl: &[u8], path: &PeerReplyPath<'_>) {
    if acl.len() < 9 {
        return;
    }
    let handle = u16::from_le_bytes([acl[0], acl[1]]) & 0x0FFF;
    let cid = u16::from_le_bytes([acl[6], acl[7]]);
    let pdu = &acl[8..];
    if cid == L2CAP_CID_ATT {
        let Some(op) = pdu.first().copied() else {
            return;
        };
        if op == ATT_OP_HANDLE_VALUE_NTF {
            return;
        }
        if let Some(reply) = att_reply_for_peer(pdu) {
            let sent = reply_l2cap(path, handle, L2CAP_CID_ATT, &reply);
            if sent && op == ATT_OP_EXCHANGE_MTU_REQ && pdu.len() >= 3 {
                let peer_mtu = u16::from_le_bytes([pdu[1], pdu[2]]);
                path.att_mtu
                    .store(negotiate_att_mtu(peer_mtu), Ordering::Relaxed);
            }
            path.diag.line(&format!(
                "peer att 0x{op:02X} {} answered 0x{:02X} (sent={sent})",
                hex_prefix(pdu, 12),
                reply[0]
            ));
        }
    } else if cid == L2CAP_CID_LE_SIGNALING {
        if let Some((reply, params)) = le_signal_reply(pdu) {
            let sent = reply_l2cap(path, handle, L2CAP_CID_LE_SIGNALING, &reply);
            let applied = params.map(|p| {
                reply_hci_cmd(path.iface, path.cmd_recipient, path.iface_num, &p.encode_update(handle), path.stop)
            });
            path.diag.line(&format!(
                "peer l2cap signal {} answered {} (sent={sent}, update={applied:?})",
                hex_prefix(pdu, 12),
                hex_prefix(&reply, 6)
            ));
        }
    }
}

fn block_on_cancellable_pair<F: std::future::Future>(
    fut: F,
    stop_a: &AtomicBool,
    stop_b: &AtomicBool,
    deadline: Option<Instant>,
) -> Option<F::Output> {
    static NEVER: AtomicBool = AtomicBool::new(false);
    block_on_cancellable_triple(fut, stop_a, stop_b, &NEVER, deadline)
}

fn block_on_cancellable_triple<F: std::future::Future>(
    fut: F,
    stop_a: &AtomicBool,
    stop_b: &AtomicBool,
    stop_c: &AtomicBool,
    deadline: Option<Instant>,
) -> Option<F::Output> {
    use std::task::{Context, Poll, Wake, Waker};
    struct ThreadWaker(thread::Thread);
    impl Wake for ThreadWaker {
        fn wake(self: Arc<Self>) {
            self.0.unpark();
        }
    }
    let waker = Waker::from(Arc::new(ThreadWaker(thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut fut = std::pin::pin!(fut);
    loop {
        if stop_a.load(Ordering::Acquire)
            || stop_b.load(Ordering::Acquire)
            || stop_c.load(Ordering::Acquire)
        {
            return None;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                return None;
            }
        }
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(val) => return Some(val),
            Poll::Pending => {
                let wait = deadline
                    .map(|dl| {
                        dl.saturating_duration_since(Instant::now())
                            .min(Duration::from_millis(25))
                    })
                    .unwrap_or_else(|| Duration::from_millis(25));
                thread::park_timeout(wait);
            }
        }
    }
}

#[cfg(test)]
mod dongle_backoff_tests {
    use super::*;

    #[test]
    fn unanswering_dongle_is_retried_ever_more_slowly_until_it_answers() {
        clear_dongle_backoff();
        assert_eq!(dongle_backoff_remaining(), None, "a healthy dongle opens at once");
        let waits: Vec<u64> = (0..7).map(|_| note_dongle_wedged()).collect();
        assert_eq!(waits, vec![10, 30, 60, 120, 300, 300, 300], "capped at 5 minutes");
        let left = dongle_backoff_remaining().expect("automatic reopen must wait");
        assert!((290..=300).contains(&left), "{left}");
        clear_dongle_backoff();
        assert_eq!(dongle_backoff_remaining(), None, "a good reset clears the back-off");
    }
}

fn negotiate_att_mtu(peer_mtu: u16) -> u16 {
    peer_mtu.min(LOCAL_ATT_MTU).max(23)
}

fn att_read_needs_continuation(rsp_len: usize, negotiated_mtu: u16) -> bool {
    rsp_len >= usize::from(negotiated_mtu.max(23))
}

#[cfg(test)]
mod att_mtu_tests {
    use super::*;

    #[test]
    fn long_read_continuation_uses_negotiated_att_mtu() {
        assert_eq!(negotiate_att_mtu(16), 23);
        assert_eq!(negotiate_att_mtu(141), 141);
        assert_eq!(negotiate_att_mtu(247), 247);
        assert_eq!(negotiate_att_mtu(517), LOCAL_ATT_MTU);

        // 214-byte Report Map + 1-byte ATT opcode = 215 bytes fits completely inside MTU=247.
        assert!(!att_read_needs_continuation(215, 247));
        // Exact MTU-full response (246 payload + 1 opcode = 247) requires Read Blob continuation.
        assert!(att_read_needs_continuation(247, 247));
        // Default ATT MTU=23 continues on full 23-byte chunks and stops on short chunks.
        assert!(att_read_needs_continuation(23, 23));
        assert!(!att_read_needs_continuation(17, 23));
    }
}

#[cfg(test)]
mod dis_text_tests {
    use super::dis_text;

    #[test]
    fn device_information_text_drops_nul_padding() {
        assert_eq!(dis_text(b"FIBER0D_U_R01_592_34516\0\0\0"), "FIBER0D_U_R01_592_34516");
        assert_eq!(dis_text(b"BLE5.0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"), "BLE5.0");
        assert_eq!(dis_text(b" 1.2 "), "1.2");
    }
}
