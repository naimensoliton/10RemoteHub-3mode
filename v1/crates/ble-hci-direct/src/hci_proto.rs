//! Minimal USB-HCI, LE Central, ATT/GATT, and SMP bonding codec for direct BLE HID remotes.
//!
//! Targets 7.5–15 ms voice connection intervals so 150 notif/s voice streams arrive in real time.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;
use thiserror::Error;

pub const BT_HCI_USB_CLASS: (u8, u8, u8) = (0xE0, 0x01, 0x01);

// HCI Opcodes
pub const HCI_OP_RESET: u16 = 0x0C03;
pub const HCI_OP_READ_LOCAL_VERSION: u16 = 0x1001;
pub const HCI_OP_READ_BD_ADDR: u16 = 0x1009;
pub const HCI_OP_LE_SET_SCAN_PARAMS: u16 = 0x200B;
pub const HCI_OP_LE_SET_SCAN_ENABLE: u16 = 0x200C;
pub const HCI_OP_LE_CREATE_CONN: u16 = 0x200D;
pub const HCI_OP_LE_CONN_UPDATE: u16 = 0x2013;
pub const HCI_OP_LE_RAND: u16 = 0x2018;
pub const HCI_OP_LE_START_ENCRYPTION: u16 = 0x2019;

// HCI Events
pub const HCI_EVT_ENCRYPTION_CHANGE: u8 = 0x08;

// L2CAP Fixed CIDs
pub const L2CAP_CID_ATT: u16 = 0x0004;
pub const L2CAP_CID_SMP: u16 = 0x0006;
pub const L2CAP_CID_LE_SIGNALING: u16 = 0x0005;
pub const HCI_OP_LE_REMOTE_CONN_PARAM_REPLY: u16 = 0x2020;
pub const HCI_OP_LE_REMOTE_CONN_PARAM_NEG_REPLY: u16 = 0x2021;
/// LE Meta sub-event: the remote asked (LL procedure) for new connection parameters.
pub const HCI_LE_SUB_REMOTE_CONN_PARAM_REQ: u8 = 0x06;

// SMP Opcodes (Bluetooth Core Spec Vol 3 Part H)
pub const SMP_OP_PAIRING_REQ: u8 = 0x01;
pub const SMP_OP_PAIRING_RSP: u8 = 0x02;
pub const SMP_OP_PAIRING_CONFIRM: u8 = 0x03;
pub const SMP_OP_PAIRING_RANDOM: u8 = 0x04;
pub const SMP_OP_PAIRING_FAILED: u8 = 0x05;
pub const SMP_OP_ENCRYPTION_INFO: u8 = 0x06;
pub const SMP_OP_MASTER_IDENT: u8 = 0x07;
pub const SMP_OP_IDENT_INFO: u8 = 0x08;
pub const SMP_OP_IDENT_ADDR_INFO: u8 = 0x09;
pub const SMP_OP_SECURITY_REQ: u8 = 0x0B;

pub const SMP_KEY_DIST_ENC: u8 = 0x01;
pub const SMP_KEY_DIST_ID: u8 = 0x02;

// ATT Opcodes & security error codes
pub const ATT_OP_READ_BY_GROUP_TYPE_REQ: u8 = 0x10;
pub const ATT_OP_READ_BY_TYPE_REQ: u8 = 0x08;
pub const ATT_OP_READ_REQ: u8 = 0x0A;
pub const ATT_OP_WRITE_REQ: u8 = 0x12;
pub const ATT_OP_WRITE_CMD: u8 = 0x52;
pub const ATT_OP_HANDLE_VALUE_NTF: u8 = 0x1B;
pub const ATT_OP_HANDLE_VALUE_IND: u8 = 0x1D;
pub const ATT_OP_HANDLE_VALUE_CFM: u8 = 0x1E;
pub const ATT_OP_EXCHANGE_MTU_REQ: u8 = 0x02;
pub const ATT_OP_EXCHANGE_MTU_RSP: u8 = 0x03;
/// ATT MTU we accept when a remote asks to raise it. Long notifications arrive split over
/// several link-layer packets and are joined by [`AclReassembler`]. Answering the default 23
/// instead made `2717:32B8` (which asks for 141 on some dongles) send every mSBC frame 6 bytes
/// short (20 + 20 + 14), so no frame decoded.
pub const LOCAL_ATT_MTU: u16 = 247;
pub const ATT_ERR_INSUFFICIENT_AUTH: u8 = 0x05;
pub const ATT_ERR_INSUFFICIENT_ENC_KEY_SIZE: u8 = 0x0C;
pub const ATT_ERR_INSUFFICIENT_ENC: u8 = 0x0F;

/// 7.5 ms (`6 * 1.25ms`) to 15.0 ms (`12 * 1.25ms`) low-latency voice connection interval.
pub const VOICE_CONN_INTERVAL_MIN: u16 = 6;
pub const VOICE_CONN_INTERVAL_MAX: u16 = 12;
pub const VOICE_SUPERVISION_TIMEOUT_10MS: u16 = 200; // 2000 ms

/// Integrated motherboard Bluetooth VIDs that should NEVER be claimed as external dongles.
/// Covers built-in PCIe/M.2/onboard VIDs (`0x8087`, `0x05AC`, `0x0489`, `0x0E8D`, `0x13D3`, `0x04CA`, `0x0CF3`).
pub const INTEGRATED_BT_VENDORS: &[u16] = &[0x8087, 0x05AC, 0x0489, 0x0E8D, 0x13D3, 0x04CA, 0x0CF3];

/// Returns true for known built-in motherboard/laptop Wi-Fi+BT combo modules (including
/// integrated `0BDA:B001..=B01F` combo PIDs such as `0BDA:B00C`).
pub fn is_known_integrated_bt_device(vid: u16, pid: u16) -> bool {
    if INTEGRATED_BT_VENDORS.contains(&vid) {
        return true;
    }
    if vid == 0x0BDA {
        return matches!(
            pid,
            0xB001..=0xB01F
                | 0xB820..=0xB82F
                | 0xB85B..=0xB85F
                | 0xC123..=0xC126
                | 0xC820..=0xC82F
                | 0xD720..=0xD72F
                | 0x2852
                | 0x3548
                | 0x4852
                | 0x4853
                | 0x885C
        );
    }
    false
}

/// Returns true ONLY for verified standalone external USB Bluetooth HCI dongle VID:PID pairs
/// (NEVER wildcarding a vendor that also sells Wi-Fi/storage/HID USB adapters, e.g. 2357:010C).
pub fn is_known_external_bt_dongle(vid: u16, pid: u16) -> bool {
    match vid {
        0x0BDA => matches!(pid, 0x8771 | 0xB761 | 0x8761 | 0xA725 | 0xA729 | 0xB851 | 0x877B),
        0x0A12 => pid == 0x0001,
        0x2357 => pid == 0x0604,
        0x2B89 => matches!(pid, 0x8761 | 0x8771 | 0x8821),
        0x33FA => pid == 0x0001,
        0x0B05 => matches!(pid, 0x17CB | 0x190E),
        0x0A5C => matches!(pid, 0x21E8 | 0x21E6),
        _ => false,
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum HciError {
    #[error("HCI packet truncated")]
    Truncated,
    #[error("bond store I/O error: {0}")]
    Io(String),
}

pub fn is_usb_bluetooth_hci(class: u8, subclass: u8, protocol: u8) -> bool {
    (class, subclass, protocol) == BT_HCI_USB_CLASS
}

/// Build an HCI Command packet `[opcode_lo, opcode_hi, param_len, params...]`.
pub fn encode_hci_command(opcode: u16, params: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(3 + params.len());
    out.extend_from_slice(&opcode.to_le_bytes());
    out.push(params.len() as u8);
    out.extend_from_slice(params);
    out
}

/// Build `HCI_LE_Connection_Update` enforcing 7.5–15 ms voice interval.
pub fn encode_voice_conn_update(conn_handle: u16) -> Vec<u8> {
    encode_conn_update(conn_handle, VOICE_CONN_INTERVAL_MIN, VOICE_CONN_INTERVAL_MAX)
}

/// Build `HCI_LE_Connection_Update` for an interval range in 1.25 ms units (latency 0).
pub fn encode_conn_update(conn_handle: u16, interval_min: u16, interval_max: u16) -> Vec<u8> {
    let mut p = Vec::with_capacity(14);
    p.extend_from_slice(&conn_handle.to_le_bytes());
    p.extend_from_slice(&interval_min.to_le_bytes());
    p.extend_from_slice(&interval_max.to_le_bytes());
    p.extend_from_slice(&0u16.to_le_bytes()); // peripheral latency = 0
    p.extend_from_slice(&VOICE_SUPERVISION_TIMEOUT_10MS.to_le_bytes());
    p.extend_from_slice(&0u16.to_le_bytes()); // min CE
    p.extend_from_slice(&0u16.to_le_bytes()); // max CE
    encode_hci_command(HCI_OP_LE_CONN_UPDATE, &p)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalVersionInfo {
    pub hci_version: u8,
    pub hci_subversion: u16,
    pub lmp_version: u8,
    pub manufacturer: u16,
    pub lmp_subversion: u16,
}

/// Parse Command Complete event payload for `HCI_Read_Local_Version_Information`.
pub fn parse_local_version_resp(params: &[u8]) -> Result<LocalVersionInfo, HciError> {
    if params.len() < 9 {
        return Err(HciError::Truncated);
    }
    Ok(LocalVersionInfo {
        hci_version: params[1],
        hci_subversion: u16::from_le_bytes([params[2], params[3]]),
        lmp_version: params[4],
        manufacturer: u16::from_le_bytes([params[5], params[6]]),
        lmp_subversion: u16::from_le_bytes([params[7], params[8]]),
    })
}

/// Build `HCI_LE_Start_Encryption` command using a persisted 16-byte LTK, 2-byte EDIV, and 8-byte Rand.
pub fn encode_le_start_encryption(
    conn_handle: u16,
    rand_bytes: &[u8; 8],
    ediv: u16,
    ltk: &[u8; 16],
) -> Vec<u8> {
    let mut p = Vec::with_capacity(28);
    p.extend_from_slice(&(conn_handle & 0x0FFF).to_le_bytes());
    p.extend_from_slice(rand_bytes);
    p.extend_from_slice(&ediv.to_le_bytes());
    p.extend_from_slice(ltk);
    encode_hci_command(HCI_OP_LE_START_ENCRYPTION, &p)
}

/// Build an SMP JustWorks Pairing Request (NoInputNoOutput, Bonding=1, MaxKeySize=16, EncKey|IdKey).
/// Offering both EncKey and IdKey matches macOS/Android TV/Windows centrals: strict BLE HID
/// remotes (such as Chromecast Remote 18D1:9450) rely on receiving the central's Identity Address
/// (`SMP_OP_IDENT_ADDR_INFO`) in Phase 3 before committing the bond to NVRAM, otherwise reconnects
/// fail with HCI status 0x06 (PIN or Key Missing).
pub fn encode_smp_justworks_pairing_req() -> [u8; 7] {
    [
        SMP_OP_PAIRING_REQ,
        0x03, // IO Cap: NoInputNoOutput
        0x00, // OOB: not present
        0x01, // AuthReq: Bonding (0x01)
        0x10, // Max encryption key size: 16 bytes
        SMP_KEY_DIST_ENC | SMP_KEY_DIST_ID, // Initiator key dist: EncKey + IdKey
        SMP_KEY_DIST_ENC | SMP_KEY_DIST_ID, // Responder key dist: EncKey + IdKey
    ]
}

// ---------------------------------------------------------------------------
// Standard FIPS-197 AES-128 & Bluetooth Core Spec Vol 3 Part H §2.2.3/2.2.4 SMP Crypto
// ---------------------------------------------------------------------------

const AES_SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

const AES_RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

fn xtime(a: u8) -> u8 {
    let hi = a & 0x80;
    let res = a << 1;
    if hi != 0 { res ^ 0x1b } else { res }
}

/// Pure-Rust FIPS-197 AES-128 single-block encryption (`key` and `block` in MSB-first big-endian order).
pub fn aes128_encrypt_block(key: &[u8; 16], block: &[u8; 16]) -> [u8; 16] {
    let mut rk = [[0u8; 16]; 11];
    rk[0] = *key;
    for r in 1..=10 {
        let prev = rk[r - 1];
        let mut w = [
            AES_SBOX[usize::from(prev[13])] ^ AES_RCON[r - 1],
            AES_SBOX[usize::from(prev[14])],
            AES_SBOX[usize::from(prev[15])],
            AES_SBOX[usize::from(prev[12])],
        ];
        for i in 0..4 {
            w[i] ^= prev[i];
        }
        rk[r][..4].copy_from_slice(&w);
        for word in 1..4 {
            for i in 0..4 {
                rk[r][word * 4 + i] = rk[r][(word - 1) * 4 + i] ^ prev[word * 4 + i];
            }
        }
    }

    let mut s = *block;
    for i in 0..16 {
        s[i] ^= rk[0][i];
    }
    for (round, round_key) in rk.iter().enumerate().skip(1) {
        for b in &mut s {
            *b = AES_SBOX[usize::from(*b)];
        }
        // ShiftRows (column-major AES state: index = col * 4 + row)
        let t1 = s[1];
        s[1] = s[5];
        s[5] = s[9];
        s[9] = s[13];
        s[13] = t1;
        s.swap(2, 10);
        s.swap(6, 14);
        let t3 = s[15];
        s[15] = s[11];
        s[11] = s[7];
        s[7] = s[3];
        s[3] = t3;

        if round < 10 {
            for col in 0..4 {
                let c = col * 4;
                let (a0, a1, a2, a3) = (s[c], s[c + 1], s[c + 2], s[c + 3]);
                let t = a0 ^ a1 ^ a2 ^ a3;
                s[c] = a0 ^ t ^ xtime(a0 ^ a1);
                s[c + 1] = a1 ^ t ^ xtime(a1 ^ a2);
                s[c + 2] = a2 ^ t ^ xtime(a2 ^ a3);
                s[c + 3] = a3 ^ t ^ xtime(a3 ^ a0);
            }
        }
        for i in 0..16 {
            s[i] ^= round_key[i];
        }
    }
    s
}

/// Bluetooth Core Spec Vol 3 Part H §2.2.1 `e(k, plaintext)` over little-endian wire arrays.
fn smp_aes_le(key_le: &[u8; 16], data_le: &[u8; 16]) -> [u8; 16] {
    let mut k = *key_le;
    let mut d = *data_le;
    k.reverse();
    d.reverse();
    let mut out = aes128_encrypt_block(&k, &d);
    out.reverse();
    out
}

/// Bluetooth Core Spec Vol 3 Part H §2.2.3 Confirm value generation `c1(k, r, preq, pres, iat, ia, rat, ra)`.
/// All byte array arguments and return value are in little-endian wire order (matching over-the-air SMP PDUs).
#[allow(clippy::too_many_arguments)]
pub fn smp_c1(
    k_le: &[u8; 16],
    r_le: &[u8; 16],
    preq_le: &[u8; 7],
    pres_le: &[u8; 7],
    iat: u8,
    ia_le: &[u8; 6],
    rat: u8,
    ra_le: &[u8; 6],
) -> [u8; 16] {
    // p1 = pres || preq || rat' || iat' (in BE concatenation -> LE order is [iat, rat, preq[0..7], pres[0..7]])
    let mut p1_le = [0u8; 16];
    p1_le[0] = iat & 1;
    p1_le[1] = rat & 1;
    p1_le[2..9].copy_from_slice(preq_le);
    p1_le[9..16].copy_from_slice(pres_le);

    let mut x1 = [0u8; 16];
    for i in 0..16 {
        x1[i] = r_le[i] ^ p1_le[i];
    }
    let e1 = smp_aes_le(k_le, &x1);

    // p2 = padding(4B zero) || ia || ra (in BE concatenation -> LE order is [ra[0..6], ia[0..6], 0, 0, 0, 0])
    let mut p2_le = [0u8; 16];
    p2_le[0..6].copy_from_slice(ra_le);
    p2_le[6..12].copy_from_slice(ia_le);

    let mut x2 = [0u8; 16];
    for i in 0..16 {
        x2[i] = e1[i] ^ p2_le[i];
    }
    smp_aes_le(k_le, &x2)
}

/// Bluetooth Core Spec Vol 3 Part H §2.2.4 Short-Term Key generation `s1(k, r1, r2)`.
/// All arguments and return value are in little-endian wire order (`r1 = Srand`, `r2 = Mrand`).
pub fn smp_s1(k_le: &[u8; 16], r1_le: &[u8; 16], r2_le: &[u8; 16]) -> [u8; 16] {
    // r' = r1'[0..8] || r2'[0..8] (BE) -> LE order is [r2[0..8], r1[0..8]]
    let mut r_prime_le = [0u8; 16];
    r_prime_le[0..8].copy_from_slice(&r2_le[0..8]);
    r_prime_le[8..16].copy_from_slice(&r1_le[0..8]);
    smp_aes_le(k_le, &r_prime_le)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SmpPhase {
    Idle,
    AwaitingPairingRsp,
    AwaitingConfirm,
    AwaitingRandom,
    AwaitingEncryption,
    Encrypted,
    Bonded,
    Failed(u8),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmpAction {
    None,
    SendSmp(Vec<u8>),
    StartEncryption {
        stk: [u8; 16],
    },
    Encrypted,
    BondReady {
        ltk_hex: String,
        ediv: u16,
        rand_hex: String,
    },
    Failed(u8),
}

/// Complete Bluetooth Core Spec Vol 3 Part H Legacy JustWorks SMP Initiator state machine
/// (Pairing Req -> Pairing Rsp -> Confirm -> Random -> STK -> LE Start Encryption -> LTK + Master Ident).
#[derive(Debug, Clone)]
pub struct SmpJustWorksInitiator {
    pub phase: SmpPhase,
    iat: u8,
    ia_le: [u8; 6],
    rat: u8,
    ra_le: [u8; 6],
    mrand_le: [u8; 16],
    preq: [u8; 7],
    pres: [u8; 7],
    negotiated_key_size: u8,
    init_key_dist: u8,
    resp_key_dist: u8,
    sconfirm_le: [u8; 16],
    ltk_hex: Option<String>,
    ediv: Option<u16>,
    rand_hex: Option<String>,
    resp_got_irk: bool,
    resp_got_id_addr: bool,
    init_keys_sent: bool,
}

impl SmpJustWorksInitiator {
    pub fn new(
        iat: u8,
        ia_le: [u8; 6],
        rat: u8,
        ra_le: [u8; 6],
        mrand_le: [u8; 16],
    ) -> Self {
        Self {
            phase: SmpPhase::Idle,
            iat,
            ia_le,
            rat,
            ra_le,
            mrand_le,
            preq: encode_smp_justworks_pairing_req(),
            pres: [0u8; 7],
            negotiated_key_size: 16,
            init_key_dist: 0,
            resp_key_dist: SMP_KEY_DIST_ENC,
            sconfirm_le: [0u8; 16],
            ltk_hex: None,
            ediv: None,
            rand_hex: None,
            resp_got_irk: false,
            resp_got_id_addr: false,
            init_keys_sent: false,
        }
    }

    pub fn start_pairing(&mut self) -> Vec<u8> {
        self.preq = encode_smp_justworks_pairing_req();
        self.negotiated_key_size = 16;
        self.init_key_dist = 0;
        self.resp_key_dist = SMP_KEY_DIST_ENC;
        self.phase = SmpPhase::AwaitingPairingRsp;
        self.ltk_hex = None;
        self.ediv = None;
        self.rand_hex = None;
        self.resp_got_irk = false;
        self.resp_got_id_addr = false;
        self.init_keys_sent = false;
        self.preq.to_vec()
    }

    pub fn negotiated_key_dist(&self) -> (u8, u8) {
        (self.init_key_dist, self.resp_key_dist)
    }

    pub fn on_smp_pdu(&mut self, pdu: &[u8]) -> SmpAction {
        let Some(&op) = pdu.first() else {
            return SmpAction::None;
        };
        match op {
            SMP_OP_SECURITY_REQ => {
                if matches!(self.phase, SmpPhase::Idle | SmpPhase::Failed(_)) {
                    SmpAction::SendSmp(self.start_pairing())
                } else {
                    SmpAction::None
                }
            }
            SMP_OP_PAIRING_RSP if self.phase == SmpPhase::AwaitingPairingRsp && pdu.len() >= 7 => {
                self.pres.copy_from_slice(&pdu[..7]);
                // Bluetooth Core Spec SMP §3.5.5: validate peer's raw Max Encryption Key Size
                // is within [7, 16] BEFORE computing min(local, peer), rejecting out-of-range
                // values (>16 or <7) with Encryption Key Size (0x06).
                let peer_max = self.pres[4];
                if !(7..=16).contains(&peer_max) {
                    self.phase = SmpPhase::Failed(0x06);
                    return SmpAction::SendSmp(vec![SMP_OP_PAIRING_FAILED, 0x06]);
                }
                let key_size = self.preq[4].min(peer_max);
                if !(7..=16).contains(&key_size) {
                    self.phase = SmpPhase::Failed(0x06);
                    return SmpAction::SendSmp(vec![SMP_OP_PAIRING_FAILED, 0x06]);
                }
                self.negotiated_key_size = key_size;
                self.init_key_dist = self.preq[5] & self.pres[5] & (SMP_KEY_DIST_ENC | SMP_KEY_DIST_ID);
                self.resp_key_dist = self.preq[6] & self.pres[6] & (SMP_KEY_DIST_ENC | SMP_KEY_DIST_ID);
                let tk = [0u8; 16]; // JustWorks TK = 0
                let mconfirm = smp_c1(
                    &tk,
                    &self.mrand_le,
                    &self.preq,
                    &self.pres,
                    self.iat,
                    &self.ia_le,
                    self.rat,
                    &self.ra_le,
                );
                self.phase = SmpPhase::AwaitingConfirm;
                let mut out = Vec::with_capacity(17);
                out.push(SMP_OP_PAIRING_CONFIRM);
                out.extend_from_slice(&mconfirm);
                SmpAction::SendSmp(out)
            }
            SMP_OP_PAIRING_CONFIRM
                if self.phase == SmpPhase::AwaitingConfirm && pdu.len() >= 17 =>
            {
                self.sconfirm_le.copy_from_slice(&pdu[1..17]);
                self.phase = SmpPhase::AwaitingRandom;
                let mut out = Vec::with_capacity(17);
                out.push(SMP_OP_PAIRING_RANDOM);
                out.extend_from_slice(&self.mrand_le);
                SmpAction::SendSmp(out)
            }
            SMP_OP_PAIRING_RANDOM if self.phase == SmpPhase::AwaitingRandom && pdu.len() >= 17 => {
                let mut srand_le = [0u8; 16];
                srand_le.copy_from_slice(&pdu[1..17]);
                let tk = [0u8; 16];
                let expected = smp_c1(
                    &tk,
                    &srand_le,
                    &self.preq,
                    &self.pres,
                    self.iat,
                    &self.ia_le,
                    self.rat,
                    &self.ra_le,
                );
                if expected != self.sconfirm_le {
                    self.phase = SmpPhase::Failed(0x04); // Confirm Value Failed
                    return SmpAction::SendSmp(vec![SMP_OP_PAIRING_FAILED, 0x04]);
                }
                let mut stk = smp_s1(&tk, &srand_le, &self.mrand_le);
                // Bluetooth Core Spec SMP §2.3.5.5: mask most-significant octets above negotiated key size to 0.
                let width = usize::from(self.negotiated_key_size).min(16);
                for b in &mut stk[width..16] {
                    *b = 0;
                }
                self.phase = SmpPhase::AwaitingEncryption;
                SmpAction::StartEncryption { stk }
            }
            SMP_OP_ENCRYPTION_INFO if matches!(self.phase, SmpPhase::Encrypted | SmpPhase::Bonded) => {
                if let Some(ltk) = parse_smp_encryption_info(pdu) {
                    self.ltk_hex = Some(ltk);
                    return self.maybe_complete_bond(false);
                }
                SmpAction::None
            }
            SMP_OP_MASTER_IDENT if matches!(self.phase, SmpPhase::Encrypted | SmpPhase::Bonded) => {
                if let Some((ediv, rand_hex)) = parse_smp_master_ident(pdu) {
                    self.ediv = Some(ediv);
                    self.rand_hex = Some(rand_hex);
                    return self.maybe_complete_bond(false);
                }
                SmpAction::None
            }
            SMP_OP_IDENT_INFO if matches!(self.phase, SmpPhase::Encrypted | SmpPhase::Bonded) => {
                if pdu.len() >= 17 {
                    self.resp_got_irk = true;
                    return self.maybe_complete_bond(false);
                }
                SmpAction::None
            }
            SMP_OP_IDENT_ADDR_INFO if matches!(self.phase, SmpPhase::Encrypted | SmpPhase::Bonded) => {
                if pdu.len() >= 8 {
                    self.resp_got_id_addr = true;
                    return self.maybe_complete_bond(false);
                }
                SmpAction::None
            }
            SMP_OP_PAIRING_FAILED => {
                let reason = pdu.get(1).copied().unwrap_or(0x08);
                self.phase = SmpPhase::Failed(reason);
                SmpAction::Failed(reason)
            }
            _ => SmpAction::None,
        }
    }

    pub fn on_encryption_change(&mut self, status: u8, enabled: u8) -> SmpAction {
        if status == 0x00 && enabled != 0x00 {
            if self.phase == SmpPhase::AwaitingEncryption {
                self.phase = SmpPhase::Encrypted;
                return SmpAction::Encrypted;
            }
            return SmpAction::None;
        }
        let code = if status != 0 { status } else { 0x08 };
        self.phase = SmpPhase::Failed(code);
        SmpAction::Failed(code)
    }

    /// Build the initiator's Phase 3 key-distribution PDUs agreed in `pres[5]` (at most once).
    /// Must be transmitted AFTER the responder has finished distributing its keys (Core Spec
    /// Vol 3 Part H §3.6.1).
    pub fn take_initiator_key_pdus(&mut self) -> Vec<Vec<u8>> {
        if self.init_keys_sent || !matches!(self.phase, SmpPhase::Encrypted | SmpPhase::Bonded) {
            return Vec::new();
        }
        self.init_keys_sent = true;
        let mut pdus = Vec::new();
        // Derive deterministic, non-zero local key material from mrand + local BD_ADDR via AES-128.
        let mut seed_enc = [0x4Bu8; 16];
        seed_enc[..6].copy_from_slice(&self.ia_le);
        let mut seed_id = [0x92u8; 16];
        seed_id[..6].copy_from_slice(&self.ia_le);
        let mut seed_mid = [0xC5u8; 16];
        seed_mid[..6].copy_from_slice(&self.ia_le);
        if (self.init_key_dist & SMP_KEY_DIST_ENC) != 0 {
            let local_ltk = smp_aes_le(&self.mrand_le, &seed_enc);
            let mid_raw = smp_aes_le(&self.mrand_le, &seed_mid);
            let mut enc_pdu = Vec::with_capacity(17);
            enc_pdu.push(SMP_OP_ENCRYPTION_INFO);
            enc_pdu.extend_from_slice(&local_ltk);
            pdus.push(enc_pdu);

            let mut mid_pdu = Vec::with_capacity(11);
            mid_pdu.push(SMP_OP_MASTER_IDENT);
            mid_pdu.extend_from_slice(&mid_raw[0..2]); // EDIV
            mid_pdu.extend_from_slice(&mid_raw[2..10]); // Rand
            pdus.push(mid_pdu);
        }
        if (self.init_key_dist & SMP_KEY_DIST_ID) != 0 {
            let local_irk = smp_aes_le(&self.mrand_le, &seed_id);
            let mut irk_pdu = Vec::with_capacity(17);
            irk_pdu.push(SMP_OP_IDENT_INFO);
            irk_pdu.extend_from_slice(&local_irk);
            pdus.push(irk_pdu);

            let mut addr_pdu = Vec::with_capacity(8);
            addr_pdu.push(SMP_OP_IDENT_ADDR_INFO);
            addr_pdu.push(self.iat & 0x01);
            addr_pdu.extend_from_slice(&self.ia_le);
            pdus.push(addr_pdu);
        }
        pdus
    }

    /// Called if the responder stopped sending optional Phase 3 keys (e.g. advertised IdKey but
    /// only transmitted EncKey) after the post-encryption grace window.
    pub fn finish_phase3_timeout(&mut self) -> SmpAction {
        self.maybe_complete_bond(true)
    }

    fn maybe_complete_bond(&mut self, force: bool) -> SmpAction {
        let want_enc = (self.resp_key_dist & SMP_KEY_DIST_ENC) != 0;
        let want_id = (self.resp_key_dist & SMP_KEY_DIST_ID) != 0;
        let got_enc = self.ltk_hex.is_some() && self.ediv.is_some() && self.rand_hex.is_some();
        let got_id = self.resp_got_irk && self.resp_got_id_addr;
        let resp_done = (!want_enc || got_enc) && (!want_id || got_id);
        if !force && !resp_done {
            return SmpAction::None;
        }
        if let (Some(ltk_hex), Some(ediv), Some(rand_hex)) =
            (self.ltk_hex.clone(), self.ediv, self.rand_hex.clone())
        {
            self.phase = SmpPhase::Bonded;
            SmpAction::BondReady {
                ltk_hex,
                ediv,
                rand_hex,
            }
        } else {
            SmpAction::None
        }
    }
}

/// Parse SMP Encryption Information (`0x06`, 16-byte LTK) into lowercase 32-char hex string.
pub fn parse_smp_encryption_info(pdu: &[u8]) -> Option<String> {
    if pdu.len() < 17 || pdu[0] != SMP_OP_ENCRYPTION_INFO {
        return None;
    }
    Some(bytes_to_hex(&pdu[1..17]))
}

/// Parse SMP Master Identification (`0x07`, 2-byte LE EDIV + 8-byte Rand) into `(ediv, rand_hex)`.
pub fn parse_smp_master_ident(pdu: &[u8]) -> Option<(u16, String)> {
    if pdu.len() < 11 || pdu[0] != SMP_OP_MASTER_IDENT {
        return None;
    }
    let ediv = u16::from_le_bytes([pdu[1], pdu[2]]);
    let rand_hex = bytes_to_hex(&pdu[3..11]);
    Some((ediv, rand_hex))
}

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

pub fn hex_to_fixed<const N: usize>(hex: &str) -> Option<[u8; N]> {
    let s = hex.trim();
    if s.len() != N * 2 {
        return None;
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).ok()?;
    }
    Some(out)
}

/// Parse an ATT Handle Value Notification (`0x1B`) or Indication (`0x1D`, confirmed by the
/// ACL reader) into `(handle, payload)`.
pub fn parse_att_notification(pdu: &[u8]) -> Result<(u16, &[u8]), HciError> {
    if pdu.len() < 3 || !matches!(pdu[0], ATT_OP_HANDLE_VALUE_NTF | ATT_OP_HANDLE_VALUE_IND) {
        return Err(HciError::Truncated);
    }
    let handle = u16::from_le_bytes([pdu[1], pdu[2]]);
    Ok((handle, &pdu[3..]))
}

/// Turns what the USB ACL endpoint delivers into whole L2CAP PDUs, each framed as one HCI ACL
/// start packet (`handle | PB=10`, length) followed by the L2CAP header and payload.
///
/// The controller forwards every link-layer fragment as its own HCI packet: a PDU the remote split
/// over several air packets arrives as a start fragment (PB = 10) plus continuation fragments
/// (PB = 01) without an L2CAP header. One USB transfer may also hold several HCI packets.
/// Anything that is not one complete PDU per transfer is reported as an anomaly line for the
/// diagnostic log.
#[derive(Default)]
pub struct AclReassembler {
    /// Per connection handle: the L2CAP bytes so far and the full length they must reach.
    pending: BTreeMap<u16, (Vec<u8>, usize)>,
}

impl AclReassembler {
    pub fn new() -> Self {
        Self::default()
    }

    /// Feed one USB transfer; returns the completed PDUs and anomaly descriptions.
    pub fn push(&mut self, transfer: &[u8]) -> (Vec<Vec<u8>>, Vec<String>) {
        let mut out = Vec::new();
        let mut notes = Vec::new();
        let mut rest = transfer;
        let mut index = 0usize;
        while rest.len() >= 4 {
            let raw = u16::from_le_bytes([rest[0], rest[1]]);
            let handle = raw & 0x0FFF;
            let pb = (raw >> 12) & 0x3;
            let declared = u16::from_le_bytes([rest[2], rest[3]]) as usize;
            let avail = rest.len() - 4;
            let take = declared.min(avail);
            let data = &rest[4..4 + take];
            if declared != avail || index > 0 {
                notes.push(format!(
                    "acl packet #{index} in transfer of {}: pb={pb} hci_len={declared} avail={avail} {}",
                    transfer.len(),
                    crate::diag_log::hex_prefix(&rest[..4 + take], 16)
                ));
            }
            match pb {
                0x1 => match self.pending.get_mut(&handle) {
                    Some((buf, want)) => {
                        buf.extend_from_slice(data);
                        notes.push(format!(
                            "acl continuation +{} bytes ({} of {})",
                            data.len(),
                            buf.len(),
                            want
                        ));
                        if buf.len() >= *want {
                            let (mut buf, want) = self.pending.remove(&handle).unwrap_or_default();
                            buf.truncate(want);
                            out.push(frame_acl(handle, &buf));
                        }
                    }
                    None => notes.push(format!(
                        "acl continuation without a start, dropped {} bytes",
                        data.len()
                    )),
                },
                _ => {
                    if let Some((buf, want)) = self.pending.remove(&handle) {
                        notes.push(format!(
                            "acl start before the previous PDU completed ({} of {want}), dropped it",
                            buf.len()
                        ));
                    }
                    if data.len() >= 4 {
                        let want = 4 + u16::from_le_bytes([data[0], data[1]]) as usize;
                        if data.len() >= want {
                            out.push(frame_acl(handle, &data[..want]));
                        } else {
                            notes.push(format!(
                                "acl start fragment {} of {want} bytes (cid 0x{:04X})",
                                data.len(),
                                u16::from_le_bytes([data[2], data[3]])
                            ));
                            self.pending.insert(handle, (data.to_vec(), want));
                        }
                    } else if !data.is_empty() {
                        notes.push(format!("acl start shorter than an L2CAP header: {} bytes", data.len()));
                    }
                }
            }
            rest = &rest[4 + take..];
            index += 1;
        }
        if !rest.is_empty() {
            notes.push(format!("acl transfer ends with {} stray bytes", rest.len()));
        }
        (out, notes)
    }
}

fn frame_acl(handle: u16, l2cap: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(4 + l2cap.len());
    v.extend_from_slice(&(handle | 0x2000).to_le_bytes());
    v.extend_from_slice(&(l2cap.len() as u16).to_le_bytes());
    v.extend_from_slice(l2cap);
    v
}

// ---------------------------------------------------------------------------
// Answering the remote. A remote is the GATT server we read, but it may also act as a client
// towards us (MTU exchange, reading our GAP/GATT services), send indications, or ask for new
// connection parameters. A host must answer all of these; remotes that wait for an answer
// drop the link after a few seconds (reason 0x13), as `0416:0300` firmware `CMIOT0B_B304` did.
// ---------------------------------------------------------------------------

/// ATT PDUs the peer starts on its own: requests, commands, notifications and indications.
/// They are never the response to one of our client requests.
pub fn is_peer_originated_att(op: u8) -> bool {
    matches!(
        op,
        0x02 | 0x04 | 0x06 | 0x08 | 0x0A | 0x0C | 0x0E | 0x10 | 0x12 | 0x16 | 0x18 | 0x20
            | ATT_OP_HANDLE_VALUE_NTF
            | ATT_OP_HANDLE_VALUE_IND
            | ATT_OP_WRITE_CMD
            | 0xD2
    )
}

/// Our answer to a peer-originated ATT PDU, as a GATT server with no attributes of its own:
/// MTU exchange is answered, indications confirmed, discovery finds nothing and reads/writes
/// get an error. `None` for responses, notifications and commands (which take no reply).
pub fn att_reply_for_peer(pdu: &[u8]) -> Option<Vec<u8>> {
    let op = *pdu.first()?;
    let handle_at = |i: usize| {
        pdu.get(i..i + 2)
            .map_or(0, |b| u16::from_le_bytes([b[0], b[1]]))
    };
    let error = |handle: u16, code: u8| {
        let mut v = vec![0x01, op];
        v.extend_from_slice(&handle.to_le_bytes());
        v.push(code);
        v
    };
    match op {
        ATT_OP_EXCHANGE_MTU_REQ => {
            let mut v = vec![ATT_OP_EXCHANGE_MTU_RSP];
            v.extend_from_slice(&LOCAL_ATT_MTU.to_le_bytes());
            Some(v)
        }
        ATT_OP_HANDLE_VALUE_IND => Some(vec![ATT_OP_HANDLE_VALUE_CFM]),
        // Find Information / Find By Type Value / Read By Type / Read By Group Type.
        0x04 | 0x06 | 0x08 | 0x10 => Some(error(handle_at(1), 0x0A)), // Attribute Not Found
        // Read / Read Blob / Write / Prepare Write.
        0x0A | 0x0C | 0x12 | 0x16 => Some(error(handle_at(1), 0x01)), // Invalid Handle
        // Read Multiple / Execute Write / Read Multiple Variable.
        0x0E | 0x18 | 0x20 => Some(error(0, 0x06)), // Request Not Supported
        _ => None,
    }
}

/// Connection parameters a remote asked for, in controller units (1.25 ms, 10 ms).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PeerConnParams {
    pub interval_min: u16,
    pub interval_max: u16,
    pub latency: u16,
    pub timeout: u16,
}

impl PeerConnParams {
    fn from_le(b: &[u8]) -> Option<Self> {
        let u = |i: usize| b.get(i..i + 2).map(|x| u16::from_le_bytes([x[0], x[1]]));
        Some(Self {
            interval_min: u(0)?,
            interval_max: u(2)?,
            latency: u(4)?,
            timeout: u(6)?,
        })
    }

    /// Core spec ranges, and the supervision timeout must outlast the slowest connection event.
    pub fn is_valid(&self) -> bool {
        (6..=3200).contains(&self.interval_min)
            && (self.interval_min..=3200).contains(&self.interval_max)
            && self.latency <= 499
            && (10..=3200).contains(&self.timeout)
            && u32::from(self.timeout) * 4 > (1 + u32::from(self.latency)) * u32::from(self.interval_max)
    }

    /// `HCI_LE_Connection_Update` at the fastest interval the remote allows.
    pub fn encode_update(&self, conn_handle: u16) -> Vec<u8> {
        let mut p = Vec::with_capacity(14);
        for v in [
            conn_handle & 0x0FFF,
            self.interval_min,
            self.interval_min,
            self.latency,
            self.timeout,
            0,
            0,
        ] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        encode_hci_command(HCI_OP_LE_CONN_UPDATE, &p)
    }
}

/// Our answer on the LE signaling channel (CID 5): a Connection Parameter Update Request is
/// accepted when valid (the caller then applies it) and rejected otherwise; other requests get
/// "command not understood". Responses and rejects from the remote take no answer.
pub fn le_signal_reply(pdu: &[u8]) -> Option<(Vec<u8>, Option<PeerConnParams>)> {
    let (&code, &id) = (pdu.first()?, pdu.get(1)?);
    match code {
        0x12 => {
            let params = PeerConnParams::from_le(pdu.get(4..12)?)?;
            let ok = params.is_valid();
            let result: u16 = if ok { 0x0000 } else { 0x0001 };
            let mut rsp = vec![0x13, id, 0x02, 0x00];
            rsp.extend_from_slice(&result.to_le_bytes());
            Some((rsp, ok.then_some(params)))
        }
        // Disconnection / LE credit based connection / enhanced credit requests: no channels here.
        0x06 | 0x14 | 0x17 | 0x19 => Some((vec![0x01, id, 0x02, 0x00, 0x00, 0x00], None)),
        _ => None,
    }
}

/// Answer to an LL connection parameter request (LE Meta sub-event 0x06): the Reply accepting
/// it at the fastest interval the remote allows, or the Negative Reply (0x3B, unacceptable
/// parameters) when invalid; `None` for other events.
pub fn remote_conn_param_reply(evt: &[u8]) -> Option<Vec<u8>> {
    if evt.len() < 13 || evt[0] != 0x3E || evt[2] != HCI_LE_SUB_REMOTE_CONN_PARAM_REQ {
        return None;
    }
    let handle = u16::from_le_bytes([evt[3], evt[4]]) & 0x0FFF;
    let params = PeerConnParams::from_le(&evt[5..13])?;
    if !params.is_valid() {
        let mut p = handle.to_le_bytes().to_vec();
        p.push(0x3B);
        return Some(encode_hci_command(HCI_OP_LE_REMOTE_CONN_PARAM_NEG_REPLY, &p));
    }
    let mut p = Vec::with_capacity(14);
    for v in [
        handle,
        params.interval_min,
        params.interval_min,
        params.latency,
        params.timeout,
        0,
        0,
    ] {
        p.extend_from_slice(&v.to_le_bytes());
    }
    Some(encode_hci_command(HCI_OP_LE_REMOTE_CONN_PARAM_REPLY, &p))
}

/// Build an ATT Write Command (`0x52`) for sending voice start/stop commands.
pub fn encode_att_write_cmd(handle: u16, value: &[u8]) -> Vec<u8> {
    let mut pdu = Vec::with_capacity(3 + value.len());
    pdu.push(ATT_OP_WRITE_CMD);
    pdu.extend_from_slice(&handle.to_le_bytes());
    pdu.extend_from_slice(value);
    pdu
}

/// Build an ATT Write Request (`0x12`) for characteristics that advertise `Write` (`0x08`)
/// without `Write Without Response` (`0x04`).
pub fn encode_att_write_req(handle: u16, value: &[u8]) -> Vec<u8> {
    let mut pdu = Vec::with_capacity(3 + value.len());
    pdu.push(ATT_OP_WRITE_REQ);
    pdu.extend_from_slice(&handle.to_le_bytes());
    pdu.extend_from_slice(value);
    pdu
}

/// Choose ATT Write Request (`0x12`) vs Write Command (`0x52`) for FIBER0D `0xFB` control writes.
/// Feature reports (`type=3`) on some firmware batches only advertise `Write` (`0x08`) without
/// `Write Without Response` (`0x04`); otherwise keep `Write Command` for verified wire parity.
pub fn encode_fiber0d_cmd_write(handle: u16, props: Option<u8>, value: &[u8]) -> (Vec<u8>, bool) {
    let use_write_req = props.is_some_and(|p| (p & 0x04) == 0 && (p & 0x08) != 0);
    if use_write_req {
        (encode_att_write_req(handle, value), true)
    } else {
        (encode_att_write_cmd(handle, value), false)
    }
}

/// Persisted BLE JustWorks / SMP bonding record for instant reconnect across restarts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BleBondRecord {
    pub address: String,
    pub address_type: String,
    pub name: String,
    #[serde(default)]
    pub vendor: u16,
    #[serde(default)]
    pub product: u16,
    pub ltk_hex: String,
    pub ediv: u16,
    pub rand_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub voice_protocol: Option<String>,
    #[serde(default)]
    pub last_used_ms: u64,
    /// GATT layout learned on the last full discovery; reconnects subscribe straight from it
    /// (like TV hosts) instead of rediscovering every service while the remote is waking up.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gatt_layout: Option<GattLayout>,
}

/// Bump when what a cached layout records changes. 1: `firmware` is the Software Revision String
/// (0x2A28) like 0.3.x; caches without a version recorded the Firmware Revision String (0x2A26).
/// 2: Battery Level (0x2A19) handles. 3: `cmd_props` (`0xFB` characteristic properties).
/// 4: `three_mode_voice_handle` / `three_mode_voice_cccds` (3ModeRemote vendor voice).
pub const GATT_LAYOUT_VERSION: u8 = 4;

/// Everything a reconnect needs from a remote's GATT database: handles only, no keys.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct GattLayout {
    /// [`GATT_LAYOUT_VERSION`] when written; older caches are rediscovered.
    pub version: u8,
    pub report_map: Vec<u8>,
    /// Report Map and firmware-revision value handles, read back to validate the cache.
    pub report_map_handle: Option<u16>,
    pub firmware_handle: Option<u16>,
    /// Input report value handle -> report id.
    pub input_reports: Vec<(u16, u8)>,
    /// Input report CCCD handle -> report id.
    pub input_cccds: Vec<(u16, u8)>,
    /// Reports that notify although not "input": (value handle, report id, CCCD handles).
    pub notifying_non_input: Vec<(u16, u8, Vec<u16>)>,
    pub cmd_handle: Option<u16>,
    /// GATT characteristic properties byte of `cmd_handle` (`0xFB`), used to pick Write Request vs
    /// Write Command when a Feature report omits `Write Without Response` (`0x04`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cmd_props: Option<u8>,
    pub firmware: String,
    pub pnp_raw: Vec<u8>,
    /// ATV Voice (TX, RX, CTL) value handles and the RX / CTL CCCDs.
    pub atv_handles: Option<(u16, u16, u16)>,
    pub atv_rx_cccds: Vec<u16>,
    pub atv_ctl_cccds: Vec<u16>,
    /// Battery Level (0x2A19) value handle and its CCCDs.
    pub battery_handle: Option<u16>,
    pub battery_cccds: Vec<u16>,
    /// 3ModeRemote vendor voice: value handle of `…7903` and its CCCD handles.
    pub three_mode_voice_handle: Option<u16>,
    pub three_mode_voice_cccds: Vec<u16>,
}

/// Public, secret-free peer DTO safe to expose to the frontend renderer (never includes LTK/EDIV/Rand).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlePeerInfo {
    pub address: String,
    pub address_type: String,
    pub name: String,
    pub vendor: u16,
    pub product: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub voice_protocol: Option<String>,
    pub last_used_ms: u64,
}

impl From<&BleBondRecord> for BlePeerInfo {
    fn from(r: &BleBondRecord) -> Self {
        Self {
            address: r.address.clone(),
            address_type: r.address_type.clone(),
            name: r.name.clone(),
            vendor: r.vendor,
            product: r.product,
            voice_protocol: r.voice_protocol.clone(),
            last_used_ms: r.last_used_ms,
        }
    }
}

impl From<BleBondRecord> for BlePeerInfo {
    fn from(r: BleBondRecord) -> Self {
        Self::from(&r)
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BleBondStore {
    pub bonds: BTreeMap<String, BleBondRecord>,
}

impl BleBondStore {
    pub fn load(path: &Path) -> Result<Self, HciError> {
        let text = match std::fs::read_to_string(path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Self::default()),
            Err(e) => return Err(HciError::Io(e.to_string())),
        };
        serde_json::from_str(&text).map_err(|e| HciError::Io(format!("配对库 JSON 已损坏：{e}")))
    }

    pub fn save(&self, path: &Path) -> Result<(), HciError> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

        let text = serde_json::to_string_pretty(self).map_err(|e| HciError::Io(e.to_string()))?;
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| HciError::Io(e.to_string()))?;
        }
        let stem = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("ble-bonds.json");
        let pid = std::process::id();
        let mut opened: Option<(std::path::PathBuf, std::fs::File)> = None;
        for _ in 0..16 {
            let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let candidate = path.with_file_name(format!(".{stem}.{pid}.{seq}.tmp"));
            let mut opts = std::fs::OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt as _;
                opts.mode(0o600);
            }
            match opts.open(&candidate) {
                Ok(f) => {
                    opened = Some((candidate, f));
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    // Never delete a pre-existing file we did not create; advance sequence and retry.
                    continue;
                }
                Err(e) => return Err(HciError::Io(e.to_string())),
            }
        }
        let Some((tmp, mut f)) = opened else {
            return Err(HciError::Io("无法创建独占临时配对库文件".to_string()));
        };

        let write_res: Result<(), std::io::Error> = (|| {
            use std::io::Write as _;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                f.set_permissions(std::fs::Permissions::from_mode(0o600))?;
            }
            f.write_all(text.as_bytes())?;
            f.sync_all()?;
            Ok(())
        })();
        drop(f);
        if let Err(e) = write_res {
            let _ = std::fs::remove_file(&tmp);
            return Err(HciError::Io(e.to_string()));
        }
        if let Err(e) = std::fs::rename(&tmp, path) {
            let _ = std::fs::remove_file(&tmp);
            return Err(HciError::Io(e.to_string()));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600))
                .map_err(|e| HciError::Io(e.to_string()))?;
        }
        Ok(())
    }

    pub fn upsert(&mut self, record: BleBondRecord) {
        self.bonds.insert(record.address.to_ascii_uppercase(), record);
    }
}

/// Filter Windows Bluetooth adapters to find external dongles not yet switched to WinUSB.
/// Never suggests touching the sole built-in `BTHUSB` radio.
pub fn select_unbound_external_dongles(
    adapters: &[(u16, u16, String, String)],
) -> Vec<(u16, u16, String, String)> {
    let bthusb_count = adapters
        .iter()
        .filter(|(_, _, svc, _)| svc.eq_ignore_ascii_case("bthusb"))
        .count();
    let unbound: Vec<_> = adapters
        .iter()
        .filter(|(_, _, svc, _)| {
            if svc.eq_ignore_ascii_case("winusb") {
                return false;
            }
            if svc.eq_ignore_ascii_case("bthusb") && bthusb_count <= 1 {
                return false;
            }
            true
        })
        .cloned()
        .collect();
    if unbound.len() > 1 {
        let external: Vec<_> = unbound
            .iter()
            .filter(|(vid, pid, _, _)| !is_known_integrated_bt_device(*vid, *pid))
            .cloned()
            .collect();
        if !external.is_empty() {
            return external;
        }
    }
    unbound
        .into_iter()
        .filter(|(vid, pid, _, _)| !is_known_integrated_bt_device(*vid, *pid))
        .collect()
}
