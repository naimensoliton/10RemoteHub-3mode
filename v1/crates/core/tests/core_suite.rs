use remotehub_core::diagnostics::{CollectorStage, DiagnosticEvent, DiagnosticRing, ErrorReason};
use remotehub_core::gestures::{
    DEFAULT_HOLD_TIMEOUT_MS, DOUBLE_INTERVAL_MS, GestureEvent, HoldTracker, KeyGesture,
    LONG_PRESS_MS,
};
use remotehub_core::hid_reports::HidReports;
use remotehub_core::model::{
    Action, BACKUP_FORMAT_V1, HoldMode, ImportedConfigPayload, MicSource, RawKeyPacket,
    RemoteBackupBundle, RemoteLibrary, parse_import_json,
};
use remotehub_core::nine_key::{Composition, InputMode, PinyinDictionary};
use remotehub_core::photo::{Homography, PhotoError, Point2, rectify_rgba8, rectified_size};
use remotehub_core::protocols::{
    AtvVoiceSession, GenericBleSession, Usb0416Phase, Usb0416VoiceSession, VoiceProtocolId,
    fallback_ble_pair, pad_usb_0416_frame, parse_pnp_id,
};
use remotehub_core::source::{ChannelHealth, HealthCode, SourceStatus, TransportKind};
use remotehub_core::updater::{
    BUNDLED_UPDATE_PUBLIC_KEY_PEM, UpdateError, UpdatePreferences,
    build_pre_update_backup_filename, is_newer_version, parse_release_manifest,
    parse_rsa_public_key_pem, parse_sha256sums_for_asset, sanitize_asset_filename,
    sha256_hex_bytes, validate_update_url, verify_rsa_sha256_signature,
};
use std::path::PathBuf;

/// Standard boot-style keyboard descriptor extended up to usage 0xFF (covers 0416:0602 `#` = 0xCC).
const KEYBOARD_DESC: &[u8] = &[
    0x05, 0x01, // Usage Page (Generic Desktop)
    0x09, 0x06, // Usage (Keyboard)
    0xA1, 0x01, // Collection (Application)
    0x05, 0x07, //   Usage Page (Keyboard/Keypad)
    0x19, 0xE0, //   Usage Minimum (224)
    0x29, 0xE7, //   Usage Maximum (231)
    0x15, 0x00, //   Logical Minimum (0)
    0x25, 0x01, //   Logical Maximum (1)
    0x75, 0x01, //   Report Size (1)
    0x95, 0x08, //   Report Count (8)
    0x81, 0x02, //   Input (Data,Var,Abs)
    0x95, 0x01, //   Report Count (1)
    0x75, 0x08, //   Report Size (8)
    0x81, 0x01, //   Input (Const)
    0x95, 0x06, //   Report Count (6)
    0x75, 0x08, //   Report Size (8)
    0x15, 0x00, //   Logical Minimum (0)
    0x26, 0xFF, 0x00, // Logical Maximum (255)
    0x05, 0x07, //   Usage Page (Keyboard/Keypad)
    0x19, 0x00, //   Usage Minimum (0)
    0x2A, 0xFF, 0x00, // Usage Maximum (255)
    0x81, 0x00, //   Input (Data,Array)
    0xC0, // End Collection
];

/// Consumer Control descriptor with Report ID 2 (Volume Up/Down/Mute).
const CONSUMER_DESC: &[u8] = &[
    0x05, 0x0C, // Usage Page (Consumer)
    0x09, 0x01, // Usage (Consumer Control)
    0xA1, 0x01, // Collection (Application)
    0x85, 0x02, //   Report ID (2)
    0x19, 0x00, //   Usage Minimum (0)
    0x2A, 0x3C, 0x02, // Usage Maximum (0x023C)
    0x15, 0x00, //   Logical Minimum (0)
    0x26, 0x3C, 0x02, // Logical Maximum (0x023C)
    0x75, 0x10, //   Report Size (16)
    0x95, 0x01, //   Report Count (1)
    0x81, 0x00, //   Input (Data,Array)
    0xC0, // End Collection
];

#[test]
fn hid_reports_decodes_nonstandard_hash_and_rollover_and_consumer() {
    let mut kbd = HidReports::parse(KEYBOARD_DESC).unwrap();
    assert!(!kbd.has_ids);
    // Press `#` (0xCC = 204) + Left Ctrl (bit 0 -> 224)
    let ev1 = kbd.decode(&[0x01, 0x00, 0xCC, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(
        ev1,
        vec![("hid:7:204".to_string(), true), ("hid:7:224".to_string(), true)]
    );
    // Rollover error (0x01) must retain previous state and emit nothing.
    let ev_err = kbd.decode(&[0x01, 0x00, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01]).unwrap();
    assert!(ev_err.is_empty());
    // Release both
    let ev2 = kbd.decode(&[0x00, 0x00, 0x00, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(
        ev2,
        vec![("hid:7:204".to_string(), false), ("hid:7:224".to_string(), false)]
    );

    let mut consumer = HidReports::parse(CONSUMER_DESC).unwrap();
    assert!(consumer.has_ids);
    // Report ID 2, Volume Up = 0x00E9 (233)
    let c1 = consumer.decode(&[0x02, 0xE9, 0x00]).unwrap();
    assert_eq!(c1, vec![("hid:12:233".to_string(), true)]);
    let c2 = consumer.decode(&[0x02, 0x00, 0x00]).unwrap();
    assert_eq!(c2, vec![("hid:12:233".to_string(), false)]);
}

#[test]
fn ble_pnp_id_and_fallback_pair_match_python_golden_vectors() {
    let pnp = parse_pnp_id(&[2, 0x16, 0x04, 0x00, 0x03, 0x10, 0x01]);
    assert_eq!(pnp, (Some(2), 0x0416, 0x0300, Some(0x0110)));
    assert_eq!(fallback_ble_pair("AA:BB:CC:DD:EE:FF"), (61886, 3742));
}

#[test]
fn usb_0416_voice_session_handshake_audio_keepalive_and_stop() {
    let mut s = Usb0416VoiceSession::new();
    assert_eq!(s.phase(), Usb0416Phase::Idle);

    // A re-linking remote announces itself: confirm it, start nothing.
    let ev = s.feed_report(&[0x01, 0x86, 0x01, 0x0c, 0xf3, 0xde], 990);
    assert_eq!(s.phase(), Usb0416Phase::Idle);
    assert_eq!(ev.commands.len(), 1);
    assert_eq!(&ev.commands[0][..4], &[0x05, 0x00, 0x01, 0x01]);
    assert_eq!(ev.commands[0].len(), 64);

    // Receiver requests voice (voice key pressed)
    let ev = s.feed_report(&[0x01, 0x82, 0x03], 1000);
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep1);
    assert_eq!(ev.commands.len(), 2);
    assert_eq!(&ev.commands[0][..4], &[0x01, 0x82, 0x01, 0x00]);
    assert_eq!(&ev.commands[1][..4], &[0x01, 0x08, 0x01, 0x00]);

    // Step 1 ACK -> Step 2
    let ev = s.feed_report(&[0x01, 0x08, 0x01, 0x00], 1020);
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep2);
    assert_eq!(&ev.commands[0][..4], &[0x01, 0x01, 0x01, 0x00]);

    // Step 2 ACK -> Streaming
    let ev = s.feed_report(&[0x01, 0x01, 0x01, 0x00], 1040);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);
    assert_eq!(ev.voice, Some(true));

    // Tick immediately emits keepalive `01 0a 54 45`
    let tk = s.tick(1040);
    assert_eq!(tk.commands.len(), 1);
    assert_eq!(&tk.commands[0][..4], &[0x01, 0x0A, 0x54, 0x45]);

    // Feed a valid 64-byte `01 81` audio packet -> outputs 640 bytes of 16 kHz PCM
    let mut pkt = [0u8; 64];
    pkt[0] = 0x01;
    pkt[1] = 0x81;
    pkt[46..50].copy_from_slice(&1u32.to_le_bytes());
    pkt[50..54].copy_from_slice(&100u32.to_le_bytes());
    let ev = s.feed_report(&pkt, 1060);
    assert_eq!(ev.pcm_16k.len(), 640);
    assert_eq!(s.audio_frames, 1);

    // Host requests stop (`01 01 00 00`); if audio still arrives >200ms later, stop is retried once.
    let stop_ev = s.request_stop(1100);
    assert_eq!(stop_ev.voice, Some(false));
    assert_eq!(&stop_ev.commands[0][..4], &[0x01, 0x01, 0x00, 0x00]);
    assert_eq!(s.phase(), Usb0416Phase::Stopping);
    let alt_ev = s.feed_report(&pkt, 1350);
    assert_eq!(alt_ev.commands.len(), 1);
    assert_eq!(&alt_ev.commands[0][..4], &[0x01, 0x01, 0x00, 0x00]);

    // Settle back to Idle
    let _ = s.tick(1600);
    assert_eq!(s.phase(), Usb0416Phase::Idle);
}

#[test]
fn usb_0416_batch_xfda400_streams_without_handshake_acks() {
    // Packets read from a XFDA400_B receiver on 2026-11-29: a press opens with a filler frame
    // (counter 0xFFFFFFFF) and counts from 0 (0 twice); the receiver never sends the
    // `01 08 01 00` / `01 01 01 00` acknowledgements, and its second counter sits at byte 51.
    let hex = [
        "018100ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "0181011d00002e91d20ebd62687f54ba80df84588d9f4f123563a2bd895e747b4abacf7ece119f5c0cf6015909040000000000ff000000000000000000000000",
        "0181021d0000c0d67a60740b6410d01c3191b3e8dfeb4648b45732879d463e5a9b355e069945c150a3fb03d9532d0000000000ff000000000000000000000000",
        "0181011000006ddab6e52006a144028090d04cee061853e3346c198c77ab8a689784c51a24c660eddfc0aeece9bb010000000001000000000000000000000000",
        "018101020000babde6040ef0786ef742b2a464e165776231a820f698baac8d6adccdca77cbd87733a752a2fae9fb020000000001000000000000000000000000",
        "0181010000002ab832c67cdf0efd78462aa43e2f362b0922d5f232712da35cd7163e9cf41388e1c228bd043b4909030000000002000000000000000000000000",
    ];
    let pkts: Vec<Vec<u8>> = hex
        .iter()
        .map(|h| (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap()).collect())
        .collect();
    let mut s = Usb0416VoiceSession::new();
    assert_eq!(s.request_start(1000).commands.len(), 2);
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep1);
    // XFDA400_B requires `01 82 01 00` ACK for any `01 82 03 ... 01` press/bounce packet
    // even while the handshake or stream is already active; otherwise the receiver triggers a
    // USB watchdog reset ~0.87s later. The active phase must not be disturbed.
    let ack_busy = s.feed_report(&[0x01, 0x82, 0x03, 0, 0, 0, 0x01], 1010);
    assert_eq!(ack_busy.commands, vec![pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00])]);
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep1);
    // Its first audio opens the stream and immediately sends `01 01 01 00` so XFDA400_B
    // enters continuous streaming instead of stopping after its ~55-frame pre-roll; the
    // filler frame itself is not decoded.
    let ev = s.feed_report(&pkts[0], 1040);
    assert_eq!(ev.voice, Some(true));
    assert_eq!(ev.commands, vec![pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00])]);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);
    assert!(ev.pcm_16k.is_empty());
    // A bounced `01 82 03 ... 01 00 78` mid-stream must also be ACKed without stopping audio.
    let mid_bounce = s.feed_report(&[0x01, 0x82, 0x03, 0, 0, 0, 0x01, 0x00, 0x78], 1050);
    assert_eq!(mid_bounce.commands, vec![pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00])]);
    assert_eq!(mid_bounce.voice, None);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);
    let mut pcm = 0;
    for (i, p) in pkts[1..].iter().enumerate() {
        let ev = s.feed_report(p, 1060 + 20 * i as u64);
        assert_ne!(ev.voice, Some(false));
        pcm += ev.pcm_16k.len();
    }
    assert_eq!(pcm, 5 * 640);
    assert_eq!(s.gaps, 0);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);

    // XFDA400_B uses a 1-byte counter (byte 46) that wraps 255 -> 0 every 5.12 s: wrapping
    // from 255 to 0 must NOT count as a gap and must NOT reset the decoder mid-sentence.
    let mut wrap_s = Usb0416VoiceSession::new();
    let _ = wrap_s.request_start(1000);
    let mut f255 = pkts[3].clone();
    let mut f0 = pkts[4].clone();
    f255[46..50].copy_from_slice(&255u32.to_le_bytes());
    f0[46..50].copy_from_slice(&0u32.to_le_bytes());
    let ev1 = wrap_s.feed_report(&f255, 1040);
    assert_eq!(ev1.voice, Some(true));
    let ev2 = wrap_s.feed_report(&f0, 1060);
    assert_eq!(wrap_s.gaps, 0);
    let mut raw_dec = remotehub_codec_g7221::Decoder::new();
    let _ = raw_dec.decode(&f255[6..46]).unwrap();
    assert_eq!(
        ev2.pcm_16k,
        raw_dec.decode(&f0[6..46]).unwrap().to_vec(),
        "255 -> 0 wraparound must keep continuous decoder state"
    );

    // Late voice-key release packet (`01 82 03 00 00 00 00`) arriving while Idle must NOT
    // start a bogus voice handshake.
    let mut idle_s = Usb0416VoiceSession::new();
    let rel_ev = idle_s.feed_report(&[0x01, 0x82, 0x03, 0, 0, 0, 0x00, 0], 2000);
    assert!(rel_ev.commands.is_empty());
    assert_eq!(idle_s.phase(), Usb0416Phase::Idle);

    // Leading filler frame opens implicit streaming, must NOT arm the 450 ms release-gap timer
    // before real audio arrives (waits up to 2000 ms NO_AUDIO_TIMEOUT), and keepalive failure
    // backs off keepalives for the rest of the implicit take (matches macOS Capture.c).
    let mut filler_s = Usb0416VoiceSession::new();
    let _ = filler_s.request_start(1000);
    let open_ev = filler_s.feed_report(&pkts[0], 1040);
    assert_eq!(open_ev.voice, Some(true));
    assert!(filler_s.is_implicit_stream());
    let ka1 = filler_s.tick(1040);
    assert_eq!(ka1.commands.len(), 1);
    assert_eq!(&ka1.commands[0][..4], &[0x01, 0x0A, 0x54, 0x45]);
    filler_s.note_keepalive_failed();
    // 700 ms after filler (> 450 ms release gap, < 2000 ms no-audio timeout): MUST still stay
    // streaming AND must not emit another keepalive after keepalive backoff!
    let mid = filler_s.tick(1740);
    assert_eq!(filler_s.phase(), Usb0416Phase::Streaming);
    assert!(mid.commands.is_empty());
    assert!(mid.voice.is_none());
    // Past 2000 ms with no real audio -> closes cleanly with `voice_no_audio_timeout`.
    let end = filler_s.tick(3100);
    assert_eq!(filler_s.phase(), Usb0416Phase::Idle);
    assert_eq!(end.voice, Some(false));
    assert_eq!(end.warnings, vec!["voice_no_audio_timeout".to_string()]);
    assert!(!filler_s.is_implicit_stream());
    // Idle sync backoff defers the next `01 08 01 00` until the requested interval elapses.
    filler_s.note_idle_sync_backoff(3100, 20_000);
    assert!(filler_s.tick(15_000).commands.is_empty());
    assert_eq!(filler_s.tick(23_100).commands.len(), 1);
}

#[test]
fn usb_0416_0601_xfrb303_voice_session_full_lifecycle() {
    use remotehub_core::protocols::{
        RECEIVER_0416_0601, Usb0416Variant, is_usb_0416_receiver,
    };

    assert!(is_usb_0416_receiver(0x0416, 0x0601));
    assert!(is_usb_0416_receiver(0x0416, 0x0602));
    assert!(!is_usb_0416_receiver(0x0416, 0x0300));
    assert_eq!(
        VoiceProtocolId::parse("usb-0416-0601"),
        Some(VoiceProtocolId::Usb04160602)
    );

    let mut s = Usb0416VoiceSession::new_for_product(RECEIVER_0416_0601.1);
    assert_eq!(s.variant(), Usb0416Variant::Pid0601);
    assert_eq!(
        &Usb0416VoiceSession::ready_handshake_frame_for(Usb0416Variant::Pid0601)[..4],
        &[0x01, 0x07, 0x05, 0x00]
    );

    // 1. Idle heartbeat fires every 5 s with `01 07 05 00`.
    assert!(s.tick(1_000).commands.is_empty());
    assert!(s.tick(5_999).commands.is_empty());
    let hb = s.tick(6_000);
    assert_eq!(hb.commands, vec![pad_usb_0416_frame(&[0x01, 0x07, 0x05, 0x00])]);

    // 2. Voice key press (`01 82 03 ... [6]=1`) immediately answers `01 82 01` + `01 01 01` (skips `01 08`).
    let mut key_down = [0u8; 64];
    key_down[0] = 0x01;
    key_down[1] = 0x82;
    key_down[2] = 0x03;
    key_down[6] = 0x01;
    let ev = s.feed_report(&key_down, 6_100);
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep2);
    assert_eq!(
        ev.commands,
        vec![
            pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]),
            pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]),
        ]
    );

    // 3. Receiver ACKs `01 01 01 00` -> Streaming opens.
    let ack = pad_usb_0416_frame(&[0x01, 0x01, 0x01, 0x00]);
    let ev = s.feed_report(&ack, 6_120);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);
    assert_eq!(ev.voice, Some(true));

    // 4. Ten audio frames with non-sequential trailer bytes at [46..50] decode cleanly (no seq-gap abort!).
    for i in 0..10u8 {
        let mut frame = [0u8; 64];
        frame[0] = 0x01;
        frame[1] = 0x81;
        frame[2] = 0x01;
        frame[46] = i.wrapping_mul(17);
        frame[47] = 0xAA;
        let out = s.feed_report(&frame, 6_140 + u64::from(i) * 20);
        assert_eq!(s.phase(), Usb0416Phase::Streaming);
        assert_eq!(out.pcm_16k.len(), 640);
        assert!(out.warnings.is_empty());
    }
    assert_eq!(s.audio_frames, 10);

    // 5. Voice key release (`01 82 03 ... [6]=0`) sends `01 82 01` + `01 01 00` and emits voice=false.
    let mut key_up = [0u8; 64];
    key_up[0] = 0x01;
    key_up[1] = 0x82;
    key_up[2] = 0x03;
    key_up[6] = 0x00;
    let rel = s.feed_report(&key_up, 6_400);
    assert_eq!(s.phase(), Usb0416Phase::Stopping);
    assert_eq!(rel.voice, Some(false));
    assert_eq!(
        rel.commands,
        vec![
            pad_usb_0416_frame(&[0x01, 0x82, 0x01, 0x00]),
            pad_usb_0416_frame(&[0x01, 0x01, 0x00, 0x00]),
        ]
    );

    // 6. Explicit audio end marker (`01 81 00 FF ...`) cleanly returns to Idle.
    let mut end_pkt = [0u8; 64];
    end_pkt[0] = 0x01;
    end_pkt[1] = 0x81;
    end_pkt[2] = 0x00;
    end_pkt[3] = 0xFF;
    let fin = s.feed_report(&end_pkt, 6_420);
    assert_eq!(s.phase(), Usb0416Phase::Idle);
    assert!(fin.pcm_16k.is_empty());

    // 7. Explicit audio end marker while still Streaming immediately emits voice=false & resets to Idle.
    let _ = s.feed_report(&key_down, 7_000);
    let _ = s.feed_report(&ack, 7_020);
    assert_eq!(s.phase(), Usb0416Phase::Streaming);
    let fin2 = s.feed_report(&end_pkt, 7_100);
    assert_eq!(s.phase(), Usb0416Phase::Idle);
    assert_eq!(fin2.voice, Some(false));
    assert!(fin2.pcm_16k.is_empty());
}

#[test]
fn atv_voice_v10_follows_google_remote_bytes() {
    // Bytes from the original `18D1:9450` remote (HID 0x0110 / FW 26.2) as logged by remote-buddy.
    let mut atv = AtvVoiceSession::new(true);
    assert_eq!(AtvVoiceSession::caps_command(), vec![0x0A, 0x01, 0x00, 0x00, 0x03, 0x03]);
    let _ = atv.on_ctl(&[0x0B, 0x01, 0x00, 0x02, 0x03, 0x00, 0xA0, 0x00, 0x00]);
    assert_eq!(atv.frame_size, 160);
    assert_eq!(atv.codecs_supported, 0x02);

    // Voice key: the remote opens the stream itself (04 <hold-to-talk> <16 kHz> <id>), then 08.
    let start = atv.on_ctl(&[0x04, 0x03, 0x02, 0x07]);
    assert_eq!(start.voice, Some(true));
    assert_eq!(atv.sample_rate, 16_000);
    let search = atv.on_ctl(&[0x08]);
    assert!(search.commands.is_empty() && search.voice.is_none() && atv.active);

    // Headerless ADPCM: every byte is audio (2 samples), decoder seeded by AUDIO_SYNC.
    let _ = atv.on_ctl(&[0x0A, 0x02, 0x00, 0x01, 0x01, 0x00, 0x05]);
    let audio = atv.on_rx(&[0x00; 160]);
    assert_eq!(audio.pcm_16k.len(), 160 * 2 * 2);
    // 128-byte notifications (the 0x011B compatible batch) decode the same way.
    assert_eq!(atv.on_rx(&[0x00; 128]).pcm_16k.len(), 128 * 2 * 2);

    // MIC_EXTEND with the stream id every 10 s keeps it past the ~60 s limit.
    assert!(atv.tick(1_000).commands.is_empty());
    assert!(atv.tick(10_999).commands.is_empty());
    assert_eq!(atv.tick(11_000).commands, vec![vec![0x0E, 0x07]]);

    let stop = atv.on_ctl(&[0x00]);
    assert_eq!(stop.voice, Some(false));
    assert!(!atv.active);
    assert!(atv.tick(30_000).commands.is_empty());

    // Host-opened stream (toggle / on-request): MIC_OPEN is `0c 00`, MIC_CLOSE echoes the id.
    let open = atv.on_ctl(&[0x08]);
    assert_eq!(open.voice, Some(true));
    assert_eq!(open.commands, vec![vec![0x0C, 0x00]]);
    assert!(atv.on_ctl(&[0x04, 0x00, 0x02, 0x03]).voice.is_none());
    assert_eq!(atv.stop_voice().commands, vec![vec![0x0D, 0x03]]);
}

#[test]
fn atv_voice_v04_keeps_framed_8k_audio() {
    let mut atv = AtvVoiceSession::new(true);
    // CAPS_RESP v0.4: 2-byte codecs (8 kHz only), frame_size 26 (6-byte header + 20 ADPCM).
    let _ = atv.on_ctl(&[0x0B, 0x00, 0x04, 0x00, 0x01, 0x00, 0x1A, 0x00, 0x00]);
    assert_eq!(atv.frame_size, 26);

    let open = atv.on_ctl(&[0x08]);
    assert_eq!(open.voice, Some(true));
    assert_eq!(open.commands, vec![vec![0x0C]]);
    assert_eq!(atv.sample_rate, 8_000);

    // 20 ADPCM bytes -> 40 8 kHz samples -> 80 16 kHz samples -> 160 PCM bytes
    let mut frame = vec![0u8; 26];
    frame[6..26].fill(0x23);
    assert_eq!(atv.on_rx(&frame).pcm_16k.len(), 160);
    assert!(atv.tick(60_000).commands.is_empty(), "no MIC_EXTEND before v1.0");

    let stop = atv.on_ctl(&[0x00]);
    assert_eq!(stop.voice, Some(false));
    assert_eq!(atv.stop_voice().commands, vec![vec![0x0D]]);
}

#[test]
fn generic_ble_session_releases_held_keys_on_disconnect() {
    let mut ble = GenericBleSession::new(CONSUMER_DESC).unwrap();
    let down = ble.feed(0x02, &[0xE9, 0x00]);
    assert_eq!(down.keys, vec![("hid:12:233".to_string(), true)]);
    let disc = ble.disconnect();
    assert_eq!(disc.keys, vec![("hid:12:233".to_string(), false)]);
}

#[test]
fn config_migrates_v03_remotes_losslessly_and_ablates_legacy_app_and_fixed_model() {
    let v03_json = r#"{
        "version": 2,
        "active": "remote-1",
        "settings": {},
        "remotes": [
            {
                "id": "remote-1",
                "name": "遥控器 0416:0602",
                "model_id": "usb-0416-0602",
                "connections": [{"transport": "USB", "vendor": 1046, "product": 1538, "units": []}],
                "voice": {
                    "voice_source": "remote",
                    "voice_keys": "alt",
                    "voice_mode": "hold",
                    "record_mode": "hold",
                    "gain": 12
                },
                "active_profile_id": "prof-1",
                "profiles": [
                    {
                        "id": "prof-1",
                        "name": "默认方案",
                        "vendor": 1046,
                        "product": 1538,
                        "serial": "legacy-serial-should-strip",
                        "version": 1,
                        "buttons": [
                            {
                                "id": "btn-1",
                                "name": "确定",
                                "trigger": "hid:7:40",
                                "action": {"kind": "app", "keys": [], "target": "/Applications/Notes.app", "application": "", "text": "", "cells": [], "steps": [], "enter": false, "spec": {}},
                                "double_action": {"kind": "mac_shortcut", "keys": [], "target": "晚安模式", "application": "", "text": "", "cells": [], "steps": [], "enter": false, "spec": {}},
                                "long_action": {"kind": "none", "keys": [], "target": "", "application": "", "text": "", "cells": [], "steps": [], "enter": false, "spec": {}},
                                "rect": [0.1, 0.2, 0.2, 0.1],
                                "role": "ok"
                            },
                            {
                                "id": "tv-voice",
                                "name": "语音",
                                "trigger": "hid:7:234",
                                "action": {"kind": "voice", "keys": [], "target": "", "application": "", "text": "", "cells": [], "steps": [], "enter": false, "spec": {}},
                                "double_action": {"kind": "none"},
                                "long_action": {"kind": "none"},
                                "rect": [0.4, 0.4, 0.1, 0.1],
                                "role": "voice"
                            }
                        ],
                        "app_layers": []
                    }
                ]
            }
        ]
    }"#;

    let lib = RemoteLibrary::from_json_str(v03_json).unwrap();
    let r = lib.active_remote().unwrap();
    // Legacy `model_id == "usb-0416-0602"` becomes unified remote with explicit `voice_protocol`.
    assert_eq!(r.voice_protocol, Some(VoiceProtocolId::Usb04160602));
    assert_eq!(r.voice.mic_source, MicSource::Remote);
    // Legacy `"kind": "app"` upgraded to `Action::ToggleApp`.
    let btn1 = &r.profiles[0].buttons[0];
    assert_eq!(
        btn1.action,
        Action::ToggleApp {
            target: "/Applications/Notes.app".to_string()
        }
    );
    assert_eq!(
        btn1.double_action,
        Action::MacShortcut {
            target: "晚安模式".to_string()
        }
    );

    // Round-trip serialization omits legacy `model_id` and `serial`.
    let out = lib.to_json_pretty(Some("darwin")).unwrap();
    assert!(!out.contains("legacy-serial-should-strip"));
    assert!(!out.contains("\"model_id\""));
    let reloaded = RemoteLibrary::from_json_str(&out).unwrap();
    assert_eq!(reloaded, lib);
}

#[test]
fn gestures_and_holds_are_deterministic_and_bounded() {
    let single = Action::Shortcut {
        keys: vec!["cmd".into(), "c".into()],
    };
    let double = Action::Shortcut {
        keys: vec!["cmd".into(), "v".into()],
    };
    let mut g = KeyGesture::new(single.clone(), double.clone(), Action::None);

    // Holding past LONG_PRESS_MS with unassigned long_action must NOT fall back to single.
    assert!(g.handle(true, 100).is_empty());
    assert!(g.tick(100 + LONG_PRESS_MS).is_empty());
    assert!(g.handle(false, 100 + LONG_PRESS_MS + 50).is_empty());

    // Quick double tap fires double action immediately on second press.
    assert!(g.handle(true, 1000).is_empty());
    assert!(g.handle(false, 1050).is_empty());
    let ev = g.handle(true, 1150);
    assert_eq!(ev, vec![GestureEvent::Triggered(double)]);
    assert!(g.handle(false, 1200).is_empty());

    // Single tap fires after DOUBLE_INTERVAL_MS
    assert!(g.handle(true, 2000).is_empty());
    assert!(g.handle(false, 2040).is_empty());
    let ev = g.tick(2040 + DOUBLE_INTERVAL_MS);
    assert_eq!(ev, vec![GestureEvent::Triggered(single)]);

    // HoldTracker expires after 60s and releases all on shutdown
    let mut holds = HoldTracker::new();
    holds.hold("k1", vec!["shift".to_string()], 500, DEFAULT_HOLD_TIMEOUT_MS);
    assert!(holds.owned("k1"));
    assert!(holds.expire_due(500 + DEFAULT_HOLD_TIMEOUT_MS - 1).is_empty());
    let expired = holds.expire_due(500 + DEFAULT_HOLD_TIMEOUT_MS);
    assert_eq!(expired.len(), 1);
    assert!(holds.is_empty());

    // Hold gesture on long press pairs Triggered + Released
    let hold_act = Action::Hold {
        keys: vec!["shift".into()],
        target: HoldMode::Hold,
    };
    let mut g2 = KeyGesture::new(Action::None, Action::None, hold_act.clone());
    assert!(g2.handle(true, 0).is_empty());
    assert_eq!(
        g2.tick(LONG_PRESS_MS),
        vec![GestureEvent::Triggered(hold_act.clone())]
    );
    assert_eq!(
        g2.handle(false, LONG_PRESS_MS + 100),
        vec![GestureEvent::Released(hold_act)]
    );
}

#[test]
fn nine_key_lookup_matches_python_golden_vectors_on_real_dictionary() {
    let dict_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../desktop/remotehub/assets/pinyin-simp-dictionary.txt");
    let dict = PinyinDictionary::from_path(&dict_path).expect("load bundled dictionary");

    let top5 = |q: &str| -> Vec<(String, usize)> {
        dict.lookup(q)
            .into_iter()
            .take(5)
            .map(|c| (c.text, c.consumed))
            .collect()
    };

    assert_eq!(
        top5("64426"),
        vec![
            ("你好".into(), 5),
            ("你敢".into(), 5),
            ("米高".into(), 5),
            ("你".into(), 2),
            ("嗯".into(), 2),
        ]
    );
    assert_eq!(
        top5("94664486"),
        vec![
            ("中国".into(), 8),
            ("中古".into(), 7),
            ("中国人".into(), 8),
            ("中国队".into(), 8),
            ("中国特色".into(), 8),
        ]
    );
    assert_eq!(
        top5("24"),
        vec![
            ("比".into(), 2),
            ("爱".into(), 2),
            ("唉".into(), 2),
            ("次".into(), 2),
            ("哎".into(), 2),
        ]
    );

    // Test Composition ABC multitap + mode switching
    let mut comp = Composition::new(Some(&dict));
    comp.cycle_mode();
    assert_eq!(comp.mode, InputMode::Abc);
    comp.enter_digit('2', 100);
    assert_eq!(comp.text(), "a");
    comp.enter_digit('2', 300); // within 700ms -> b
    assert_eq!(comp.text(), "b");
    comp.enter_digit('2', 1200); // after 700ms -> ba
    assert_eq!(comp.text(), "ba");
    assert!(comp.go_back());
    assert_eq!(comp.text(), "b");
}

#[test]
fn photo_homography_and_rectify_work_without_numpy() {
    let corners = [
        Point2 { x: 10.0, y: 10.0 },
        Point2 { x: 50.0, y: 10.0 },
        Point2 { x: 50.0, y: 90.0 },
        Point2 { x: 10.0, y: 90.0 },
    ];
    assert_eq!(rectified_size(100, 100, corners), Ok((40, 80)));

    let h = Homography::from_rect_to_quad(40.0, 80.0, corners).unwrap();
    let p0 = h.map(0.0, 0.0);
    let p1 = h.map(40.0, 80.0);
    assert!((p0.x - 10.0).abs() < 1e-6 && (p0.y - 10.0).abs() < 1e-6);
    assert!((p1.x - 50.0).abs() < 1e-6 && (p1.y - 90.0).abs() < 1e-6);

    // Solid color image rectifies faithfully
    let src = vec![0x42u8; 100 * 100 * 4];
    let (w, h_out, out) = rectify_rgba8(&src, 100, 100, corners).unwrap();
    assert_eq!((w, h_out), (40, 80));
    assert!(out.iter().all(|&b| b == 0x42));

    // Counter-clockwise quad is rejected
    let ccw = [corners[0], corners[3], corners[2], corners[1]];
    assert_eq!(rectified_size(100, 100, ccw), Err(PhotoError::NotConvexClockwise));
}

#[test]
fn source_status_decouples_keys_from_voice_and_diagnostic_ring_bounds() {
    let status = SourceStatus {
        source_id: "usb:0416:0602".into(),
        transport: TransportKind::UsbDirect,
        keys: ChannelHealth::Ready,
        voice: ChannelHealth::Unavailable {
            code: HealthCode::DriverInterfaceInactive,
            hint: "请重新插拔接收器".into(),
        },
        exclusive_keys: true,
    };
    assert!(status.keys_ready());
    assert!(!status.voice_ready());

    let mut ring = DiagnosticRing::new(16);
    for i in 0..25 {
        ring.push(DiagnosticEvent::Collector {
            stage: CollectorStage::Retry,
            interface: Some(3),
            errno: Some(i),
        });
    }
    ring.push(DiagnosticEvent::Error {
        reason: ErrorReason::DriverInterfaceInactive,
    });
    assert_eq!(ring.snapshot().len(), 16);
}

#[test]
fn backup_bundle_preserves_photos_settings_and_raw_key_packets_for_empty_install_restore() {
    let raw_v03 = r#"{
        "version": 2,
        "active": "remote-1",
        "settings": {},
        "remotes": [
            {
                "id": "remote-1",
                "name": "客厅遥控器",
                "connections": [{"transport": "USB", "vendor": 1046, "product": 1538, "units": []}],
                "voice_protocol": "usb-0416-0602",
                "voice": {
                    "mic_source": "remote",
                    "preset": "wechat",
                    "trigger_keys": ["alt"],
                    "trigger_mode": "hold",
                    "record_mode": "hold",
                    "gain_db": 12.0,
                    "auto_focus": true,
                    "app_layers_enabled": true
                },
                "active_profile_id": "prof-1",
                "profiles": [
                    {
                        "id": "prof-1",
                        "name": "日常桌面",
                        "vendor": 1046,
                        "product": 1538,
                        "image": "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=",
                        "version": 1,
                        "buttons": [
                            {
                                "id": "tv-up",
                                "name": "上",
                                "trigger": "hid:7:82",
                                "raw_packet": {
                                    "source": "captured",
                                    "transport": "usb_direct",
                                    "vendor": 1046,
                                    "product": 1538,
                                    "interface": 0,
                                    "usage_page": 7,
                                    "usage": 82,
                                    "press_hex": "0000520000000000",
                                    "release_hex": "0000000000000000"
                                },
                                "action": {"kind": "common", "target": "scroll_up"},
                                "double_action": {"kind": "none"},
                                "long_action": {"kind": "none"},
                                "rect": [0.3, 0.2, 0.1, 0.1]
                            },
                            {
                                "id": "tv-vol-up",
                                "name": "音量 +",
                                "trigger": "hid:12:233",
                                "action": {"kind": "common", "target": "volume_up"},
                                "double_action": {"kind": "none"},
                                "long_action": {"kind": "none"},
                                "rect": [0.2, 0.5, 0.1, 0.1]
                            }
                        ],
                        "app_layers": []
                    }
                ]
            }
        ]
    }"#;

    let lib = RemoteLibrary::from_json_str(raw_v03).unwrap();
    let remote = lib.active_remote().unwrap();
    let bundle = RemoteBackupBundle::from_remote(remote, "1.0.0", 1_763_988_000);
    assert_eq!(bundle.format, BACKUP_FORMAT_V1);
    assert_eq!(bundle.remotes.len(), 1);

    let exported = bundle.to_json_pretty(Some("darwin")).unwrap();
    let parsed = parse_import_json(&exported, Some("darwin")).unwrap();
    match &parsed {
        ImportedConfigPayload::Remotes {
            remotes,
            from_backup,
            ..
        } => {
            assert!(*from_backup);
            let prof = &remotes[0].profiles[0];
            // Embedded base64 photo preserved
            assert!(prof.image.starts_with("iVBORw0KGgo"));
            // Live-captured raw packet preserved untouched
            let up_pkt = prof.buttons[0].raw_packet.as_ref().unwrap();
            assert_eq!(up_pkt.source, "captured");
            assert_eq!(up_pkt.interface, Some(0));
            assert_eq!(up_pkt.press_hex, "0000520000000000");
            assert_eq!(up_pkt.release_hex, "0000000000000000");
            // Uncaptured button gets canonical derived raw packet on export (`233 = 0x00E9` -> `e900`)
            let vol_pkt = prof.buttons[1].raw_packet.as_ref().unwrap();
            assert_eq!(vol_pkt.source, "derived");
            assert_eq!(vol_pkt.usage_page, Some(12));
            assert_eq!(vol_pkt.usage, Some(233));
            assert_eq!(vol_pkt.press_hex, "e900");
            assert_eq!(vol_pkt.release_hex, "0000");
        }
        other => panic!("expected Remotes backup payload, got {other:?}"),
    }

    // Importing into a brand-new EMPTY installation restores everything!
    let mut fresh = RemoteLibrary::default();
    let summary = fresh.apply_imported_payload(parsed, false).unwrap();
    assert_eq!(summary.imported_remotes, 1);
    assert_eq!(summary.imported_profiles, 1);
    assert_eq!(summary.imported_buttons, 2);
    assert_eq!(summary.raw_packets_present, 2);
    assert_eq!(summary.photos_present, 1);
    assert_eq!(fresh.remotes.len(), 1);
    assert_eq!(fresh.active_remote().unwrap().name, "客厅遥控器");
    assert_eq!(fresh.active_remote().unwrap().voice.mic_source, MicSource::Remote);
    fresh.validate(Some("darwin")).unwrap();
}

#[test]
fn smart_import_recovers_trigger_from_raw_packet_and_merges_live_capture() {
    // 1. Legacy single profile where trigger was empty but raw_packet holds usage_page/usage
    let legacy_profile = r#"{
        "id": "p-legacy",
        "name": "旧方案",
        "vendor": 1046,
        "product": 1538,
        "image": "iVBORw0KGgo=",
        "version": 1,
        "buttons": [
            {
                "id": "b1",
                "name": "确定",
                "trigger": "",
                "raw_packet": {
                    "source": "captured",
                    "transport": "usb_direct",
                    "vendor": 1046,
                    "product": 1538,
                    "usage_page": 7,
                    "usage": 40,
                    "press_hex": "0000280000000000"
                },
                "action": {"kind": "common", "target": "play_pause"},
                "double_action": {"kind": "none"},
                "long_action": {"kind": "none"},
                "rect": [0.3, 0.3, 0.2, 0.1]
            }
        ],
        "app_layers": []
    }"#;
    let payload = parse_import_json(legacy_profile, Some("darwin")).unwrap();
    let mut empty_lib = RemoteLibrary::default();
    empty_lib.apply_imported_payload(payload, false).unwrap();
    let restored = &empty_lib.remotes[0].profiles[0].buttons[0];
    assert_eq!(restored.trigger, "hid:7:40");

    // 2. RawKeyPacket::merge_observed upgrades derived -> captured and avoids redundant writes
    let mut pkt = RawKeyPacket::derive_from_trigger("hid:7:82", 0x0416, 0x0602, "usb_direct")
        .unwrap();
    assert_eq!(pkt.source, "derived");

    let live_down = RawKeyPacket {
        source: "captured".into(),
        transport: "usb_direct".into(),
        vendor: 0x0416,
        product: 0x0602,
        interface: Some(0),
        report_id: None,
        usage_page: Some(7),
        usage: Some(82),
        press_hex: "0000520000000000".into(),
        release_hex: String::new(),
    };
    assert!(pkt.merge_observed(&live_down, true));
    assert_eq!(pkt.source, "captured");
    assert_eq!(pkt.interface, Some(0));
    // Upgrading from derived -> captured on key-down cleared derived release_hex so live release records cleanly
    assert!(pkt.release_hex.is_empty());
    // Pressing again with same packet causes NO redundant change
    assert!(!pkt.merge_observed(&live_down, true));

    let live_up = RawKeyPacket {
        source: "captured".into(),
        transport: "usb_direct".into(),
        vendor: 0x0416,
        product: 0x0602,
        interface: Some(0),
        report_id: None,
        usage_page: Some(7),
        usage: Some(82),
        press_hex: String::new(),
        release_hex: "0000000000000000".into(),
    };
    assert!(pkt.merge_observed(&live_up, false));
    assert_eq!(pkt.release_hex, "0000000000000000");
    assert!(!pkt.merge_observed(&live_up, false));
}

#[test]
fn updater_semver_manifests_checksums_and_security_guards() {
    // 1. SemVer precedence including pre-release -> stable upgrade
    assert!(is_newer_version("1.0.0-alpha.1", "1.0.0").unwrap());
    assert!(is_newer_version("1.0.0", "1.0.1").unwrap());
    assert!(is_newer_version("1.0.9", "1.1.0").unwrap());
    assert!(!is_newer_version("1.0.0", "v1.0.0").unwrap());
    assert!(!is_newer_version("1.2.0", "1.1.9").unwrap());

    // 2. HTTPS enforcement & filename traversal rejection
    assert!(validate_update_url("http://example.com/latest.json", false).is_err());
    assert!(validate_update_url("https://example.com/latest.json", false).is_ok());
    assert!(validate_update_url("http://127.0.0.1:9999/latest.json", true).is_ok());
    assert!(sanitize_asset_filename("../evil.pkg").is_err());
    assert!(sanitize_asset_filename("payload.sh").is_err());
    assert!(sanitize_asset_filename("10RemoteHub-1.0.1-macos-arm64-Setup.pkg").is_ok());

    // 3. GitHub Releases API parsing selects right platform asset + SHA256SUMS
    let gh_json = r###"{
        "tag_name": "v1.0.1",
        "published_at": "2026-11-25T08:00:00Z",
        "html_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/tag/v1.0.1",
        "body": "## 更新说明\n- 新增应用内升级与自动备份",
        "assets": [
            {
                "name": "10RemoteHub-1.0.1-macos-arm64-Setup.pkg",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-macos-arm64-Setup.pkg",
                "size": 3500000
            },
            {
                "name": "10RemoteHub-1.0.1-win-x64-Setup.exe",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-win-x64-Setup.exe",
                "size": 2900000
            },
            {
                "name": "SHA256SUMS",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/SHA256SUMS",
                "size": 240
            }
        ]
    }"###;
    let mac = parse_release_manifest(gh_json, "macos-arm64", false).unwrap();
    assert_eq!(mac.version, "1.0.1");
    assert_eq!(mac.asset_name, "10RemoteHub-1.0.1-macos-arm64-Setup.pkg");
    assert!(mac.checksums_url.as_deref().unwrap().ends_with("SHA256SUMS"));

    let win = parse_release_manifest(gh_json, "win-x64", false).unwrap();
    assert_eq!(win.asset_name, "10RemoteHub-1.0.1-win-x64-Setup.exe");

    // 4. SHA256SUMS parser matches exact asset hash
    let hash_mac = sha256_hex_bytes(b"fake-pkg-bytes");
    let sums = format!(
        "{hash_mac}  artifacts/10RemoteHub-1.0.1-macos-arm64-Setup.pkg\n0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef *10RemoteHub-1.0.1-win-x64-Setup.exe\n"
    );
    assert_eq!(
        parse_sha256sums_for_asset(&sums, &mac.asset_name).as_deref(),
        Some(hash_mac.as_str())
    );

    // 5. Custom latest.json manifest parsing
    let latest_json = format!(
        r#"{{
            "version": "1.1.0",
            "published_at": "2026-12-01T00:00:00Z",
            "notes": "- 自定义镜像测试",
            "release_url": "https://mirror.example.com/releases/v1.1.0",
            "platforms": {{
                "macos-arm64": {{
                    "url": "https://mirror.example.com/10RemoteHub-1.1.0-macos-arm64-Setup.pkg",
                    "sha256": "{hash_mac}",
                    "size": 3600000
                }}
            }}
        }}"#
    );
    let custom = parse_release_manifest(&latest_json, "macos-arm64", false).unwrap();
    assert_eq!(custom.version, "1.1.0");
    assert_eq!(custom.expected_sha256.as_deref(), Some(hash_mac.as_str()));
    assert_eq!(
        parse_release_manifest(&latest_json, "win-x64", false),
        Err(UpdateError::AssetNotFound("win-x64".to_string()))
    );

    // 6. UpdatePreferences round-trip in RemoteLibrary.settings & backup filename
    let mut map = serde_json::Map::new();
    let prefs = UpdatePreferences {
        auto_check: false,
        feed_url: "https://mirror.example.com/latest.json".to_string(),
        skipped_version: "1.0.1".to_string(),
    };
    prefs.apply_to_settings(&mut map);
    assert_eq!(UpdatePreferences::from_settings(&map), prefs);
    assert_eq!(
        build_pre_update_backup_filename("1.0.0", "1.0.1", 1_764_000_000),
        "pre-update-v1.0.0-to-v1.0.1-1764000000.json"
    );

    // 7. Bundled publisher public key parses cleanly (3072-bit RSA, e = 65537) and RSA-SHA256
    //    verifier matches genuine OpenSSL `dgst -sha256 -sign` output while rejecting tampering.
    let (pub_n, pub_e) = parse_rsa_public_key_pem(BUNDLED_UPDATE_PUBLIC_KEY_PEM).unwrap();
    assert_eq!(pub_n.len(), 384);
    assert_eq!(pub_e, vec![0x01, 0x00, 0x01]);

    let test_pub_pem = "\
-----BEGIN PUBLIC KEY-----
MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAxkH/L8jytvRkW1Ln5mij
jkkxa1IjsashE9OMn56SGZxWSps8mb9NlhhlHZ4Cd08/LZg1ktct+eDkzc8GIjp1
viXCKQRprNkjArwh/bKxqeQntaYcyyhmmdNoWQ6gUfWY2XOqcoNnSpql83TTHQCg
M3/yE8/9+3IQLwlLbPtuTyjuaeszEkMA3rlqfsx2V5kntB6q7KxiH9RcuX/YhChI
YLt/nd6y+W+bMjrF5u2E009N8Hf70qO9lhJlkunWVejXu2JDb+ObV9XQfYzfUMZn
ZQXb/UB1JLtdJaAdApyEPqinIECFvGpXMoboxgUw9m1XMzGlvbmNvOHuLXLzdjVc
cQIDAQAB
-----END PUBLIC KEY-----";
    let openssl_sig_hex = "15e4fa4cf2b8499956372ef363e11884ebec41107e822882534abf2bc2638f55730e455c8b374f2b9820c0d5ca5cad15acfb059f670993c941420c0e2fb3e0a6eff33847e8e7c75e457290f90017bc9077a4f7d7c53230a6fee7ef8c6a436548703f41be7b1dba40224feb05bf7756302b42df15047289ecffe51f2784c5d796bff7a894802da111825e89d317495420bd90d053227b698d90ba45b4155f08466f7cb6c16a36b00c6c94d8bb0b9eb832d09ba49e1f5d8d297bee34b211e1458c7c4a4e8a038efec6c30cfea6b92ef13d0d8e99a4bb4b7487a511cc4ed34fd16dea5f1cc6a50d5616c0699344731c585f993a02bd4f35d5e595579d1c38dc6a73";
    let openssl_sig: Vec<u8> = (0..openssl_sig_hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&openssl_sig_hex[i..i + 2], 16).unwrap())
        .collect();
    let msg = b"10RemoteHub signed release manifest test vector v1.0.1\n";
    verify_rsa_sha256_signature(msg, &openssl_sig, test_pub_pem).unwrap();
    // Tampered message rejected
    assert!(verify_rsa_sha256_signature(b"10RemoteHub tampered\n", &openssl_sig, test_pub_pem).is_err());
    // Tampered signature rejected
    let mut bad_sig = openssl_sig.clone();
    bad_sig[0] ^= 0x01;
    assert!(verify_rsa_sha256_signature(msg, &bad_sig, test_pub_pem).is_err());
    // Empty signature rejected
    assert!(verify_rsa_sha256_signature(msg, &[], test_pub_pem).is_err());
}

#[test]
fn repeat_single_validation_and_coexistence_with_double_click() {
    use remotehub_core::gestures::REPEAT_INITIAL_DELAY_MS;
    use remotehub_core::model::{Button, Profile};

    // 1. Round-trip serialization & gesture-slot validation
    let raw = r#"{"kind":"repeat_single"}"#;
    let parsed: Action = serde_json::from_str(raw).unwrap();
    assert_eq!(parsed, Action::RepeatSingle);
    assert_eq!(serde_json::to_string(&parsed).unwrap(), raw);

    // 2. Without double-click, KeyGesture::needed is false (zero-latency tap + repeat in engine)
    assert!(!KeyGesture::needed(&Action::None, &Action::RepeatSingle));

    // 3. With double-click + RepeatSingle, KeyGesture handles ALL 3 gestures cleanly!
    let single = Action::Shortcut {
        keys: vec!["backspace".into()],
    };
    let double = Action::Common {
        target: "select_all".into(),
    };
    assert!(KeyGesture::needed(&double, &Action::RepeatSingle));
    let mut g = KeyGesture::new(single.clone(), double.clone(), Action::RepeatSingle);

    // Quick single tap (< 360ms) -> waits DOUBLE_INTERVAL_MS -> triggers single
    assert!(g.handle(true, 0).is_empty());
    assert!(g.handle(false, 90).is_empty());
    assert_eq!(
        g.tick(90 + DOUBLE_INTERVAL_MS),
        vec![GestureEvent::Triggered(single.clone())]
    );

    // Quick double tap -> triggers double immediately on 2nd down
    assert!(g.handle(true, 1000).is_empty());
    assert!(g.handle(false, 1080).is_empty());
    assert_eq!(g.handle(true, 1200), vec![GestureEvent::Triggered(double)]);
    assert!(g.handle(false, 1260).is_empty());

    // Hold >= 360ms -> RepeatStart(single), release -> RepeatStop (NO extra single tap!)
    assert!(g.handle(true, 2000).is_empty());
    assert_eq!(
        g.tick(2000 + REPEAT_INITIAL_DELAY_MS),
        vec![GestureEvent::RepeatStart(single)]
    );
    assert_eq!(
        g.handle(false, 2000 + REPEAT_INITIAL_DELAY_MS + 250),
        vec![GestureEvent::RepeatStop]
    );
    assert!(g.tick(3500).is_empty());

    // 4. RepeatSingle is rejected on single or double gesture slots in Profile::validate
    let mut prof = Profile {
        id: "p-rep".into(),
        name: "测试".into(),
        vendor: 0x0416,
        product: 0x0602,
        image: String::new(),
        version: 1,
        buttons: vec![Button {
            id: "b1".into(),
            name: "删除".into(),
            trigger: "hid:7:42".into(),
            extra_triggers: vec![],
            action: Action::Shortcut {
                keys: vec!["backspace".into()],
            },
            double_action: Action::Common {
                target: "select_all".into(),
            },
            long_action: Action::RepeatSingle,
            rect: [0.2, 0.2, 0.1, 0.1],
            role: String::new(),
            raw_packet: None,
        }],
        app_layers: vec![],
    };
    assert!(prof.validate(Some("darwin")).is_ok());
    prof.buttons[0].double_action = Action::RepeatSingle;
    assert!(prof.validate(Some("darwin")).is_err());
}

#[test]
fn hold_single_round_trips_and_is_long_press_only() {
    use remotehub_core::model::{Button, Profile};

    let raw = r#"{"kind":"hold_single"}"#;
    let parsed: Action = serde_json::from_str(raw).unwrap();
    assert_eq!(parsed, Action::HoldSingle);
    assert_eq!(serde_json::to_string(&parsed).unwrap(), raw);
    assert!(serde_json::from_str::<Action>(r#"{"kind":"hold_single","keys":["a"]}"#).is_err());

    // Without double-click the engine presses on down itself; no gesture timer in between.
    assert!(!KeyGesture::needed(&Action::None, &Action::HoldSingle));

    let mut prof = Profile {
        id: "p-hold".into(),
        name: "测试".into(),
        vendor: 0x0416,
        product: 0x0602,
        image: String::new(),
        version: 1,
        buttons: vec![Button {
            id: "b1".into(),
            name: "右".into(),
            trigger: "hid:7:79".into(),
            extra_triggers: vec![],
            action: Action::Shortcut {
                keys: vec!["right".into()],
            },
            double_action: Action::None,
            long_action: Action::HoldSingle,
            rect: [0.2, 0.2, 0.1, 0.1],
            role: String::new(),
            raw_packet: None,
        }],
        app_layers: vec![],
    };
    assert!(prof.validate(Some("darwin")).is_ok());
    prof.buttons[0].double_action = Action::HoldSingle;
    assert!(prof.validate(Some("darwin")).is_err());
}

#[test]
fn updater_enforces_exact_architecture_and_0416_voice_key_auto_binds() {
    use remotehub_core::model::RECEIVER_0416_VOICE_TRIGGER;
    use remotehub_core::updater::{UpdateError, parse_release_manifest};

    // 1. Intel-only GitHub release MUST NOT match macos-arm64 (and arm64-only MUST NOT match macos-x64)
    let intel_only_gh = r#"{
        "tag_name": "v1.0.1",
        "published_at": "2026-11-26T00:00:00Z",
        "html_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/tag/v1.0.1",
        "body": "Intel only",
        "assets": [
            {
                "name": "10RemoteHub-1.0.1-macos-x64-Setup.pkg",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-macos-x64-Setup.pkg",
                "size": 3400000
            }
        ]
    }"#;
    assert_eq!(
        parse_release_manifest(intel_only_gh, "macos-arm64", false),
        Err(UpdateError::AssetNotFound("macos-arm64".to_string()))
    );
    assert_eq!(
        parse_release_manifest(intel_only_gh, "macos-x64", false)
            .unwrap()
            .asset_name,
        "10RemoteHub-1.0.1-macos-x64-Setup.pkg"
    );

    let arm_only_gh = r#"{
        "tag_name": "v1.0.1",
        "published_at": "2026-11-26T00:00:00Z",
        "html_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/tag/v1.0.1",
        "body": "ARM only",
        "assets": [
            {
                "name": "10RemoteHub-1.0.1-macos-arm64-Setup.pkg",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-macos-arm64-Setup.pkg",
                "size": 3400000
            }
        ]
    }"#;
    assert_eq!(
        parse_release_manifest(arm_only_gh, "macos-x64", false),
        Err(UpdateError::AssetNotFound("macos-x64".to_string()))
    );

    let universal_gh = r#"{
        "tag_name": "v1.0.1",
        "published_at": "2026-11-26T00:00:00Z",
        "html_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/tag/v1.0.1",
        "body": "Universal",
        "assets": [
            {
                "name": "10RemoteHub-1.0.1-macos-universal-Setup.pkg",
                "browser_download_url": "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-macos-universal-Setup.pkg",
                "size": 6800000
            }
        ]
    }"#;
    assert_eq!(
        parse_release_manifest(universal_gh, "macos-arm64", false)
            .unwrap()
            .asset_name,
        "10RemoteHub-1.0.1-macos-universal-Setup.pkg"
    );
    assert_eq!(
        parse_release_manifest(universal_gh, "macos-x64", false)
            .unwrap()
            .asset_name,
        "10RemoteHub-1.0.1-macos-universal-Setup.pkg"
    );

    // 2. Loading a 0416:0602 remote whose photo-marked voice key has empty trigger auto-binds `hid:7:62`
    let raw_lib = r#"{
        "version": 2,
        "active": "r-new",
        "remotes": [{
            "id": "r-new",
            "name": "新建 0416",
            "connections": [{"transport": "USB", "vendor": 1046, "product": 1538}],
            "voice_protocol": "usb-0416-0602",
            "active_profile_id": "p-new",
            "profiles": [{
                "id": "p-new",
                "name": "默认方案",
                "vendor": 1046,
                "product": 1538,
                "version": 1,
                "buttons": [{
                    "id": "btn-voice-1",
                    "name": "语音",
                    "trigger": "",
                    "role": "voice",
                    "rect": [0.4, 0.4, 0.14, 0.07],
                    "action": {"kind": "voice"},
                    "double_action": {"kind": "none"},
                    "long_action": {"kind": "none"}
                }],
                "app_layers": []
            }]
        }],
        "settings": {}
    }"#;
    let lib = RemoteLibrary::from_json_str(raw_lib).unwrap();
    assert_eq!(
        lib.remotes[0].profiles[0].buttons[0].trigger,
        RECEIVER_0416_VOICE_TRIGGER
    );
}

#[test]
fn legacy_v03_base64_output_device_decodes_cleanly() {
    use remotehub_core::model::decode_legacy_v03_output_device;
    // base64("{0.0.0.00000000}.{11111111-2222-3333-4444-555555555555}")
    let win_b64 = "ezAuMC4wLjAwMDAwMDAwfS57MTExMTExMTEtMjIyMi0zMzMzLTQ0NDQtNTU1NTU1NTU1NTU1fQ==";
    assert_eq!(
        decode_legacy_v03_output_device(win_b64),
        "{0.0.0.00000000}.{11111111-2222-3333-4444-555555555555}"
    );
    // base64("RemoteHubAudio_UID")
    let mac_b64 = "UmVtb3RlSHViQXVkaW9fVUlE";
    assert_eq!(decode_legacy_v03_output_device(mac_b64), "RemoteHubAudio_UID");
    // Plain device names remain untouched
    assert_eq!(
        decode_legacy_v03_output_device("CABLE Input (VB-Audio Virtual Cable)"),
        "CABLE Input (VB-Audio Virtual Cable)"
    );
}

#[test]
fn round3_backup_scope_strict_validation_empty_keymap_and_fiber_mic_switch() {
    use remotehub_core::model::{
        Connection, ConnectionTransport, Profile, Remote, RemoteBackupBundle, VoiceConfig,
        commit_library_and_chat_focus, parse_import_json,
    };
    use remotehub_core::protocols::{GenericBleSession, ProtocolError};

    let make_rem = |id: &str, name: &str| Remote {
        id: id.into(),
        name: name.into(),
        connections: vec![Connection {
            transport: ConnectionTransport::Usb,
            vendor: 0x0416,
            product: 0x0602,
            units: Vec::new(),
            vendor_id_source: None,
        }],
        voice_protocol: Some(VoiceProtocolId::Usb04160602),
        active_profile_id: format!("p-{id}"),
        profiles: vec![Profile {
            version: 1,
            id: format!("p-{id}"),
            name: "默认".into(),
            vendor: 0x0416,
            product: 0x0602,
            image: String::new(),
            buttons: Vec::new(),
            app_layers: Vec::new(),
        }],
        voice: VoiceConfig::default(),
    };

    // R3-03: 1-remote `scope="library"` backup replaces a 2-remote library completely and keeps its original ID!
    let mut single_lib = RemoteLibrary::default();
    single_lib.remotes.push(make_rem("rem-only-backup", "BackupOnly"));
    single_lib.active = "rem-only-backup".into();
    let bundle_json = RemoteBackupBundle::from_library(&single_lib, "1.0.0", 12345)
        .to_json_pretty(Some("darwin"))
        .unwrap();

    let mut two_lib = RemoteLibrary {
        remotes: vec![make_rem("rem-old-1", "Old1"), make_rem("rem-old-2", "Old2")],
        active: "rem-old-1".into(),
        ..Default::default()
    };

    let parsed = parse_import_json(&bundle_json, Some("darwin")).unwrap();
    two_lib.apply_imported_payload(parsed, true).unwrap();
    assert_eq!(two_lib.remotes.len(), 1);
    assert_eq!(two_lib.remotes[0].id, "rem-only-backup");
    assert_eq!(two_lib.active, "rem-only-backup");

    // R3-03: Non-object `chat_focus` in backup MUST be rejected instead of silently ignored!
    let bad_cf_json = bundle_json.replace(
        "\"scope\": \"library\",",
        "\"scope\": \"library\",\n  \"chat_focus\": \"not-an-object\",",
    );
    assert!(parse_import_json(&bad_cf_json, Some("darwin")).is_err());

    // R3-02: Transactional dual-file commit writes both remotes.json and chat-focus.json cleanly.
    let dir = std::env::temp_dir().join(format!("core-r3-commit-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    commit_library_and_chat_focus(
        &dir,
        &two_lib,
        Some("darwin"),
        Some(r#"{"enabled":true,"voice_auto_focus":true,"apps":{}}"#),
    )
    .unwrap();
    assert!(dir.join("remotes.json").is_file());
    assert!(dir.join("chat-focus.json").is_file());
    let _ = std::fs::remove_dir_all(&dir);

    // R3-09: GenericBleSession MUST reject empty report_map (never report Ready with 0 decodable keys)!
    assert!(matches!(GenericBleSession::new(&[]), Err(ProtocolError::EmptyKeyMap)));
}

#[test]
fn round4_audit_regressions_core() {
    use remotehub_core::hid_reports::HidReports;
    use remotehub_core::model::{
        commit_library_and_chat_focus, parse_import_json, Connection, ConnectionTransport, Profile,
        Remote, RemoteBackupBundle, RemoteLibrary, VoiceConfig,
    };
    use remotehub_core::protocols::VoiceProtocolId;

    let make_rem = |id: &str, name: &str| Remote {
        id: id.into(),
        name: name.into(),
        connections: vec![Connection {
            transport: ConnectionTransport::Usb,
            vendor: 0x0416,
            product: 0x0602,
            units: Vec::new(),
            vendor_id_source: None,
        }],
        voice_protocol: Some(VoiceProtocolId::Usb04160602),
        active_profile_id: format!("p-{id}"),
        profiles: vec![Profile {
            version: 1,
            id: format!("p-{id}"),
            name: "默认".into(),
            vendor: 0x0416,
            product: 0x0602,
            image: String::new(),
            buttons: Vec::new(),
            app_layers: Vec::new(),
        }],
        voice: VoiceConfig::default(),
    };

    // R4-03a: `scope="remote"` with 2 remotes MUST be rejected!
    let mut two_lib = RemoteLibrary {
        remotes: vec![make_rem("r1", "R1"), make_rem("r2", "R2")],
        active: "r1".into(),
        ..Default::default()
    };
    let lib_json = RemoteBackupBundle::from_library(&two_lib, "1.0.0", 1)
        .to_json_pretty(Some("darwin"))
        .unwrap();
    let fake_single = lib_json.replace("\"scope\": \"library\"", "\"scope\": \"remote\"");
    assert!(
        parse_import_json(&fake_single, Some("darwin")).is_err(),
        "scope=remote with 2 remotes must be rejected"
    );

    // R4-03b: Explicit null for `scope`, `settings`, or `chat_focus` MUST be rejected!
    assert!(parse_import_json(
        &lib_json.replace("\"scope\": \"library\"", "\"scope\": null"),
        Some("darwin")
    )
    .is_err());
    assert!(parse_import_json(
        &lib_json.replace(
            "\"scope\": \"library\",",
            "\"scope\": \"library\",\n  \"settings\": null,"
        ),
        Some("darwin")
    )
    .is_err());
    assert!(parse_import_json(
        &lib_json.replace(
            "\"scope\": \"library\",",
            "\"scope\": \"library\",\n  \"chat_focus\": null,"
        ),
        Some("darwin")
    )
    .is_err());

    // R4-03c: Full-library restore with empty/absent settings MUST clear stale onboarding_completed!
    two_lib
        .settings
        .insert("onboarding_completed".into(), serde_json::json!(true));
    let empty_settings_lib = RemoteLibrary {
        remotes: vec![make_rem("r-fresh", "Fresh")],
        active: "r-fresh".into(),
        ..Default::default()
    };
    let fresh_json = RemoteBackupBundle::from_library(&empty_settings_lib, "1.0.0", 2)
        .to_json_pretty(Some("darwin"))
        .unwrap();
    let parsed_fresh = parse_import_json(&fresh_json, Some("darwin")).unwrap();
    two_lib.apply_imported_payload(parsed_fresh, true).unwrap();
    assert!(
        two_lib.settings.is_empty(),
        "full library replace with no settings must clear old settings, got {:?}",
        two_lib.settings
    );

    // R4-02: Concurrent dual-file commits serialize cleanly via cross-process lock file!
    let dir = std::env::temp_dir().join(format!("core-r4-lock-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut handles = Vec::new();
    for i in 0..4 {
        let d = dir.clone();
        let mut l = RemoteLibrary {
            remotes: vec![make_rem(&format!("r-{i}"), &format!("R{i}"))],
            active: format!("r-{i}"),
            ..Default::default()
        };
        l.remotes[0].voice.auto_focus = i % 2 == 0;
        let cf = format!(
            r#"{{"enabled":true,"voice_auto_focus":{},"apps":{{}}}}"#,
            i % 2 == 0
        );
        handles.push(std::thread::spawn(move || {
            commit_library_and_chat_focus(&d, &l, Some("darwin"), Some(&cf)).unwrap();
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let (final_lib, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
    let final_cf: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(dir.join("chat-focus.json")).unwrap())
            .unwrap();
    assert_eq!(
        final_lib.remotes[0].voice.auto_focus,
        final_cf["voice_auto_focus"].as_bool().unwrap(),
        "concurrent commits must keep remotes.json and chat-focus.json in lockstep"
    );
    assert!(
        !dir.join(".remotehub-commit.journal").exists(),
        "commit journal must be cleaned up after dual-file commit"
    );
    assert!(
        remotehub_core::model::ConfigStoreLock::lock_exclusive(&dir).is_ok(),
        "OS-backed commit lock must be cleanly released on drop"
    );
    let _ = std::fs::remove_dir_all(&dir);

    // R4-09: HidReports::key_report_ids() lists parsed key report IDs accurately.
    let kb_desc: &[u8] = &[
        0x05, 0x01, 0x09, 0x06, 0xA1, 0x01, 0x85, 0x01, 0x05, 0x07, 0x19, 0x00, 0x29, 0x65, 0x15,
        0x00, 0x25, 0x65, 0x75, 0x08, 0x95, 0x06, 0x81, 0x00, 0xC0,
    ];
    let parsed = HidReports::parse(kb_desc).unwrap();
    assert!(parsed.has_ids);
    assert!(parsed.key_report_ids().contains(&1));
    assert!(!parsed.key_report_ids().contains(&0x0B));
}

#[test]
fn round5_audit_regressions_core() {
    use remotehub_core::hid_reports::HidReports;
    use remotehub_core::model::{
        Connection, ConnectionTransport, Profile, Remote, RemoteBackupBundle, RemoteLibrary,
        VoiceConfig, parse_import_json,
    };

    // R5-01: Legacy migration merges profiles.json + learned-remotes.json and preserves shared settings!
    {
        let dir = std::env::temp_dir().join(format!("core-r5-mig-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let learned_json = serde_json::json!({
            "version": 1,
            "active": "p-learn",
            "remotes": [{
                "transport": "蓝牙",
                "unit_key": "",
                "voice_keys": ["alt"],
                "settings": {"voice_source": "remote"},
                "profile": {
                    "version": 1,
                    "id": "p-learn",
                    "name": "客厅蓝牙遥控",
                    "vendor": 0x1915,
                    "product": 0x0001,
                    "image": "",
                    "buttons": [],
                    "app_layers": []
                }
            }]
        });
        std::fs::write(
            dir.join("learned-remotes.json"),
            serde_json::to_string_pretty(&learned_json).unwrap(),
        )
        .unwrap();
        let (lib_only_learned, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        assert_eq!(lib_only_learned.remotes.len(), 1);
        assert_eq!(lib_only_learned.remotes[0].name, "客厅蓝牙遥控");

        let legacy_profiles = serde_json::json!({
            "version": 1,
            "settings": {"onboarded": "1", "active_profile_id": "p-0416"},
            "profiles": [{
                "version": 1,
                "id": "p-0416",
                "name": "默认",
                "vendor": 0x0416,
                "product": 0x0602,
                "image": "",
                "buttons": [],
                "app_layers": []
            }]
        });
        std::fs::write(
            dir.join("profiles.json"),
            serde_json::to_string_pretty(&legacy_profiles).unwrap(),
        )
        .unwrap();
        let (lib_both, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        assert_eq!(lib_both.remotes.len(), 2, "must merge both profiles.json and learned-remotes.json");
        assert_eq!(
            lib_both.settings.get("onboarded"),
            Some(&serde_json::json!("1")),
            "must preserve shared settings during v0.2 migration"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    // R5-05: Importing first single remote into empty library with local prefs preserves local prefs!
    {
        let mut empty = RemoteLibrary::default();
        empty
            .settings
            .insert("update_auto_check".into(), serde_json::json!(false));
        empty
            .settings
            .insert("show_voice_hud".into(), serde_json::json!(false));
        let rem = Remote {
            id: "r-one".into(),
            name: "One".into(),
            connections: vec![Connection {
                transport: ConnectionTransport::Usb,
                vendor: 0x1234,
                product: 0x5678,
                units: Vec::new(),
                vendor_id_source: None,
            }],
            voice_protocol: None,
            active_profile_id: "p1".into(),
            profiles: vec![Profile {
                version: 1,
                id: "p1".into(),
                name: "默认".into(),
                vendor: 0x1234,
                product: 0x5678,
                image: String::new(),
                buttons: Vec::new(),
                app_layers: Vec::new(),
            }],
            voice: VoiceConfig::default(),
        };
        let raw = RemoteBackupBundle::from_remote(&rem, "1.0.0", 1)
            .to_json_pretty(Some("darwin"))
            .unwrap();
        let payload = parse_import_json(&raw, Some("darwin")).unwrap();
        empty.apply_imported_payload(payload, false).unwrap();
        assert_eq!(empty.remotes.len(), 1);
        assert_eq!(
            empty.settings.get("update_auto_check"),
            Some(&serde_json::json!(false))
        );
        assert_eq!(
            empty.settings.get("show_voice_hud"),
            Some(&serde_json::json!(false))
        );
    }

    // R5-13: Consumer Control array with UsageMaximum 0x0FFF decodes hid:12:233 without expansion drop!
    {
        let cc_desc: &[u8] = &[
            0x05, 0x0C, // Usage Page (Consumer)
            0x09, 0x01, // Usage (Consumer Control)
            0xA1, 0x01, // Collection (Application)
            0x85, 0x02, // Report ID (2)
            0x19, 0x00, // Usage Minimum (0)
            0x2A, 0xFF, 0x0F, // Usage Maximum (0x0FFF)
            0x15, 0x00, // Logical Minimum (0)
            0x26, 0xFF, 0x0F, // Logical Maximum (0x0FFF)
            0x75, 0x10, // Report Size (16)
            0x95, 0x01, // Report Count (1)
            0x81, 0x00, // Input (Data, Array)
            0xC0,
        ];
        let mut r = HidReports::parse(cc_desc).unwrap();
        assert!(r.key_report_ids().contains(&2));
        let evs = r.decode(&[0x02, 233, 0x00]).unwrap();
        assert_eq!(evs, vec![("hid:12:233".to_string(), true)]);
    }

    // R5-17: Connection::accepts_hid_device enforces transport, unit_key, and vendor_id_source!
    {
        let uk = Connection::sha256_unit_key("UNIT-A");
        let conn = Connection {
            transport: ConnectionTransport::Bluetooth,
            vendor: 0x1915,
            product: 0x0001,
            units: vec![uk.clone()],
            vendor_id_source: Some(1),
        };
        assert!(conn.accepts_hid_device(ConnectionTransport::Bluetooth, 0x1915, 0x0001, Some(&uk), Some(1)));
        assert!(!conn.accepts_hid_device(ConnectionTransport::Bluetooth, 0x1915, 0x0001, None, Some(1)));
        assert!(!conn.accepts_hid_device(ConnectionTransport::Bluetooth, 0x1915, 0x0001, Some(&uk), Some(2)));
        assert!(!conn.accepts_hid_device(ConnectionTransport::Usb, 0x1915, 0x0001, Some(&uk), Some(1)));
    }
}

#[test]
fn round6_audit_regressions_core() {
    use remotehub_core::hid_reports::HidReports;
    use remotehub_core::model::RemoteLibrary;

    // R6-05: Non-object `settings` MUST be rejected rather than silently coerced to `{}`!
    {
        let raw = r#"{"version":2,"remotes":[],"active":"","settings":["preserve-me"]}"#;
        assert!(
            RemoteLibrary::from_json_str(raw).is_err(),
            "non-object settings must be rejected"
        );
    }

    // R6-04: V0.3.2 migration merges fixed-model 0416 learned profiles into the receiver remote (2/1)
    // AND produces identical deterministic IDs across repeated loads!
    {
        let dir = std::env::temp_dir().join(format!("rh-r6-mig-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let profiles_json = serde_json::json!({
            "version": 1,
            "settings": {"active_profile_id": "p-main", "update_auto_check": false},
            "profiles": [{
                "version": 1,
                "id": "p-main",
                "name": "主方案",
                "vendor": 0x0416,
                "product": 0x0602,
                "image": "",
                "buttons": [{
                    "id": "tv-ok",
                    "name": "确定",
                    "trigger": "hid:12:65",
                    "action": {"kind": "common", "target": "play_pause"},
                    "double_action": {"kind": "none"},
                    "long_action": {"kind": "none"},
                    "rect": [0.4, 0.4, 0.1, 0.1]
                }],
                "app_layers": []
            }]
        });
        let learned_json = serde_json::json!({
            "version": 1,
            "active": "p-bt",
            "remotes": [
                {
                    "transport": "USB",
                    "profile": {
                        "version": 1,
                        "id": "p-fixed-2",
                        "name": "客厅方案二",
                        "vendor": 0x0416,
                        "product": 0x0602,
                        "image": "",
                        "buttons": [{
                            "id": "tv-up",
                            "name": "上",
                            "trigger": "hid:7:82",
                            "action": {"kind": "common", "target": "scroll_up"},
                            "double_action": {"kind": "none"},
                            "long_action": {"kind": "none"},
                            "rect": [0.4, 0.2, 0.1, 0.1]
                        }],
                        "app_layers": []
                    }
                },
                {
                    "transport": "蓝牙",
                    "profile": {
                        "version": 1,
                        "id": "p-bt",
                        "name": "蓝牙遥控器",
                        "vendor": 0x1915,
                        "product": 0x0001,
                        "image": "",
                        "buttons": [],
                        "app_layers": []
                    }
                }
            ]
        });
        std::fs::write(
            dir.join("profiles.json"),
            serde_json::to_string_pretty(&profiles_json).unwrap(),
        )
        .unwrap();
        std::fs::write(
            dir.join("learned-remotes.json"),
            serde_json::to_string_pretty(&learned_json).unwrap(),
        )
        .unwrap();
        let (lib1, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        let (lib2, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        assert_eq!(lib1.remotes.len(), 2, "fixed-model learned profile must merge into receiver remote");
        assert_eq!(lib1.remotes[0].profiles.len(), 2);
        assert_eq!(lib1.remotes[1].profiles.len(), 1);
        assert_eq!(lib1.remotes[0].id, lib2.remotes[0].id, "migrated IDs must be deterministic");
        assert_eq!(lib1.remotes[1].id, lib2.remotes[1].id, "migrated IDs must be deterministic");
        let _ = std::fs::remove_dir_all(&dir);
    }

    // R6-12: Keyboard array mapping logical 1..=3 -> usages 4..=6 MUST NOT trigger rollover!
    {
        let kbd_array_desc: &[u8] = &[
            0x05, 0x07, // Usage Page (Keyboard/Keypad)
            0x09, 0x06, // Usage (Keyboard)
            0xA1, 0x01, // Collection (Application)
            0x85, 0x02, // Report ID (2)
            0x19, 0x04, // Usage Minimum (4 = 'a')
            0x29, 0x06, // Usage Maximum (6 = 'c')
            0x15, 0x01, // Logical Minimum (1)
            0x25, 0x03, // Logical Maximum (3)
            0x75, 0x08, // Report Size (8)
            0x95, 0x01, // Report Count (1)
            0x81, 0x00, // Input (Data, Array)
            0xC0,
        ];
        let mut r = HidReports::parse(kbd_array_desc).unwrap();
        assert!(r.key_report_ids().contains(&2));
        assert_eq!(r.decode(&[0x02, 1]).unwrap(), vec![("hid:7:4".to_string(), true)]);
        assert_eq!(
            r.decode(&[0x02, 2]).unwrap(),
            vec![("hid:7:4".to_string(), false), ("hid:7:5".to_string(), true)]
        );
        assert_eq!(
            r.decode(&[0x02, 3]).unwrap(),
            vec![("hid:7:5".to_string(), false), ("hid:7:6".to_string(), true)]
        );
        assert_eq!(r.decode(&[0x02, 0]).unwrap(), vec![("hid:7:6".to_string(), false)]);
    }

    // R6-23: Read-only config directory MUST succeed for read-only load!
    #[cfg(unix)]
    {
        use remotehub_core::model::load_library_and_chat_focus_raw;
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("rh-r6-ro-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let lib = RemoteLibrary::default();
        lib.save_to_dir(&dir, Some("darwin")).unwrap();
        let _ = std::fs::remove_file(dir.join(".remotehub-commit.lock"));
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let res = RemoteLibrary::load_from_dir(&dir);
        let (res2, cf_res2) = load_library_and_chat_focus_raw(&dir);
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert!(res.is_ok(), "read-only dir load must succeed: {res:?}");
        assert!(res2.is_ok(), "read-only dual load must succeed: {res2:?}");
        assert!(cf_res2.is_ok());
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn round7_core_regression_suite() {
    use remotehub_core::model::{RemoteBackupBundle, parse_import_json};

    // R7-03: Read-only directory with writable lock file and pending cleanup journal MUST return an
    // actionable error promptly instead of spinning infinitely!
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("rh-r7-ro-journal-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let lib = RemoteLibrary::default();
        lib.save_to_dir(&dir, Some("darwin")).unwrap();
        std::fs::write(dir.join(".remotehub-commit.journal"), r#"{"has_chat_focus":false}"#)
            .unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let res = RemoteLibrary::load_from_dir(&dir);
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert!(
            res.is_err(),
            "read-only dir with pending journal must return error promptly instead of hanging"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    // R7-04: Custom `tv-custom` button on a 0416:0602 learned profile MUST stay a separate remote
    // (NOT merged into the fixed-model receiver remote), matching V0.3.2!
    {
        let dir = std::env::temp_dir().join(format!("rh-r7-fixed-model-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let profiles_json = serde_json::json!({
            "version": 1,
            "active": "p1",
            "profiles": [{
                "id": "p1",
                "name": "默认方案",
                "vendor": 0x0416,
                "product": 0x0602,
                "buttons": [{"id": "tv-ok", "name": "确定", "trigger": "hid:12:65"}]
            }]
        });
        let learned_json = serde_json::json!({
            "version": 1,
            "remotes": [{
                "transport": "USB",
                "profile": {
                    "version": 1,
                    "name": "自定义 0416 遥控器",
                    "vendor": 0x0416,
                    "product": 0x0602,
                    "image": "",
                    "buttons": [{
                        "id": "tv-custom",
                        "name": "自定义键",
                        "trigger": "hid:7:30",
                        "action": {"kind": "none"},
                        "double_action": {"kind": "none"},
                        "long_action": {"kind": "none"},
                        "rect": [0.2, 0.2, 0.1, 0.1]
                    }],
                    "app_layers": []
                }
            }]
        });
        std::fs::write(
            dir.join("profiles.json"),
            serde_json::to_string_pretty(&profiles_json).unwrap(),
        )
        .unwrap();
        std::fs::write(
            dir.join("learned-remotes.json"),
            serde_json::to_string_pretty(&learned_json).unwrap(),
        )
        .unwrap();
        let (lib1, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        let (lib2, _) = RemoteLibrary::load_from_dir(&dir).unwrap();
        assert_eq!(
            lib1.remotes.len(),
            2,
            "learned profile with custom tv-custom button must NOT merge into fixed-model receiver"
        );
        // R7-05: Missing legacy profile ID MUST still yield identical deterministic remote & profile IDs!
        assert_eq!(lib1.remotes[0].id, lib2.remotes[0].id);
        assert_eq!(lib1.remotes[1].id, lib2.remotes[1].id);
        assert_eq!(lib1.remotes[1].profiles[0].id, lib2.remotes[1].profiles[0].id);
        let _ = std::fs::remove_dir_all(&dir);
    }

    // R7-06: Backup with non-string `active` (e.g., 42) or unknown active ID MUST be rejected!
    {
        let sample_remote = serde_json::json!({
            "id": "rem-r7-1",
            "name": "测试遥控器",
            "connections": [{"transport": "USB", "vendor": 0x0416, "product": 0x0602}],
            "active_profile_id": "p1",
            "profiles": [{
                "id": "p1",
                "name": "默认",
                "vendor": 0x0416,
                "product": 0x0602,
                "version": 1,
                "buttons": [{"id": "b1", "name": "确定", "trigger": "hid:12:65"}]
            }]
        });
        let bad_active = serde_json::json!({
            "format": "10remotehub.backup.v1",
            "schema_version": 2,
            "app_version": "1.0.0-alpha.8",
            "exported_at": 1,
            "scope": "library",
            "active": 42,
            "remotes": [sample_remote]
        });
        assert!(parse_import_json(&bad_active.to_string(), Some("darwin")).is_err());

        let unknown_active = serde_json::json!({
            "format": "10remotehub.backup.v1",
            "schema_version": 2,
            "app_version": "1.0.0-alpha.8",
            "exported_at": 1,
            "scope": "library",
            "active": "does-not-exist",
            "remotes": [sample_remote]
        });
        assert!(parse_import_json(&unknown_active.to_string(), Some("darwin")).is_err());

        // R7-07: Single-remote backup containing global `chat_focus` or `settings` MUST be rejected!
        let bad_scope = serde_json::json!({
            "format": "10remotehub.backup.v1",
            "schema_version": 2,
            "app_version": "1.0.0-alpha.8",
            "exported_at": 1,
            "scope": "remote",
            "active": "rem-r7-1",
            "remotes": [sample_remote],
            "chat_focus": {"enabled": false, "apps": {}}
        });
        assert!(parse_import_json(&bad_scope.to_string(), Some("darwin")).is_err());
    }

    // R7-08: Library-scoped backup with 0 remotes + saved settings MUST export & restore cleanly!
    {
        let mut empty_lib = RemoteLibrary {
            version: 2,
            active: String::new(),
            remotes: Vec::new(),
            settings: Default::default(),
        };
        empty_lib
            .settings
            .insert("onboarding_completed".into(), serde_json::json!(true));
        let bundle = RemoteBackupBundle::from_library_full(
            &empty_lib,
            Some(serde_json::json!({"enabled": true, "voice_auto_focus": true, "apps": {}})),
            "1.0.0-alpha.8",
            1,
        );
        let raw = bundle.to_json_pretty(Some("darwin")).unwrap();
        let parsed = parse_import_json(&raw, Some("darwin")).unwrap();
        let mut restored = RemoteLibrary::default();
        restored.apply_imported_payload(parsed, true).unwrap();
        assert!(restored.remotes.is_empty());
        assert_eq!(
            restored.settings.get("onboarding_completed"),
            Some(&serde_json::json!(true))
        );
        // R8-05: Merge-importing a 0-remote library backup into a fresh empty library also succeeds!
        let parsed_merge = parse_import_json(&raw, Some("darwin")).unwrap();
        let mut empty_fresh = RemoteLibrary::default();
        empty_fresh.apply_imported_payload(parsed_merge, false).unwrap();
        assert_eq!(
            empty_fresh.settings.get("onboarding_completed"),
            Some(&serde_json::json!(true))
        );
    }

    // R7-13: Signed 8-bit array selector (logical_min = -1..=1 -> usages 4..=6) MUST sign-extend 0xff to -1 -> hid:7:4!
    {
        let signed_array_desc: &[u8] = &[
            0x05, 0x07, // Usage Page (Keyboard)
            0x09, 0x06, // Usage (Keyboard)
            0xA1, 0x01, // Collection (Application)
            0x85, 0x03, // Report ID (3)
            0x19, 0x04, // Usage Minimum (4)
            0x29, 0x06, // Usage Maximum (6)
            0x15, 0xFF, // Logical Minimum (-1)
            0x25, 0x01, // Logical Maximum (+1)
            0x75, 0x08, // Report Size (8)
            0x95, 0x01, // Report Count (1)
            0x81, 0x00, // Input (Data, Array)
            0xC0,
        ];
        let mut r = HidReports::parse(signed_array_desc).unwrap();
        assert_eq!(
            r.decode(&[0x03, 0xFF]).unwrap(),
            vec![("hid:7:4".to_string(), true)]
        );
        assert_eq!(
            r.decode(&[0x03, 0x00]).unwrap(),
            vec![("hid:7:4".to_string(), false), ("hid:7:5".to_string(), true)]
        );
        assert_eq!(
            r.decode(&[0x03, 0x01]).unwrap(),
            vec![("hid:7:5".to_string(), false), ("hid:7:6".to_string(), true)]
        );
    }

    // R7-23: `atomic_write_with_mode(..., Some(0o600))` creates file with exact 0600 permissions on Unix!
    #[cfg(unix)]
    {
        use remotehub_core::model::atomic_write_with_mode;
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("rh-r7-mode600-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("secret-ipc.json");
        atomic_write_with_mode(&path, b"{\"token\":\"secret\"}", Some(0o600)).unwrap();
        let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// --- BLE mSBC over HID (`2717:32B8`) and protocol recognition -------------------------------

const MSBC_REMOTE_REPORT_MAP_HEX: &str = "05010906a1018501050719e029e71500250175019508810295017508810195057501050819012905910295017503910195067508152825fe0507192829fe8100050c0901a10185f1150025017501951809b509b609b709cd09e209e509e709e909ea0a52010a53010a54010a55010a83010a8a010a92010a94010a21020a23020a24020a25020a26020a27020a2a028102c0c0";

fn msbc_remote_report_map() -> Vec<u8> {
    (0..MSBC_REMOTE_REPORT_MAP_HEX.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&MSBC_REMOTE_REPORT_MAP_HEX[i..i + 2], 16).unwrap())
        .collect()
}

/// Wrap raw 57-byte mSBC frames like the remote: H2 header, pad to 60, 3 x 20-byte notifications,
/// frames rotating over reports 6/7/8.
fn msbc_remote_notifications(frames: &[u8]) -> Vec<(u8, Vec<u8>)> {
    const SEQ: [u8; 4] = [0x08, 0x38, 0xC8, 0xF8];
    let mut out = Vec::new();
    for (i, f) in frames.chunks_exact(57).enumerate() {
        let mut wire = vec![0x01, SEQ[i % 4]];
        wire.extend_from_slice(f);
        wire.push(0x00);
        let report = 6 + (i % 3) as u8;
        for chunk in wire.chunks(20) {
            out.push((report, chunk.to_vec()));
        }
    }
    out
}

#[test]
fn fiber0d_needs_the_software_revision_string_and_report_map() {
    use remotehub_core::protocols::{BleVoiceFingerprint, VoiceProtocolId, select_ble_voice_protocol};
    // Report map read from the `0416:0300` unit (2026-11-28, Windows, dongle direct).
    let map = hex_bytes(
        "05010906a1018501050719e029e71500250175019508810295017508810195057501050819012905910295017503910195067508150025ff0507190029ff8100c0050c0901a101850319002aff03150026ff03950175108100c0050c0901a101850495147508150025ff8100c0050c0901a10185fc95147508150026ff008100c0050c0901a10185f895147508150026ff008100c0050c0901a10185f995017508150026ff008100c0",
    );
    let fp = |firmware: &str, report_map: Vec<u8>| BleVoiceFingerprint {
        firmware: firmware.to_string(),
        report_map,
        ..Default::default()
    };
    // Software Revision String (0x2A28) of that unit: recognised.
    assert_eq!(
        select_ble_voice_protocol(&fp("FIBER0D_U_R01_592_34516", map.clone())),
        Some(VoiceProtocolId::Fiber0d)
    );
    // Its Firmware Revision String (0x2A26) is only "BLE5.0": never enough on its own.
    assert_eq!(select_ble_voice_protocol(&fp("BLE5.0", map.clone())), None);
    let mut other = map.clone();
    other[0] ^= 1;
    assert_eq!(select_ble_voice_protocol(&fp("FIBER0D_U_R01_592_34516", other)), None);

    // Issue #18 (`XFRSD806_B304_1301_R01_11477`): Report ID 3 Consumer Control max is 0x029C
    // instead of 0x03FF (4 bytes different), while F8/FC/F9 vendor voice reports are identical.
    let issue18_map = hex_bytes(
        "05010906a1018501050719e029e71500250175019508810295017508810195057501050819012905910295017503910195067508150025ff0507190029ff8100c0050c0901a101850319002a9c021500269c02950175108100c0050c0901a101850495147508150025ff8100c0050c0901a10185fc95147508150026ff008100c0050c0901a10185f895147508150026ff008100c0050c0901a10185f995017508150026ff008100c0",
    );
    assert_eq!(
        remotehub_core::protocols::sha256_hex(&issue18_map),
        "e368292bcebb0f13ee1bbc39087aac3654658e7829390a7fc535d455cdb2acff"
    );
    assert_eq!(
        select_ble_voice_protocol(&fp("XFRSD806_B304_1301_R01_11477", issue18_map.clone())),
        Some(VoiceProtocolId::Fiber0d)
    );
    // Future 0416:0300 firmware with a different Consumer Control range still matches structurally
    // as long as Keyboard/Consumer collections + F8(20B)/FC(20B)/F9(1B) remain intact.
    let future_map = hex_bytes(
        "05010906a1018501050719e029e71500250175019508810295017508810195057501050819012905910295017503910195067508150025ff0507190029ff8100c0050c0901a101850319002a80021500268002950175108100c0050c0901a101850495147508150025ff8100c0050c0901a10185fc95147508150026ff008100c0050c0901a10185f895147508150026ff008100c0050c0901a10185f995017508150026ff008100c0",
    );
    assert_eq!(
        select_ble_voice_protocol(&fp("CMIOT0B_B304_TEST", future_map)),
        Some(VoiceProtocolId::Fiber0d)
    );
    // Dropping the 0xFC audio report breaks structural matching even with a valid firmware string.
    let no_fc_map = hex_bytes(
        "05010906a1018501050719e029e71500250175019508810295017508810195057501050819012905910295017503910195067508150025ff0507190029ff8100c0050c0901a101850319002a9c021500269c02950175108100c0050c0901a10185f895147508150026ff008100c0050c0901a10185f995017508150026ff008100c0",
    );
    assert_eq!(select_ble_voice_protocol(&fp("XFRSD806_B304_1301_R01_11477", no_fc_map)), None);

    // Fiber0dSession initializes cleanly for Issue #18 and handles F8 press/release commands.
    let mut session = remotehub_core::protocols::Fiber0dSession::new(
        "XFRSD806_B304_1301_R01_11477",
        &issue18_map,
        true,
    )
    .expect("Issue #18 firmware must open Fiber0dSession");
    let mut press = [0u8; 20];
    press[0] = 0x82;
    press[1] = 0x03;
    press[2] = 0x01;
    let ev_down = session.feed(0xF8, &press);
    assert_eq!(ev_down.commands, vec![vec![0x01]]);
    let mut release = [0u8; 20];
    release[0] = 0x82;
    release[1] = 0x03;
    let ev_up = session.feed(0xF8, &release);
    assert_eq!(ev_up.commands, vec![vec![0x00]]);
}

fn hex_bytes(hex: &str) -> Vec<u8> {
    (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect()
}

#[test]
fn ble_voice_protocol_selection_is_ordered_and_structural() {
    use remotehub_core::protocols::{BleVoiceFingerprint, VoiceProtocolId, select_ble_voice_protocol};
    let mut fp = BleVoiceFingerprint {
        report_map: msbc_remote_report_map(),
        notifying_non_input_reports: [5u8, 6, 7, 8].into_iter().collect(),
        ..Default::default()
    };
    assert_eq!(select_ble_voice_protocol(&fp), Some(VoiceProtocolId::HidMsbc));
    // A dedicated voice service is more specific than a report layout.
    fp.atv_voice_service = true;
    assert_eq!(select_ble_voice_protocol(&fp), Some(VoiceProtocolId::AtvVoice));
    fp.atv_voice_service = false;
    fp.notifying_non_input_reports = [5u8, 6, 7].into_iter().collect();
    assert_eq!(select_ble_voice_protocol(&fp), None);
    // 3ModeRemote vendor voice service (c1764e61… / …7903 + CCCD) with no HID voice layout.
    fp.three_mode_voice_service = true;
    assert_eq!(select_ble_voice_protocol(&fp), Some(VoiceProtocolId::ThreeModeSbc));
    fp.three_mode_voice_service = false;
    assert_eq!(select_ble_voice_protocol(&fp), None);
    assert_eq!(VoiceProtocolId::parse("hid_msbc"), Some(VoiceProtocolId::HidMsbc));
    assert_eq!(VoiceProtocolId::HidMsbc.as_str(), "hid_msbc");
    assert_eq!(VoiceProtocolId::parse("three_mode_sbc"), Some(VoiceProtocolId::ThreeModeSbc));
    assert_eq!(VoiceProtocolId::ThreeModeSbc.as_str(), "three_mode_sbc");
}

#[test]
fn hid_msbc_session_decodes_voice_bit_exact_and_hides_voice_key() {
    use remotehub_core::protocols::HidMsbcSession;
    let frames = include_bytes!("../../codec-msbc/tests/fixtures/sweep.msbc");
    let reference = include_bytes!("../../codec-msbc/tests/fixtures/sweep.ffmpeg.s16le");
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();

    // Voice key press: keyboard F5 code is hidden, report 5 starts the utterance.
    assert!(s.feed(1, &[0, 0, 0x3e, 0, 0, 0, 0, 0], 0).keys.is_empty());
    let mut start = [0u8; 20];
    start[0] = 1;
    assert_eq!(s.feed(5, &start, 0).voice, Some(true));

    let mut pcm = Vec::new();
    let mut dropped = 0;
    for (report, chunk) in msbc_remote_notifications(frames) {
        let ev = s.feed(report, &chunk, 0);
        pcm.extend_from_slice(&ev.pcm_16k);
        dropped += ev.dropped_frames;
    }
    assert_eq!(dropped, 0);
    assert_eq!(pcm.as_slice(), reference.as_slice());

    // Release starts the tail; the tick ends the take once it elapsed.
    assert_eq!(s.feed(5, &[0u8; 20], 0).voice, None);
    assert_eq!(s.tick(300).voice, Some(false));
    // Ordinary keys still decode.
    let ev = s.feed(1, &[0, 0, 0x52, 0, 0, 0, 0, 0], 0);
    assert_eq!(ev.keys, vec![("hid:7:82".to_string(), true)]);
}

#[test]
fn hid_msbc_session_counts_lost_frames_and_passes_voice_key_in_pc_mic_mode() {
    use remotehub_core::protocols::HidMsbcSession;
    let frames = include_bytes!("../../codec-msbc/tests/fixtures/sweep.msbc");
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    let mut start = [0u8; 20];
    start[0] = 1;
    s.feed(5, &start, 0);
    let notes = msbc_remote_notifications(&frames[..57 * 8]);
    let mut decoded = 0;
    let mut dropped = 0;
    // Lose the middle notification of frame 2 and all of frame 4.
    for (i, (report, chunk)) in notes.iter().enumerate() {
        if i == 7 || (12..15).contains(&i) {
            continue;
        }
        let ev = s.feed(*report, chunk, 0);
        decoded += ev.pcm_16k.len() / 240;
        dropped += ev.dropped_frames;
    }
    assert_eq!(decoded, 6);
    assert_eq!(dropped, 2);

    // Computer-mic mode: no utterance from report 5, voice key passes through as a normal key.
    let mut pc = HidMsbcSession::new(&msbc_remote_report_map(), false).unwrap();
    assert_eq!(pc.feed(5, &start, 0).voice, None);
    assert_eq!(pc.feed(1, &[0, 0, 0x3e, 0, 0, 0, 0, 0], 0).keys, vec![("hid:7:62".to_string(), true)]);
}

#[test]
fn ble_voice_protocol_is_adopted_by_remotes_on_that_peer_only_once() {
    use remotehub_core::model::{Connection, ConnectionTransport, Remote, VoiceConfig};
    let make = |id: &str, transport: ConnectionTransport, unit: &str, vp: Option<VoiceProtocolId>| Remote {
        id: id.into(),
        name: id.into(),
        connections: vec![Connection {
            transport,
            vendor: 0x2717,
            product: 0x32B8,
            units: vec![unit.into()],
            vendor_id_source: None,
        }],
        voice_protocol: vp,
        active_profile_id: format!("p-{id}"),
        profiles: Vec::new(),
        voice: VoiceConfig::default(),
    };
    let mut lib = RemoteLibrary::default();
    lib.remotes.push(make("mine", ConnectionTransport::Bluetooth, "a2:00:00:00:00:01", None));
    lib.remotes.push(make("other", ConnectionTransport::Bluetooth, "11:22:33:44:55:66", None));
    lib.remotes.push(make("usb", ConnectionTransport::Usb, "A2:00:00:00:00:01", None));
    lib.remotes.push(make(
        "set",
        ConnectionTransport::Bluetooth,
        "A2:00:00:00:00:01",
        Some(VoiceProtocolId::AtvVoice),
    ));
    assert!(lib.adopt_ble_voice_protocol("A2:00:00:00:00:01", VoiceProtocolId::HidMsbc));
    let vp = |id: &str| lib.remotes.iter().find(|r| r.id == id).unwrap().voice_protocol;
    assert_eq!(vp("mine"), Some(VoiceProtocolId::HidMsbc));
    assert_eq!(vp("other"), None);
    assert_eq!(vp("usb"), None);
    assert_eq!(vp("set"), Some(VoiceProtocolId::AtvVoice));
    assert!(!lib.adopt_ble_voice_protocol("A2:00:00:00:00:01", VoiceProtocolId::HidMsbc));
}

#[test]
fn system_bluetooth_voice_is_adopted_by_pnp_id_and_wanted_only_with_a_reason() {
    use remotehub_core::model::{Button, Connection, ConnectionTransport, Profile, Remote, VoiceConfig};
    let voice_btn: Button = serde_json::from_value(serde_json::json!({
        "id": "btn-voice", "name": "语音", "trigger": "", "role": "voice",
    }))
    .unwrap();
    let make = |id: &str, product: u16, units: Vec<String>, voice_key: bool| Remote {
        id: id.into(),
        name: id.into(),
        connections: vec![Connection {
            transport: ConnectionTransport::Bluetooth,
            vendor: 0x18D1,
            product,
            units,
            vendor_id_source: None,
        }],
        voice_protocol: None,
        active_profile_id: format!("p-{id}"),
        profiles: vec![{
            let mut p: Profile = serde_json::from_value(serde_json::json!({"id": format!("p-{id}")})).unwrap();
            if voice_key {
                p.buttons.push(voice_btn.clone());
            }
            p
        }],
        voice: VoiceConfig::default(),
    };
    let mut lib = RemoteLibrary::default();
    lib.remotes.push(make("system", 0x9450, Vec::new(), true));
    lib.remotes.push(make("dongle", 0x9450, vec!["A2:00:00:00:00:01".into()], true));
    lib.remotes.push(make("plain", 0x9450, Vec::new(), false));
    lib.remotes.push(make("elsewhere", 0x1234, Vec::new(), true));
    let get = |lib: &RemoteLibrary, id: &str| lib.remotes.iter().find(|r| r.id == id).unwrap().clone();

    // Only a system-paired remote with a marked voice key opens Bluetooth before it is known.
    assert!(get(&lib, "system").wants_system_ble_voice());
    assert!(!get(&lib, "dongle").wants_system_ble_voice());
    assert!(!get(&lib, "plain").wants_system_ble_voice());

    assert!(lib.adopt_system_ble_voice_protocol(0x18D1, 0x9450, VoiceProtocolId::AtvVoice));
    assert_eq!(get(&lib, "system").voice_protocol, Some(VoiceProtocolId::AtvVoice));
    assert_eq!(get(&lib, "plain").voice_protocol, Some(VoiceProtocolId::AtvVoice));
    assert_eq!(get(&lib, "dongle").voice_protocol, None);
    assert_eq!(get(&lib, "elsewhere").voice_protocol, None);
    assert!(get(&lib, "plain").wants_system_ble_voice());
    assert!(!lib.adopt_system_ble_voice_protocol(0x18D1, 0x9450, VoiceProtocolId::AtvVoice));
}

#[test]
fn hid_msbc_remote_gets_voice_key_trigger_bound_like_0416() {
    use remotehub_core::model::{Button, Connection, ConnectionTransport, Profile, Remote, VoiceConfig};
    let voice_btn: Button = serde_json::from_value(serde_json::json!({
        "id": "btn-voice", "name": "语音", "trigger": "", "role": "voice",
        "rect": [0.4, 0.4, 0.1, 0.1], "action": {"kind": "voice"},
        "double_action": {"kind": "none"}, "long_action": {"kind": "none"}
    }))
    .unwrap();
    let mut remote = Remote {
        id: "mi".into(),
        name: "MI".into(),
        connections: vec![Connection {
            transport: ConnectionTransport::Bluetooth,
            vendor: 0x2717,
            product: 0x32B8,
            units: vec!["A2:00:00:00:00:01".into()],
            vendor_id_source: None,
        }],
        voice_protocol: None,
        active_profile_id: "p".into(),
        profiles: vec![Profile {
            version: 1,
            id: "p".into(),
            name: "默认".into(),
            vendor: 0x2717,
            product: 0x32B8,
            image: String::new(),
            buttons: vec![voice_btn],
            app_layers: Vec::new(),
        }],
        voice: VoiceConfig::default(),
    };
    remote.bind_protocol_voice_keys();
    assert_eq!(remote.profiles[0].buttons[0].trigger, "");
    remote.voice_protocol = Some(VoiceProtocolId::HidMsbc);
    remote.bind_protocol_voice_keys();
    assert_eq!(remote.profiles[0].buttons[0].trigger, "hid:7:62");
}

#[test]
fn hid_msbc_take_never_outlives_the_key() {
    use remotehub_core::protocols::HidMsbcSession;
    let frames = include_bytes!("../../codec-msbc/tests/fixtures/sweep.msbc");
    let notes = msbc_remote_notifications(&frames[..57 * 4]);
    let mut start = [0u8; 20];
    start[0] = 1;

    // 1. Voice key release ends the take (after the tail) even if report 5 `00` is lost.
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(1, &[0, 0, 0x3e, 0, 0, 0, 0, 0], 0);
    assert_eq!(s.feed(5, &start, 0).voice, Some(true));
    let ev = s.feed(1, &[0; 8], 100);
    assert_eq!(ev.voice, None);
    assert!(ev.keys.is_empty());
    assert_eq!(s.feed(5, &[0u8; 20], 120).voice, None);
    assert_eq!(s.tick(150).voice, Some(false), "no tail audio: ends at once");

    // 2. Audio that stops ends the take after the gap; a quick tap (no audio) after 2 s.
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(5, &start, 0);
    for (i, (report, chunk)) in notes.iter().enumerate() {
        s.feed(*report, chunk, 10 + i as u64);
    }
    assert_eq!(s.tick(300).voice, None);
    assert_eq!(s.tick(600).voice, Some(false));
    assert_eq!(s.tick(5_000).voice, None);

    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(5, &start, 1_000);
    assert_eq!(s.tick(2_900).voice, None);
    assert_eq!(s.tick(3_100).voice, Some(false));
}

#[test]
fn hid_msbc_tail_frames_after_release_are_still_decoded() {
    use remotehub_core::protocols::HidMsbcSession;
    let frames = include_bytes!("../../codec-msbc/tests/fixtures/sweep.msbc");
    let notes = msbc_remote_notifications(&frames[..57 * 6]);
    let mut start = [0u8; 20];
    start[0] = 1;
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(5, &start, 0);
    let (head, tail) = notes.split_at(9); // 3 frames before the release, 3 after
    let mut decoded = 0;
    for (i, (report, chunk)) in head.iter().enumerate() {
        decoded += s.feed(*report, chunk, 10 + i as u64).pcm_16k.len() / 240;
    }
    assert_eq!(s.feed(5, &[0u8; 20], 30).voice, None);
    for (i, (report, chunk)) in tail.iter().enumerate() {
        decoded += s.feed(*report, chunk, 35 + i as u64).pcm_16k.len() / 240;
        assert_eq!(s.tick(35 + i as u64).voice, None);
    }
    assert_eq!(decoded, 6, "frames sent after the release are kept");
    // Quiet after the tail frames: the take ends.
    assert_eq!(s.tick(200).voice, Some(false));

    // A re-press during the tail ends the old take and starts a new one.
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(5, &start, 0);
    s.feed(5, &[0u8; 20], 50);
    let ev = s.feed(5, &start, 60);
    assert_eq!(ev.voice, Some(true));
    assert!(ev.voice_restarted);
}

/// Keys the 补键组件 recovers (`btle:` on macOS, `gatt:` on Windows) and the ATV Voice key heard over
/// the computer's own Bluetooth (`atv:voice`) are learned on the photo like any key, so a remote
/// made of them must save (2026-11-27: `18D1:9450` learned 14 keys, then 「保存失败」).
#[test]
fn recovered_and_atv_voice_trigger_codes_save() {
    use remotehub_core::model::{Button, Connection, ConnectionTransport, Profile, Remote, VoiceConfig};
    let button = |id: &str, trigger: &str| -> Button {
        serde_json::from_value(serde_json::json!({
            "id": id, "name": id, "trigger": trigger,
            "rect": [0.4, 0.4, 0.1, 0.1], "action": {"kind": "none"},
            "double_action": {"kind": "none"}, "long_action": {"kind": "none"}
        }))
        .unwrap()
    };
    let remote = |triggers: &[&str]| Remote {
        id: "remote-1".into(),
        name: "18D1:9450".into(),
        connections: vec![Connection {
            transport: ConnectionTransport::Bluetooth,
            vendor: 0x18D1,
            product: 0x9450,
            units: Vec::new(),
            vendor_id_source: Some(2),
        }],
        voice_protocol: None,
        active_profile_id: "p".into(),
        profiles: vec![Profile {
            version: 1,
            id: "p".into(),
            name: "默认".into(),
            vendor: 0x18D1,
            product: 0x9450,
            image: String::new(),
            buttons: triggers
                .iter()
                .enumerate()
                .map(|(i, t)| button(&format!("b{i}"), t))
                .collect(),
            app_layers: Vec::new(),
        }],
        voice: VoiceConfig::default(),
    };
    let ok = remote(&["btle:2:4300", "btle:2:9e01", "gatt:29:4200", "atv:voice", "hid:12:233"]);
    assert!(ok.validate(Some("macos")).is_ok(), "{:?}", ok.validate(Some("macos")));
    for bad in ["btle:2:", "btle::4300", "btle:2:430", "btle:2:43zz", "btle:12345:00", "gatt:29", "atv:other", "x:1:00"] {
        assert!(remote(&[bad]).validate(Some("macos")).is_err(), "{bad} must be rejected");
    }
}

#[test]
fn hid_msbc_whole_frame_notifications_decode_like_split_ones() {
    use remotehub_core::protocols::HidMsbcSession;
    let frames = include_bytes!("../../codec-msbc/tests/fixtures/sweep.msbc");
    let reference = include_bytes!("../../codec-msbc/tests/fixtures/sweep.ffmpeg.s16le");
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    let mut start = [0u8; 20];
    start[0] = 1;
    s.feed(5, &start, 0);
    // A raised ATT MTU: each 60-byte H2 frame arrives in one notification.
    let mut whole: Vec<(u8, Vec<u8>)> = Vec::new();
    for (report, chunk) in msbc_remote_notifications(frames) {
        match whole.last_mut() {
            Some((r, buf)) if *r == report && buf.len() < 60 => buf.extend_from_slice(&chunk),
            _ => whole.push((report, chunk)),
        }
    }
    assert!(whole.iter().all(|(_, b)| b.len() == 60));
    let mut pcm = Vec::new();
    let mut dropped = 0;
    for (report, note) in &whole {
        let ev = s.feed(*report, note, 0);
        pcm.extend_from_slice(&ev.pcm_16k);
        dropped += ev.dropped_frames;
    }
    assert_eq!(dropped, 0);
    assert_eq!(pcm.as_slice(), reference.as_slice());

    // Two frames in one notification are both decoded.
    let mut s = HidMsbcSession::new(&msbc_remote_report_map(), true).unwrap();
    s.feed(5, &start, 0);
    let mut two = whole[0].1.clone();
    two.extend_from_slice(&whole[1].1);
    assert_eq!(s.feed(6, &two, 0).pcm_16k.len(), 2 * 240);
}

#[test]
fn short_ble_hid_report_decodes_complete_fields_without_truncation() {
    use remotehub_core::hid_reports::{HidError, HidReports};
    // Exact Consumer Control Report ID 2 from `18D1:9450` (0x011B): 16-bit Consumer usage
    // followed by a trailing 8-bit NullState Numeric Key Pad field (24 bits declared total),
    // while the firmware sends 2-byte notifications (`[0x43, 0x00]`).
    let report_map: [u8; 42] = [
        0x05, 0x0c, 0x09, 0x01, 0xa1, 0x01, 0x85, 0x02, 0x19, 0x00, 0x2a, 0x9c, 0x02, 0x15, 0x00,
        0x26, 0x9c, 0x02, 0x95, 0x01, 0x75, 0x10, 0x81, 0x00, 0x09, 0x02, 0xa1, 0x02, 0x05, 0x09,
        0x19, 0x01, 0x29, 0x0a, 0x15, 0x01, 0x25, 0x0a, 0x95, 0x01, 0x75, 0x08,
    ];
    let mut desc = report_map.to_vec();
    desc.extend_from_slice(&[0x81, 0x40, 0xc0, 0xc0]);
    let mut parser = HidReports::parse(&desc).unwrap();
    assert_eq!(
        parser.decode(&[0x02, 0x43, 0x00]).unwrap(),
        vec![("hid:12:67".to_string(), true)]
    );
    assert_eq!(
        parser.decode(&[0x02, 0x00, 0x00]).unwrap(),
        vec![("hid:12:67".to_string(), false)]
    );
    assert_eq!(parser.decode(&[0x02]), Err(HidError::ReportTruncated));
}

#[test]
fn mouse_move_serde_and_opener_conflict_validation() {
    use remotehub_core::model::{AppLayer, Button, GestureSlot, MouseMoveSpec, Profile};
    use std::collections::BTreeMap;

    let mut bindings = BTreeMap::new();
    bindings.insert("up".into(), "b-up".into());
    bindings.insert("down".into(), "b-down".into());
    bindings.insert("left".into(), "b-left".into());
    bindings.insert("right".into(), "b-right".into());
    bindings.insert("ok".into(), "b-ok".into());
    bindings.insert("back".into(), "b-back".into());

    let act = Action::MouseMove {
        spec: MouseMoveSpec {
            bindings: bindings.clone(),
        },
    };
    let json = serde_json::to_string(&act).unwrap();
    let parsed: Action = serde_json::from_str(&json).unwrap();
    assert_eq!(parsed, act);

    // Allowed on single, double, and long gestures (validate action directly)
    act.validate(Some("darwin")).unwrap();
    act.validate(Some("win32")).unwrap();

    let make_btn = |id: &str, trigger: &str, role: &str| Button {
        id: id.into(),
        name: id.into(),
        trigger: trigger.into(),
        extra_triggers: Vec::new(),
        role: role.into(),
        rect: [0.0, 0.0, 0.1, 0.1],
        action: Action::None,
        double_action: Action::None,
        long_action: Action::None,
        raw_packet: None,
    };

    // Valid profile: opener ("b-home") is NOT one of the 5 control slots
    let mut home = make_btn("b-home", "hid:12:547", "");
    home.long_action = act.clone();
    let profile = Profile {
        id: "p1".into(),
        name: "默认".into(),
        vendor: 0x18D1,
        product: 0x9450,
        image: String::new(),
        version: 1,
        buttons: vec![
            home,
            make_btn("b-up", "hid:7:82", "up"),
            make_btn("b-down", "hid:7:81", "down"),
            make_btn("b-left", "hid:7:80", "left"),
            make_btn("b-right", "hid:7:79", "right"),
            make_btn("b-ok", "hid:7:40", "ok"),
            make_btn("b-back", "hid:12:548", "back"),
        ],
        app_layers: Vec::new(),
    };
    profile.validate(Some("darwin")).unwrap();

    // Invalid: opener ("b-ok") conflicts with one of the 5 control slots
    let mut bad_profile = profile.clone();
    bad_profile.buttons[5].long_action = act.clone();
    let err = bad_profile.validate(Some("darwin")).unwrap_err().to_string();
    assert!(err.contains("不能同时作为方向键或确定键"), "{err}");

    // Invalid: app_layer override also rejects opener conflict
    let mut bad_layer = profile.clone();
    bad_layer.app_layers.push(AppLayer {
        id: "l1".into(),
        app_id: "com.apple.Safari".into(),
        name: "Safari".into(),
        enabled: true,
        passthrough: false,
        overrides: BTreeMap::from([(
            "b-left".into(),
            BTreeMap::from([(GestureSlot::Double, act.clone())]),
        )]),
    });
    assert!(bad_layer.validate(Some("darwin")).is_err());

    // Invalid: duplicate button bound to two slots
    let mut dup_bindings = bindings.clone();
    dup_bindings.insert("right".into(), "b-left".into());
    let dup = Action::MouseMove {
        spec: MouseMoveSpec {
            bindings: dup_bindings,
        },
    };
    assert!(dup.validate(Some("darwin")).is_err());
}

#[test]
fn full_104_key_chords_and_multi_key_selections_validate_cleanly() {
    use remotehub_core::model::validate_keys;

    // Common manual selections from the 104-key picker (Issue #13: Win+H, Ctrl+Shift+1, bare H)
    for chord in [
        vec!["h".to_string()],
        vec!["cmd".to_string(), "h".to_string()],
        vec!["ctrl".to_string(), "shift".to_string(), "1".to_string()],
        vec!["ctrl".to_string(), "alt".to_string(), "rcmd".to_string()],
        vec!["num_lock".to_string(), "num_7".to_string(), "num_enter".to_string()],
    ] {
        assert!(validate_keys(&chord, false, Some("win32")).is_ok(), "{chord:?}");
        assert!(validate_keys(&chord, false, Some("darwin")).is_ok(), "{chord:?}");
    }

    // Selecting all 104 keys of a Windows 104-key keyboard at once
    let mut all_win_104: Vec<String> = vec![
        "esc", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12",
        "`", "1", "2", "3", "4", "5", "6", "7", "8", "9", "0", "-", "=", "backspace",
        "tab", "q", "w", "e", "r", "t", "y", "u", "i", "o", "p", "[", "]", "\\",
        "caps_lock", "a", "s", "d", "f", "g", "h", "j", "k", "l", ";", "'", "enter",
        "shift", "z", "x", "c", "v", "b", "n", "m", ",", ".", "/", "rshift",
        "ctrl", "cmd", "alt", "space", "ralt", "rcmd", "menu", "rctrl",
        "print_screen", "scroll_lock", "pause",
        "insert", "home", "pageup", "delete", "end", "pagedown",
        "up", "left", "down", "right",
        "num_lock", "num_div", "num_mul", "num_sub",
        "num_7", "num_8", "num_9", "num_add",
        "num_4", "num_5", "num_6",
        "num_1", "num_2", "num_3", "num_enter",
        "num_0", "num_dec",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    assert_eq!(all_win_104.len(), 104);
    assert!(validate_keys(&all_win_104, false, Some("win32")).is_ok());

    // On macOS, the top-right 3 keys are F13/F14/F15 instead of PrtSc/ScrLk/Pause
    for k in &mut all_win_104 {
        match k.as_str() {
            "print_screen" => *k = "f13".to_string(),
            "scroll_lock" => *k = "f14".to_string(),
            "pause" => *k = "f15".to_string(),
            _ => {}
        }
    }
    assert!(validate_keys(&all_win_104, false, Some("darwin")).is_ok());
}

#[test]
fn github_downloads_fall_back_to_mirrors_in_order() {
    use remotehub_core::updater::{
        DEFAULT_UPDATE_FEED_URL, GITHUB_DOWNLOAD_MIRRORS, OFFICIAL_SITE_DOWNLOAD_BASE,
        OFFICIAL_SITE_LATEST_FEED_URL, default_update_feed_sources, github_download_sources,
        official_site_download_url,
    };
    let meta = "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.0-rc.1/SHA256SUMS.txt";
    let s = github_download_sources(meta);
    assert_eq!(s[0], format!("{OFFICIAL_SITE_DOWNLOAD_BASE}v1.0.0-rc.1/SHA256SUMS.txt"));
    assert_eq!(s[1], meta);
    assert_eq!(s.len(), 2 + GITHUB_DOWNLOAD_MIRRORS.len());
    assert_eq!(s[2], format!("https://gh-proxy.com/{meta}"));

    let pkg = "https://github.com/yizhixiaoheigou/10RemoteHub/releases/download/v1.0.1/10RemoteHub-1.0.1-macos-arm64-Setup.pkg";
    let ps = github_download_sources(pkg);
    assert_eq!(ps[0], format!("{OFFICIAL_SITE_DOWNLOAD_BASE}10RemoteHub-1.0.1-macos-arm64-Setup.pkg"));
    assert_eq!(ps[1], pkg);

    // 非官方仓库只走原地址 + 公益镜像，不映射官网。
    let third_party = "https://github.com/other/repo/releases/download/v1.0.0/app.pkg";
    assert_eq!(official_site_download_url(third_party), None);
    let ts = github_download_sources(third_party);
    assert_eq!(ts[0], third_party);
    assert_eq!(ts.len(), 1 + GITHUB_DOWNLOAD_MIRRORS.len());

    // 本地测试地址只直连。
    assert_eq!(
        github_download_sources("http://127.0.0.1:8799/latest.json"),
        vec!["http://127.0.0.1:8799/latest.json"]
    );

    // 默认更新源先查 GitHub，再回退官网 latest.json。
    assert_eq!(
        default_update_feed_sources(DEFAULT_UPDATE_FEED_URL),
        vec![DEFAULT_UPDATE_FEED_URL, OFFICIAL_SITE_LATEST_FEED_URL]
    );
    assert_eq!(
        default_update_feed_sources("http://127.0.0.1:8799/latest.json"),
        vec!["http://127.0.0.1:8799/latest.json"]
    );
}

/// `0416:0602` reports its voice key itself (`01 82 03`, byte 6 = press / release) whatever the
/// phase; the engine merges that with `hid:7:62`. `0416:0601` keeps its own start/stop handling.
#[test]
fn usb_0416_0602_reports_the_receiver_voice_key() {
    let press = [0x01, 0x82, 0x03, 0x00, 0x00, 0x00, 0x01, 0x00, 0x78];
    let release = [0x01, 0x82, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00];
    let mut s = Usb0416VoiceSession::new();
    let ev = s.feed_report(&press, 1000);
    assert_eq!(ev.receiver_voice_key, Some(true));
    assert_eq!(s.phase(), Usb0416Phase::HandshakeStep1, "the press still starts the handshake");
    // Busy re-press: still acknowledged, still reported.
    let ev = s.feed_report(&press, 1100);
    assert_eq!(ev.receiver_voice_key, Some(true));
    assert_eq!(&ev.commands[0][..4], &[0x01, 0x82, 0x01, 0x00]);
    let ev = s.feed_report(&release, 1200);
    assert_eq!(ev.receiver_voice_key, Some(false));
    assert!(!ev.is_empty());
    assert_eq!(s.feed_report(&[0x01, 0x86, 0x00], 1300).receiver_voice_key, None);

    let mut s0601 = Usb0416VoiceSession::new_for_product(0x0601);
    assert_eq!(s0601.feed_report(&press, 1000).receiver_voice_key, None);
    assert_eq!(s0601.feed_report(&release, 1200).receiver_voice_key, None);
}
