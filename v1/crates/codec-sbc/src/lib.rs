//! Minimal SBC decoder for the 3ModeRemote (C753:527D) BLE voice channel.
//!
//! Only the layout this remote emits is supported: sync 0x9C, 16 kHz, 16 blocks,
//! mono, loudness allocation, 8 subbands, bitpool 30. One 68-byte frame decodes
//! to 128 samples (8 ms) of 16-bit PCM at 16 kHz.
//!
//! The tables and filter arithmetic match FFmpeg `libavcodec/sbcdec.c` /
//! `sbcdec_data.h` (LGPL); the offline reference is `decode_sbc.py`.

pub const FRAME_LEN: usize = 68;
pub const SAMPLES_PER_FRAME: usize = 128;
pub const SAMPLE_RATE: u32 = 16_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SbcError {
    /// Wrong length or missing sync word.
    BadFrame,
    /// EBU CRC8 mismatch (header + scale factors).
    BadCrc,
    /// Not the mono/16-block/8-subband/bitpool-30 layout.
    UnsupportedLayout,
}

/// EBU CRC8 used by SBC: polynomial 0x1D, init 0x0F.
/// For a voice frame the protected bits are the 48 bits of
/// `header[1..3] + scale_factors[4..8]`.
pub fn crc8_ebu(data: &[u8], nbits: usize) -> u8 {
    let mut crc: u8 = 0x0F;
    let nbytes = nbits >> 3;
    let nrem = nbits & 7;
    for &b in &data[..nbytes] {
        crc ^= b;
        for _ in 0..8 {
            crc = if crc & 0x80 != 0 { (crc << 1) ^ 0x1D } else { crc << 1 };
        }
    }
    if nrem != 0 {
        let mut bits = data[nbytes];
        for _ in 0..nrem {
            let mask = bits ^ crc;
            crc = (crc << 1) ^ ((mask >> 7) & 0x1D);
            bits <<= 1;
        }
    }
    crc
}

const OFFSET8: [[i32; 8]; 4] = [
    [-2, 0, 0, 0, 0, 0, 0, 1],
    [-3, 0, 0, 0, 0, 0, 1, 2],
    [-4, 0, 0, 0, 0, 0, 1, 2],
    [-4, 0, 0, 0, 0, 0, 1, 2],
];

const PROTO8_M0: [i32; 40] = [
    0, -1484, -17826, 17825, 1483, -42, -2105, -21754,
    13942, 916, -90, -2742, -25579, 10243, 432, -146,
    -3342, -29150, 6844, 46, -216, -3842, -32314, 3837,
    -237, -299, -4170, -34935, 1288, -424, -388, -4253,
    -36898, -767, -523, -468, -4016, -38114, -2322, -552,
];

const PROTO8_M1: [i32; 40] = [
    -528, -3392, -38524, -3392, -528, -552, -2322, -38114,
    -4016, -468, -523, -767, -36898, -4253, -388, -424,
    1288, -34935, -4170, -299, -237, 3837, -32314, -3842,
    -216, 46, 6844, -29150, -3342, -146, 432, 10243,
    -25579, -2742, -90, 916, 13942, -21754, -2105, -42,
];

const SYN8: [i32; 128] = [
    5792, -5793, -5793, 5792, 5792, -5793, -5793, 5792,
    4551, -8035, 1598, 6811, -6812, -1599, 8034, -4552,
    3134, -7569, 7568, -3135, -3135, 7568, -7569, 3134,
    1598, -4552, 6811, -8035, 8034, -6812, 4551, -1599,
    0, 0, 0, 0, 0, 0, 0, 0,
    -1599, 4551, -6812, 8034, -8035, 6811, -4552, 1598,
    -3135, 7568, -7569, 3134, 3134, -7569, 7568, -3135,
    -4552, 8034, -1599, -6812, 6811, 1598, -8035, 4551,
    -5793, 5792, 5792, -5793, -5793, 5792, 5792, -5793,
    -6812, 1598, 8034, 4551, -4552, -8035, -1599, 6811,
    -7569, -3135, 3134, 7568, 7568, 3134, -3135, -7569,
    -8035, -6812, -4552, -1599, 1598, 4551, 6811, 8034,
    -8192, -8192, -8192, -8192, -8192, -8192, -8192, -8192,
    -8035, -6812, -4552, -1599, 1598, 4551, 6811, 8034,
    -7569, -3135, 3134, 7568, 7568, 3134, -3135, -7569,
    -6812, 1598, 8034, 4551, -4552, -8035, -1599, 6811,
];

/// Loudness bit allocation, mono (bitpool 30 across 8 subbands).
fn calc_bits_mono(sf: &[i32; 8], bitpool: i32, freq: usize) -> [u8; 8] {
    let mut bitneed = [0i32; 8];
    let mut max_bitneed = 0i32;
    for sb in 0..8 {
        let bn = if sf[sb] == 0 {
            -5
        } else {
            let loud = sf[sb] - OFFSET8[freq][sb];
            if loud > 0 { loud / 2 } else { loud }
        };
        bitneed[sb] = bn;
        if bn > max_bitneed {
            max_bitneed = bn;
        }
    }
    let mut bitcount = 0i32;
    let mut slicecount = 0i32;
    let mut bitslice = max_bitneed + 1;
    loop {
        bitslice -= 1;
        bitcount += slicecount;
        slicecount = 0;
        for &bn in &bitneed {
            if bn > bitslice + 1 && bn < bitslice + 16 {
                slicecount += 1;
            } else if bn == bitslice + 1 {
                slicecount += 2;
            }
        }
        if bitcount + slicecount >= bitpool {
            break;
        }
    }
    if bitcount + slicecount == bitpool {
        bitcount += slicecount;
        bitslice -= 1;
    }
    let mut bits = [0i32; 8];
    for sb in 0..8 {
        if bitneed[sb] < bitslice + 2 {
            bits[sb] = 0;
        } else {
            let b = bitneed[sb] - bitslice;
            bits[sb] = if b > 16 { 16 } else { b };
        }
    }
    let mut sb = 0usize;
    while bitcount < bitpool && sb < 8 {
        if bits[sb] >= 2 && bits[sb] < 16 {
            bits[sb] += 1;
            bitcount += 1;
        } else if bitneed[sb] == bitslice + 1 && bitpool > bitcount + 1 {
            bits[sb] = 2;
            bitcount += 2;
        }
        sb += 1;
    }
    sb = 0;
    while bitcount < bitpool && sb < 8 {
        if bits[sb] < 16 {
            bits[sb] += 1;
            bitcount += 1;
        }
        sb += 1;
    }
    let mut out = [0u8; 8];
    for i in 0..8 {
        out[i] = bits[i] as u8;
    }
    out
}

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8], bitpos: usize) -> Self {
        Self { data, pos: bitpos }
    }

    fn get(&mut self, n: u32) -> u32 {
        let mut v = 0u32;
        for _ in 0..n {
            let byte = self.data[self.pos >> 3];
            let bit = (byte >> (7 - (self.pos & 7))) & 1;
            v = (v << 1) | bit as u32;
            self.pos += 1;
        }
        v
    }
}

/// Stateful SBC decoder (synthesis filter memory persists across frames).
pub struct SbcDecoder {
    v: [i32; 170],
    offset: [i32; 16],
}

impl Default for SbcDecoder {
    fn default() -> Self {
        Self::new()
    }
}

impl SbcDecoder {
    pub fn new() -> Self {
        let mut offset = [0i32; 16];
        for (i, o) in offset.iter_mut().enumerate() {
            *o = 10 * i as i32 + 10;
        }
        Self { v: [0; 170], offset }
    }

    /// Clear filter state (call at `START` so a new take starts from silence).
    pub fn reset(&mut self) {
        *self = Self::new();
    }

    /// Decode one 68-byte voice frame into 128 mono samples.
    pub fn decode(&mut self, frame: &[u8]) -> Result<[i16; SAMPLES_PER_FRAME], SbcError> {
        if frame.len() != FRAME_LEN || frame[0] != 0x9C {
            return Err(SbcError::BadFrame);
        }
        let b1 = frame[1];
        let b2 = frame[2];
        let freq = ((b1 >> 6) & 3) as usize;
        let blocks = 4 * (((b1 >> 4) & 3) as usize) + 4;
        let mode = (b1 >> 2) & 3;
        let alloc = (b1 >> 1) & 1;
        let subbands = if (b1 & 1) != 0 { 8 } else { 4 };
        if blocks != 16 || mode != 0 || alloc != 0 || subbands != 8 || b2 != 30 {
            return Err(SbcError::UnsupportedLayout);
        }
        // CRC8 over header[1..3] + scale factors (bytes 4..8), 48 bits.
        // Protected bits: header bytes 1..3 (skipping the CRC byte itself) followed by
        // the four scale-factor bytes 4..8.
        let crc_src = [frame[1], frame[2], frame[4], frame[5], frame[6], frame[7]];
        if crc8_ebu(&crc_src, 48) != frame[3] {
            return Err(SbcError::BadCrc);
        }
        let mut sf = [0i32; 8];
        for i in 0..8 {
            let byte = frame[4 + i / 2];
            sf[i] = ((byte >> if i % 2 == 0 { 4 } else { 0 }) & 0xF) as i32;
        }
        let bits = calc_bits_mono(&sf, b2 as i32, freq);
        let mut br = BitReader::new(frame, 64);
        let mut blocks_sb = [[0i32; 8]; 16];
        for blk in 0..16 {
            for sb in 0..8 {
                let b = bits[sb] as u32;
                if b == 0 {
                    blocks_sb[blk][sb] = 0;
                    continue;
                }
                let levels = (1i64 << b) - 1;
                let raw = br.get(b) as i64;
                let shift = sf[sb] + 3;
                let val = ((((raw << 1) | 1) << shift) / levels) - (1i64 << shift);
                blocks_sb[blk][sb] = val as i32;
            }
        }
        let mut out = [0i16; SAMPLES_PER_FRAME];
        for blk in 0..16 {
            let row = &blocks_sb[blk];
            // 8 subbands x 16 synthesis window slots
            for i in 0..16 {
                self.offset[i] -= 1;
                if self.offset[i] < 0 {
                    self.offset[i] = 159;
                    self.v.copy_within(0..9, 160);
                }
                let m = &SYN8[i * 8..i * 8 + 8];
                let s = m[0] as i64 * row[0] as i64
                    + m[1] as i64 * row[1] as i64
                    + m[2] as i64 * row[2] as i64
                    + m[3] as i64 * row[3] as i64
                    + m[4] as i64 * row[4] as i64
                    + m[5] as i64 * row[5] as i64
                    + m[6] as i64 * row[6] as i64
                    + m[7] as i64 * row[7] as i64;
                self.v[self.offset[i] as usize] = (s as i32) >> 15;
            }
            for i in 0..8 {
                let k = (i + 8) & 0xF;
                let idx = i * 5;
                let oi = self.offset[i] as usize;
                let ok = self.offset[k] as usize;
                let v = &self.v;
                let s = v[oi] as i64 * PROTO8_M0[idx] as i64
                    + v[ok + 1] as i64 * PROTO8_M1[idx] as i64
                    + v[oi + 2] as i64 * PROTO8_M0[idx + 1] as i64
                    + v[ok + 3] as i64 * PROTO8_M1[idx + 1] as i64
                    + v[oi + 4] as i64 * PROTO8_M0[idx + 2] as i64
                    + v[ok + 5] as i64 * PROTO8_M1[idx + 2] as i64
                    + v[oi + 6] as i64 * PROTO8_M0[idx + 3] as i64
                    + v[ok + 7] as i64 * PROTO8_M1[idx + 3] as i64
                    + v[oi + 8] as i64 * PROTO8_M0[idx + 4] as i64
                    + v[ok + 9] as i64 * PROTO8_M1[idx + 4] as i64;
                let val = ((s as i32) >> 15).clamp(i16::MIN as i32, i16::MAX as i32);
                out[blk * 8 + i] = val as i16;
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// burst_1 frame 31 of capture/ble-raw-1433.txt (first voiced frame).
    const GOLDEN_FRAME: [u8; 68] = [
        0x9C, 0x31, 0x1E, 0x1D, 0xA6, 0x65, 0x55, 0x54, 0x8E, 0x57, 0x31, 0xC6, 0x6B, 0x22, 0x05, 0x19, 0xB3, 0x66, 0xCD, 0x68, 0xDD, 0x91, 0x56, 0xA7, 0x71, 0x63, 0x22, 0xF5, 0xDF, 0x28, 0x9C, 0xE7, 0x8A, 0x5B, 0x30, 0x0A, 0x51, 0x69, 0xB9, 0x64, 0x0D, 0xBA, 0xF9, 0x1D, 0xB5, 0x4C, 0x86, 0x32, 0xDD, 0x2A, 0x6A, 0x12, 0x6D, 0x87, 0x57, 0x81, 0x55, 0xE6, 0x59, 0xA4, 0xD7, 0x18, 0x82, 0xEB, 0x59, 0x16, 0xDB, 0x2D,
    ];
    const GOLDEN_PCM: [i16; 128] = [
        0, -1, -1, -1, 0, 1, 1, 1, 2, 3, 3, 2, 1, -1, -3, -4,
        -5, -5, -3, -8, 3, 17, 10, 14, 14, 7, 4, -4, -22, -37, -66, -78,
        -81, -89, -81, -146, -55, 51, -6, 83, 114, 133, 203, 171, 165, 106, 163, 317,
        162, 160, 460, 430, 435, 510, 371, 444, 394, 356, 388, 296, 333, 353, 404, 469,
        492, 500, 636, 666, 481, 258, 583, 513, 457, 641, 514, 549, 395, 427, 695, 826,
        747, 682, 767, 900, 984, 974, 1037, 1190, 1133, 1123, 1087, 1204, 1218, 1333, 1321, 1240,
        1127, 1139, 1086, 999, 923, 1020, 995, 918, 1016, 1031, 1113, 828, 845, 944, 952, 1028,
        941, 910, 1005, 946, 974, 1056, 1032, 1252, 1268, 1476, 1355, 1222, 1145, 1146, 1192, 1187,
    ];

    #[test]
    fn crc8_ebu_reference() {
        assert_eq!(crc8_ebu(&[0x31, 0x1E, 0, 0, 0, 0], 48), 0x47);
        let crc_src = [GOLDEN_FRAME[1], GOLDEN_FRAME[2], GOLDEN_FRAME[4], GOLDEN_FRAME[5],
                       GOLDEN_FRAME[6], GOLDEN_FRAME[7]];
        assert_eq!(crc8_ebu(&crc_src, 48), GOLDEN_FRAME[3]);
    }

    #[test]
    fn decodes_golden_frame_from_capture() {
        let mut d = SbcDecoder::new();
        let pcm = d.decode(&GOLDEN_FRAME).expect("golden frame must decode");
        assert_eq!(pcm, GOLDEN_PCM);
    }

    #[test]
    fn rejects_bad_frame_crc_and_layout() {
        let mut d = SbcDecoder::new();
        assert_eq!(d.decode(&[0u8; 10]), Err(SbcError::BadFrame));
        let mut fr = [0u8; 68];
        fr[0] = 0x9C;
        fr[1] = 0x31;
        fr[2] = 0x1E;
        assert_eq!(d.decode(&fr), Err(SbcError::BadCrc));
        fr[3] = 0x47; // correct CRC for zero scale factors -> silent but valid
        assert!(d.decode(&fr).is_ok());
        fr[2] = 0x1F; // wrong bitpool
        assert_eq!(d.decode(&fr), Err(SbcError::UnsupportedLayout));
    }
}
