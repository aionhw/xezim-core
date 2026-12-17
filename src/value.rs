//! Value types for SystemVerilog simulation.
//! Supports 4-state logic (0, 1, X, Z) with arbitrary-width bit vectors.
//!
//! Optimized representation: values ≤64 bits use inline u64 storage,
//! avoiding heap allocation entirely. Wider values fall back to Vec<LogicBit>.

use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

/// A single 4-state logic bit.
///
/// `#[repr(u8)]` pins the discriminants to the 2-bit codes already used by
/// `to_code`/`from_code` (Zero=0, One=1, X=2, Z=3). That makes one `LogicBit`
/// exactly one byte with no padding and keeps packed-bit conversions stable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum LogicBit {
    Zero = 0,
    One = 1,
    X = 2,
    Z = 3,
}

impl LogicBit {
    pub fn from_char(c: char) -> Self {
        match c {
            '0' => Self::Zero,
            '1' => Self::One,
            'x' | 'X' => Self::X,
            'z' | 'Z' | '?' => Self::Z,
            _ => Self::X,
        }
    }

    pub fn to_bool(self) -> bool {
        matches!(self, Self::One)
    }

    pub fn is_known(self) -> bool {
        matches!(self, Self::Zero | Self::One)
    }

    /// Convert from 2-bit code (for packed storage).
    /// 00 = Zero, 01 = One, 10 = X, 11 = Z
    #[inline]
    pub fn from_code(code: u8) -> Self {
        match code & 0b11 {
            0b00 => Self::Zero,
            0b01 => Self::One,
            0b10 => Self::X,
            _ => Self::Z, // 0b11
        }
    }

    /// Convert to 2-bit code (for packed storage).
    /// Zero = 00, One = 01, X = 10, Z = 11
    #[inline]
    pub fn to_code(self) -> u8 {
        match self {
            Self::Zero => 0b00,
            Self::One => 0b01,
            Self::X => 0b10,
            Self::Z => 0b11,
        }
    }
}

impl fmt::Display for LogicBit {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Zero => write!(f, "0"),
            Self::One => write!(f, "1"),
            Self::X => write!(f, "x"),
            Self::Z => write!(f, "z"),
        }
    }
}

/// Storage for value bits. Values ≤64 bits use inline u64 pair.
/// Layout is explicit (`repr(C, u8)`): the discriminant byte sits at offset
/// 0 (`Inline` = 0) and the inline planes at offsets 8 (`val_bits`) and 16
/// (`xz_bits`), so a native code path can read a narrow signal's value with
/// plain loads. Keep `Inline` the first variant. The explicit layout is
/// opt-in (`native-layout` feature): the compiler's own layout runs the
/// interpreter about 0.8 % fewer instructions, so only native-code builds
/// pay for the fixed offsets.
#[cfg_attr(feature = "native-layout", repr(C, u8))]
#[derive(Debug, Clone, Eq)]
enum ValueStorage {
    /// Packed: val_bits holds 0/1, xz_bits marks X/Z.
    /// bit i: val=bit i of val_bits, xz=bit i of xz_bits
    /// 0: val=0,xz=0  1: val=1,xz=0  X: val=0,xz=1  Z: val=1,xz=1
    Inline { val_bits: u64, xz_bits: u64 },
    /// Two-state wide storage (>64 bits, all X/Z implicitly 0): single heap
    /// allocation `[0..nwords]` for `val`.
    Wide2State(Box<[u64]>),
    /// Four-state wide storage (>64 bits): single heap allocation holding
    /// `val` in `[0..nwords]` followed by `xz` in `[nwords..2*nwords]`.
    Wide4State(Box<[u64]>),
    /// Ref-counted big-endian two-state byte storage (>8 bytes / >64 bits),
    /// matching SV string layout (`bytes[0]` MSB, `bytes[len - 1]` LSB).
    /// Enables O(1) clone and zero-copy byte-slice reads across string ops.
    Bytes(Arc<[u8]>),
}

impl std::hash::Hash for ValueStorage {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Inline { val_bits, xz_bits } => {
                0u8.hash(state);
                val_bits.hash(state);
                xz_bits.hash(state);
            }
            Self::Wide2State(val) => {
                1u8.hash(state);
                val.hash(state);
            }
            Self::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at(n);
                1u8.hash(state);
                val.hash(state);
                if xz.iter().any(|&w| w != 0) {
                    2u8.hash(state);
                    xz.hash(state);
                }
            }
            Self::Bytes(bytes) => {
                1u8.hash(state);
                let n = Self::wide_nwords((bytes.len() * 8) as u32);
                let mut stack = [0u64; 32];
                if n <= stack.len() {
                    for (wi, slot) in stack[..n].iter_mut().enumerate() {
                        *slot = Self::bytes_word(bytes, wi);
                    }
                    stack[..n].hash(state);
                } else {
                    Self::bytes_to_words(bytes, (bytes.len() * 8) as u32).hash(state);
                }
            }
        }
    }
}

struct ZeroSeqSer(usize);
impl Serialize for ZeroSeqSer {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0))?;
        for _ in 0..self.0 {
            seq.serialize_element(&0u64)?;
        }
        seq.end()
    }
}

enum ValPlaneSer<'a> {
    Words(&'a [u64]),
    Bytes(&'a [u8]),
}
impl Serialize for ValPlaneSer<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match *self {
            Self::Words(w) => w.serialize(serializer),
            Self::Bytes(b) => {
                use serde::ser::SerializeSeq;
                let n = ValueStorage::wide_nwords((b.len() * 8) as u32);
                let mut seq = serializer.serialize_seq(Some(n))?;
                for wi in 0..n {
                    seq.serialize_element(&ValueStorage::bytes_word(b, wi))?;
                }
                seq.end()
            }
        }
    }
}

enum XzPlaneSer<'a> {
    Zeros(usize),
    Words(&'a [u64]),
}
impl Serialize for XzPlaneSer<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match *self {
            Self::Zeros(n) => ZeroSeqSer(n).serialize(serializer),
            Self::Words(w) => w.serialize(serializer),
        }
    }
}

#[derive(Serialize)]
#[serde(rename = "WidePlanes")]
struct WidePlanesSer<'a> {
    val: ValPlaneSer<'a>,
    xz: XzPlaneSer<'a>,
    nbits: u32,
}

#[derive(Serialize)]
#[serde(rename = "ValueStorage")]
enum ValueStorageSer<'a> {
    Inline { val_bits: u64, xz_bits: u64 },
    Wide(WidePlanesSer<'a>),
}

#[derive(Serialize)]
#[serde(rename = "Value")]
struct ValueSer<'a> {
    storage: ValueStorageSer<'a>,
    width: u32,
    is_signed: bool,
    is_real: bool,
    is_fill: bool,
}

#[derive(Deserialize)]
#[serde(rename = "WidePlanes")]
struct WidePlanesDe {
    val: Vec<u64>,
    xz: Vec<u64>,
    #[allow(dead_code)]
    nbits: u32,
}

#[derive(Deserialize)]
#[serde(rename = "ValueStorage")]
enum ValueStorageDe {
    Inline { val_bits: u64, xz_bits: u64 },
    Wide(WidePlanesDe),
}

impl<'de> Deserialize<'de> for ValueStorage {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        match ValueStorageDe::deserialize(deserializer)? {
            ValueStorageDe::Inline { val_bits, xz_bits } => Ok(Self::Inline { val_bits, xz_bits }),
            ValueStorageDe::Wide(planes) => {
                if planes.xz.iter().all(|&w| w == 0) {
                    Ok(Self::Wide2State(planes.val.into_boxed_slice()))
                } else {
                    let n = planes.val.len().max(planes.xz.len());
                    let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                    let vn = planes.val.len().min(n);
                    let xn = planes.xz.len().min(n);
                    buf[..vn].copy_from_slice(&planes.val[..vn]);
                    buf[n..n + xn].copy_from_slice(&planes.xz[..xn]);
                    Ok(Self::Wide4State(buf))
                }
            }
        }
    }
}

impl ValueStorage {
    #[inline(always)]
    const fn wide_nwords(nbits: u32) -> usize {
        let n = (nbits as usize).div_ceil(64);
        if n == 0 { 1 } else { n }
    }

    #[inline(always)]
    fn top_word_mask(nbits: u32) -> u64 {
        let r = nbits % 64;
        if r == 0 {
            u64::MAX
        } else {
            (1u64 << r) - 1
        }
    }

    #[inline]
    fn wide_zeroed(width: u32) -> Self {
        Self::Wide2State(vec![0u64; Self::wide_nwords(width)].into_boxed_slice())
    }

    #[inline]
    fn wide_filled(width: u32, bit: LogicBit) -> Self {
        let n = Self::wide_nwords(width);
        let top_mask = Self::top_word_mask(width);
        match bit {
            LogicBit::Zero => Self::Wide2State(vec![0u64; n].into_boxed_slice()),
            LogicBit::One => {
                let mut val = vec![u64::MAX; n].into_boxed_slice();
                val[n - 1] &= top_mask;
                Self::Wide2State(val)
            }
            LogicBit::X => {
                let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                buf[n..2 * n].fill(u64::MAX);
                buf[2 * n - 1] &= top_mask;
                Self::Wide4State(buf)
            }
            LogicBit::Z => {
                let mut buf = vec![u64::MAX; 2 * n].into_boxed_slice();
                buf[n - 1] &= top_mask;
                buf[2 * n - 1] &= top_mask;
                Self::Wide4State(buf)
            }
        }
    }

    #[inline]
    fn wide_from_val_words(words: &[u64], width: u32) -> Self {
        let n = Self::wide_nwords(width);
        let mut val = vec![0u64; n].into_boxed_slice();
        let copy_n = words.len().min(n);
        val[..copy_n].copy_from_slice(&words[..copy_n]);
        val[n - 1] &= Self::top_word_mask(width);
        Self::Wide2State(val)
    }

    #[inline(always)]
    fn bytes_word(bytes: &[u8], wi: usize) -> u64 {
        let len = bytes.len();
        let end = len.saturating_sub(wi * 8);
        if end == 0 {
            return 0;
        }
        let start = end.saturating_sub(8);
        let chunk = &bytes[start..end];
        if chunk.len() == 8 {
            u64::from_be_bytes([
                chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
            ])
        } else {
            let mut packed = [0u8; 8];
            packed[8 - chunk.len()..].copy_from_slice(chunk);
            u64::from_be_bytes(packed)
        }
    }

    #[inline]
    fn bytes_to_words(bytes: &[u8], width: u32) -> Box<[u64]> {
        let n = Self::wide_nwords(width);
        let mut val = vec![0u64; n].into_boxed_slice();
        for (wi, slot) in val.iter_mut().enumerate() {
            *slot = Self::bytes_word(bytes, wi);
        }
        val[n - 1] &= Self::top_word_mask(width);
        val
    }

    #[inline(always)]
    fn bytes_get_code(bytes: &[u8], i: usize) -> u8 {
        let byte_idx_from_lsb = i / 8;
        if byte_idx_from_lsb >= bytes.len() {
            return 0;
        }
        (bytes[bytes.len() - 1 - byte_idx_from_lsb] >> (i % 8)) & 1
    }

    #[inline(always)]
    fn bytes_get(bytes: &[u8], i: usize) -> LogicBit {
        if Self::bytes_get_code(bytes, i) == 1 {
            LogicBit::One
        } else {
            LogicBit::Zero
        }
    }

    #[inline(always)]
    fn bytes_slice64(bytes: &[u8], nbits: u32, pos: usize, n: usize) -> (u64, u64) {
        let nb = nbits as usize;
        if n == 0 || pos >= nb {
            return (0, 0);
        }
        let n = n.min(64).min(nb - pos);
        let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
        let (wi, off) = (pos / 64, pos % 64);
        let v_lo = Self::bytes_word(bytes, wi) >> off;
        let v_hi = if off > 0 {
            Self::bytes_word(bytes, wi + 1) << (64 - off)
        } else {
            0
        };
        ((v_lo | v_hi) & mask, 0)
    }

    #[inline]
    fn materialize_bytes_to_wide2(&mut self, width: u32) {
        if let Self::Bytes(bytes) = self {
            *self = Self::Wide2State(Self::bytes_to_words(bytes, width));
        }
    }

    #[inline(always)]
    fn wide_planes(&self) -> Option<(&[u64], &[u64])> {
        match self {
            Self::Inline { .. } | Self::Bytes(_) => None,
            Self::Wide2State(val) => Some((val, &[])),
            Self::Wide4State(buf) => Some(buf.split_at(buf.len() / 2)),
        }
    }

    #[inline(always)]
    fn wide_planes_mut(&mut self) -> Option<(&mut [u64], Option<&mut [u64]>)> {
        if let Self::Bytes(bytes) = self {
            let width = (bytes.len() * 8) as u32;
            *self = Self::Wide2State(Self::bytes_to_words(bytes, width));
        }
        match self {
            Self::Inline { .. } | Self::Bytes(_) => None,
            Self::Wide2State(val) => Some((val, None)),
            Self::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at_mut(n);
                Some((val, Some(xz)))
            }
        }
    }

    #[inline]
    fn promote_to_4state(&mut self) {
        match self {
            Self::Wide2State(val) => {
                let n = val.len();
                let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                buf[..n].copy_from_slice(val);
                *self = Self::Wide4State(buf);
            }
            Self::Bytes(bytes) => {
                let width = (bytes.len() * 8) as u32;
                let words = Self::bytes_to_words(bytes, width);
                let n = words.len();
                let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                buf[..n].copy_from_slice(&words);
                *self = Self::Wide4State(buf);
            }
            _ => {}
        }
    }

    #[inline(always)]
    fn wide_get(val: &[u64], xz: &[u64], i: usize) -> LogicBit {
        let w = i / 64;
        let b = i % 64;
        let v = (val[w] >> b) & 1;
        let x = xz.get(w).map_or(0, |&xw| (xw >> b) & 1);
        match (v, x) {
            (0, 0) => LogicBit::Zero,
            (1, 0) => LogicBit::One,
            (0, 1) => LogicBit::X,
            (_, _) => LogicBit::Z,
        }
    }

    #[inline(always)]
    fn wide_set(&mut self, i: usize, bit: LogicBit) {
        let w = i / 64;
        let b = i % 64;
        let v = (bit as u8 & 1) as u64;
        let x = ((bit as u8 >> 1) & 1) as u64;
        if x != 0 && matches!(self, Self::Wide2State(_) | Self::Bytes(_)) {
            self.promote_to_4state();
        }
        if let Some((val, xz)) = self.wide_planes_mut() {
            val[w] = (val[w] & !(1 << b)) | (v << b);
            if let Some(xz) = xz {
                xz[w] = (xz[w] & !(1 << b)) | (x << b);
            }
        }
    }

    #[inline(always)]
    fn wide_extract64(val: &[u64], xz: &[u64], nbits: u32, pos: usize, n: usize) -> (u64, u64) {
        let nb = nbits as usize;
        if n == 0 || pos >= nb {
            return (0, 0);
        }
        let n = n.min(64).min(nb - pos);
        let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
        let (wi, off) = (pos / 64, pos % 64);
        let v_lo = val.get(wi).copied().unwrap_or(0) >> off;
        let v_hi = if off > 0 {
            val.get(wi + 1).copied().unwrap_or(0) << (64 - off)
        } else {
            0
        };
        let rv = (v_lo | v_hi) & mask;
        if xz.is_empty() {
            return (rv, 0);
        }
        let x_lo = xz.get(wi).copied().unwrap_or(0) >> off;
        let x_hi = if off > 0 {
            xz.get(wi + 1).copied().unwrap_or(0) << (64 - off)
        } else {
            0
        };
        (rv, (x_lo | x_hi) & mask)
    }

    #[inline]
    fn wide_splice64(&mut self, nbits: u32, pos: usize, v: u64, x: u64, n: usize) {
        let nb = nbits as usize;
        if n == 0 || pos >= nb {
            return;
        }
        let n = n.min(64).min(nb - pos);
        let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
        let (v, x) = (v & mask, x & mask);
        if x != 0 && matches!(self, Self::Wide2State(_) | Self::Bytes(_)) {
            self.promote_to_4state();
        }
        let (wi, off) = (pos / 64, pos % 64);
        if let Some((val, mut xz)) = self.wide_planes_mut() {
            val[wi] = (val[wi] & !(mask << off)) | (v << off);
            if let Some(xz_slice) = xz.as_deref_mut() {
                xz_slice[wi] = (xz_slice[wi] & !(mask << off)) | (x << off);
            }
            if off + n > 64 {
                let hi_n = off + n - 64;
                let hi_mask = (1u64 << hi_n) - 1;
                let shift = 64 - off;
                val[wi + 1] = (val[wi + 1] & !hi_mask) | (v >> shift);
                if let Some(xz_slice) = xz {
                    xz_slice[wi + 1] = (xz_slice[wi + 1] & !hi_mask) | (x >> shift);
                }
            }
        }
    }
}

/// Two-plane word storage for widths > 64: bit `i` of the value lives in
/// `val[i/64]` bit `i%64`, its x/z flag in `xz` at the same position — the
/// SAME (v, xz) encoding the `Inline` variant uses, extended to N words.
///
/// Replaces `Vec<LogicBit>` (ONE BYTE per bit): heap footprint drops ~4x
/// (c906 holds X/Z in 95% of its 35 M signals, most of them wide during the
/// init storm), `clone` becomes two word memcpys instead of a byte-vector
/// copy, and bitwise/compare ops can run word-parallel instead of per-bit.
/// Per-bit access stays available through `get`/`set`, so every method that
/// walks bits via `Value::get_bit` keeps working unchanged.


/// Mask selecting bit 0 of every byte of a `u64`.
#[cfg(test)]
const LSB_OF_EACH_BYTE: u64 = 0x0101_0101_0101_0101;

/// Scatter the 8 bits of `b` into the low bit of 8 consecutive bytes
/// (little-endian: bit `i` of `b` lands in bit 0 of byte `i`).
///
/// Used to unpack the packed `Inline` 4-state encoding into the one-byte-per-bit
/// `Wide` representation eight bits at a time. `x * 0x0101…` broadcasts the byte
/// to all eight lanes, the `& 0x8040…0201` keeps only bit `i` in lane `i`, and
/// the `+ 0x7f7f…` / `>> 7` pair normalises "lane is nonzero" to 1 without any
/// inter-lane carry (the largest lane value is `0x80 + 0x7f = 0xff`).
#[inline(always)]
#[cfg(test)]
fn scatter_bits_to_bytes(b: u8) -> u64 {
    let lanes = (b as u64).wrapping_mul(LSB_OF_EACH_BYTE) & 0x8040_2010_0804_0201;
    (lanes.wrapping_add(0x7f7f_7f7f_7f7f_7f7f) >> 7) & LSB_OF_EACH_BYTE
}

/// Inverse of `scatter_bits_to_bytes`: gather bit 0 of each of 8 bytes into one
/// byte (byte `i` -> bit `i`).
///
/// The multiplier `0x0102040810204080` is `Σ_{j<8} 2^(56-7j)`, which moves lane
/// `i`'s bit from position `8i` to position `56+i`. No two (lane,
/// multiplier-term) products share an exponent — `8i - 7j = 8i' - 7j'` forces
/// `i-i' = 7k` and `j-j' = 8k`, impossible for distinct indices in `0..8` — so
/// the product is a sum of distinct powers of two and carries cannot corrupt
/// the result. (Note the low byte is `0x80`, not the `0x81` of the superficially
/// similar bit-reversal constant: a `2^0` term would fold lane 7 back onto
/// bit 0.)
#[inline(always)]
#[cfg(test)]
fn gather_byte_lsbs(lanes: u64) -> u8 {
    ((lanes & LSB_OF_EACH_BYTE).wrapping_mul(0x0102_0408_1020_4080) >> 56) as u8
}

#[inline(never)]
fn storage_eq_slow(a: &ValueStorage, b: &ValueStorage) -> bool {
    match (a, b) {
        (ValueStorage::Bytes(ab), ValueStorage::Bytes(bb)) => Arc::ptr_eq(ab, bb) || ab == bb,
        (ValueStorage::Bytes(ab), other) | (other, ValueStorage::Bytes(ab)) => {
            let Some((ov, ox)) = other.wide_planes() else {
                return false;
            };
            let nw = ValueStorage::wide_nwords((ab.len() * 8) as u32);
            ov.len() == nw
                && ox.iter().all(|&w| w == 0)
                && (0..nw).all(|wi| ValueStorage::bytes_word(ab, wi) == ov[wi])
        }
        _ => match (a.wide_planes(), b.wide_planes()) {
            (Some((av, ax)), Some((bv, bx))) => {
                if av != bv {
                    return false;
                }
                match (ax.is_empty(), bx.is_empty()) {
                    (true, true) => true,
                    (false, false) => ax == bx,
                    (true, false) => bx.iter().all(|&w| w == 0),
                    (false, true) => ax.iter().all(|&w| w == 0),
                }
            }
            _ => false,
        },
    }
}

impl PartialEq for ValueStorage {
    /// Same result as the previous `#[derive(PartialEq)]` (Inline compares its
    /// two words, Wide compares its bits, mixed variants are never equal); only
    /// the Wide arm delegates to the two packed planes.
    ///
    /// The two-word arm is the one `signal_table[id] != val` runs on every
    /// signal write, so it stays in the caller; the `Wide` word-at-a-time
    /// comparison is an out-of-line tail rather than a loop LLVM has to price
    /// into every inlining decision about `Value::eq`.
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if let (
            ValueStorage::Inline {
                val_bits: av,
                xz_bits: ax,
            },
            ValueStorage::Inline {
                val_bits: bv,
                xz_bits: bx,
            },
        ) = (self, other)
        {
            return av == bv && ax == bx;
        }
        storage_eq_slow(self, other)
    }
}

/// An arbitrary-width 4-state logic value.
/// `repr(C)`: `storage` is at offset 0 (see `ValueStorage`), the whole value
/// is 32 bytes; `Value::INLINE_VAL_OFFSET` / `INLINE_XZ_OFFSET` name the
/// plane offsets for native readers (`native-layout` feature).
#[cfg_attr(feature = "native-layout", repr(C))]
#[derive(Debug, Clone, Eq, Hash, Deserialize)]
pub struct Value {
    storage: ValueStorage,
    pub width: u32,
    pub is_signed: bool,
    /// When true, the inline val_bits hold f64 bits (IEEE 754).
    pub is_real: bool,
    /// §5.7.1 unbased-unsized literal (`'0`/`'1`/`'x`/`'z`): a 1-bit value
    /// that REPLICATES its bit to the width of whatever context consumes it.
    /// Binary ops normalize a fill operand to the other side's width
    /// (`fill_pair`), and `resize`/`resize_for_assign` replicate instead of
    /// zero/sign-extending. Cleared on every resize, so stored signal values
    /// never carry it. Serde default keeps older artifacts readable.
    #[serde(default)]
    pub is_fill: bool,
}

impl Serialize for Value {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let storage = match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => ValueStorageSer::Inline {
                val_bits: *val_bits,
                xz_bits: *xz_bits,
            },
            ValueStorage::Wide2State(val) => ValueStorageSer::Wide(WidePlanesSer {
                val: ValPlaneSer::Words(val),
                xz: XzPlaneSer::Zeros(val.len()),
                nbits: self.width,
            }),
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at(n);
                ValueStorageSer::Wide(WidePlanesSer {
                    val: ValPlaneSer::Words(val),
                    xz: XzPlaneSer::Words(xz),
                    nbits: self.width,
                })
            }
            ValueStorage::Bytes(bytes) => ValueStorageSer::Wide(WidePlanesSer {
                val: ValPlaneSer::Bytes(bytes),
                xz: XzPlaneSer::Zeros(ValueStorage::wide_nwords(self.width)),
                nbits: self.width,
            }),
        };
        ValueSer {
            storage,
            width: self.width,
            is_signed: self.is_signed,
            is_real: self.is_real,
            is_fill: self.is_fill,
        }
        .serialize(serializer)
    }
}

impl PartialEq for Value {
    /// Identical result to the previous `#[derive(PartialEq)]` — `&&` over the
    /// same field comparisons — but the scalar header (`width` and the three
    /// flags) is tested BEFORE the bit storage, so a width/flag mismatch never
    /// walks a `Wide` bit vector. `signal_table[id] != val` change detection in
    /// the VM runs this on every signal write.
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.width == other.width
            && self.is_signed == other.is_signed
            && self.is_real == other.is_real
            && self.is_fill == other.is_fill
            && self.storage == other.storage
    }
}

/// Build Wide storage with every bit set to `bit` (top clamped by width).
fn wide_filled_bits(width: u32, bit: LogicBit) -> ValueStorage {
    ValueStorage::wide_filled(width, bit)
}

impl Value {
    /// Byte offsets of the inline planes inside a `Value` (see the `repr`
    /// notes on the type). `inline_layout_ok` verifies them at run time.
    pub const INLINE_TAG_OFFSET: usize = 0;
    pub const INLINE_VAL_OFFSET: usize = 8;
    pub const INLINE_XZ_OFFSET: usize = 16;

    /// True when a native reader can rely on the documented layout: size 32,
    /// `Inline` tag byte 0 at offset 0, planes at 8 and 16, non-zero tag for
    /// wide storage.
    pub fn inline_layout_ok() -> bool {
        if std::mem::size_of::<Value>() != 32 {
            return false;
        }
        let v = Value::from_inline(0x1234_5678_9abc_def0, 0x0f0f_0f0f_f0f0_f0f0, 64);
        let p = &v as *const Value as *const u8;
        let tag = unsafe { *p.add(Self::INLINE_TAG_OFFSET) };
        let val = unsafe { std::ptr::read_unaligned(p.add(Self::INLINE_VAL_OFFSET) as *const u64) };
        let xz = unsafe { std::ptr::read_unaligned(p.add(Self::INLINE_XZ_OFFSET) as *const u64) };
        let w = Value::new(100);
        let wtag = unsafe { *(&w as *const Value as *const u8) };
        let w2 = Value::zero(100);
        let w2tag = unsafe { *(&w2 as *const Value as *const u8) };
        let b = Value::from_bytes(&[b'A'; 16]);
        let btag = unsafe { *(&b as *const Value as *const u8) };
        tag == 0
            && val == 0x1234_5678_9abc_def0
            && xz == 0x0f0f_0f0f_f0f0_f0f0
            && wtag != 0
            && w2tag != 0
            && btag != 0
    }
}

impl Value {
    /// The value an UNSIZED DECIMAL literal would read as if it were sized at
    /// exactly 32 signed bits: `Some(wrapped)` when that changes it, `None`
    /// when the literal is unaffected.
    ///
    /// `3000000000` comes back as `Some(-1294967296)`; `4294967297` as
    /// `Some(1)`. Anything below 2^31 fits and returns `None`, as does a sized
    /// literal (`64'd3000000000`) or a based one (`'hffffffff`), which §5.7.1
    /// makes unsigned.
    ///
    /// Literals are not evaluated that way: §5.7.1 gives an unsized number
    /// that needs more than 32 bits the width it needs, sign bit included
    /// (`unsized_integer_width`). This only tells what a 32-bit reading
    /// would have lost.
    pub fn unsized_decimal_wrap(size: Option<u32>, radix: u32, value: &str) -> Option<i32> {
        if size.is_some() || radix != 10 {
            return None;
        }
        let magnitude = if value.contains('_') {
            value.replace('_', "").parse::<u128>().ok()?
        } else {
            value.parse::<u128>().ok()?
        };
        if magnitude < (1u128 << 31) {
            return None;
        }
        Some(magnitude as u32 as i32)
    }

    /// §5.7.1 — natural width of an UNSIZED based literal (`'h1234…`).
    ///
    /// An unsized number is at least 32 bits, but its size must never DROP digits
    /// the source actually wrote: `'h123456789ABCDEF0` carries 64 bits of value and
    /// parsing it at a flat 32 silently kept only the low half. Returns
    /// `max(32, bits implied by the digit string)`; the usual context resize then
    /// widens or truncates from there. Small literals are unaffected (their natural
    /// width is under 32), so this only ever widens a constant that would have lost
    /// data.
    pub fn unsized_literal_width(value: &str, radix: u32) -> u32 {
        Self::unsized_integer_width(value, radix, false)
    }

    /// IEEE 1800-2023 §5.7.1: "An unsized number that requires more than 32
    /// bits shall have at least the minimum width needed to properly
    /// represent the value, including a sign bit if the number is signed."
    /// A signed decimal (`2000000000000`, `'sd3000000000`) is its magnitude's
    /// bits plus a sign bit, at least 32: `2147483647` is 32 bits,
    /// `2147483648` 33 and `2000000000000` 42. An unsigned decimal (`'d…`)
    /// and a based number keep the width of their digits, as
    /// `unsized_literal_width` describes.
    pub fn unsized_integer_width(value: &str, radix: u32, signed: bool) -> u32 {
        // ONE byte pass where `chars().filter(..).count()` decoded UTF-8. A
        // UTF-8 continuation byte (`0b10xxxxxx`) is never the start of a
        // character and `_` is ASCII, so counting non-continuation bytes that
        // are not `_` is exactly the original character count — for non-ASCII
        // input too. This runs once per number literal.
        let digits = value
            .as_bytes()
            .iter()
            .filter(|&&b| b & 0xC0 != 0x80 && b != b'_')
            .count() as u32;
        let natural = match radix {
            2 => digits,
            8 => digits.saturating_mul(3),
            16 => digits.saturating_mul(4),
            // Nine decimal digits stay below 2^31: 32 bits, sign bit and all,
            // without parsing (this runs per literal operand evaluation).
            _ if digits <= 9 => 32,
            // Decimal: use the magnitude when it fits, else a safe upper bound
            // (log2(10) < 3.33, so 4 bits per digit never under-counts).
            _ => {
                // `parse` the borrowed string directly when there is no `_` to
                // strip, which is the overwhelmingly common case; only a
                // separator-bearing literal still pays for a scratch `String`.
                let parsed = if value.len() == digits as usize {
                    value.parse::<u128>()
                } else {
                    let cleaned: String = value.chars().filter(|c| *c != '_').collect();
                    cleaned.parse::<u128>()
                };
                match parsed {
                    Ok(v) => (128 - v.leading_zeros()).max(1) + u32::from(signed),
                    Err(_) => digits.saturating_mul(4),
                }
            }
        };
        natural.max(32)
    }

    /// §5.7.1 — an UNSIZED based literal whose digits are uniformly x (or
    /// uniformly z/?) extends with that digit "to the size of the expression",
    /// exactly like an unbased-unsized fill: `u64 = 'bx` must be 64 x bits,
    /// not 32 x bits zero-extended. Returns the fill char when the digit
    /// string qualifies, so the literal evaluators can mark the (32-bit)
    /// value `is_fill`. A MIXED leading-x/z literal (`'bx1`) stays a plain
    /// 32-bit value — extension past 32 bits is not attempted for it.
    pub fn unsized_xz_fill_char(value: &str) -> Option<char> {
        let mut fill: Option<char> = None;
        for c in value.chars() {
            let f = match c {
                '_' => continue,
                'x' | 'X' => 'x',
                'z' | 'Z' | '?' => 'z',
                _ => return None,
            };
            match fill {
                None => fill = Some(f),
                Some(prev) if prev != f => return None,
                _ => {}
            }
        }
        fill
    }

    /// Bit mask for the valid bits of an inline value.
    #[inline(always)]
    fn mask(width: u32) -> u64 {
        if width >= 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        }
    }

    /// Absolute storage limit in bits. The default declaration limit is lower
    /// and can be raised for large packed behavioural memories.
    pub const MAX_WIDTH: u32 = 1 << 27;

    /// Clamp an absurd (underflowed) width to `MAX_WIDTH`, warning once.
    ///
    /// The warning machinery (atomic + `eprintln!`) lives in an out-of-line
    /// `#[cold]` helper: `cap_width` is on the constructor path of every
    /// `Value::new`/`zero`/`from_u64`, all of which are inlined across the
    /// crate boundary into the VM loop, and the formatting code inlined there
    /// otherwise bloats those call sites for a branch that never fires.
    #[inline(always)]
    fn cap_width(width: u32) -> u32 {
        if width > Self::MAX_WIDTH {
            Self::cap_width_cold(width)
        } else {
            width
        }
    }

    #[cold]
    #[inline(never)]
    fn cap_width_cold(width: u32) -> u32 {
        use std::sync::atomic::{AtomicBool, Ordering};
        static WARNED: AtomicBool = AtomicBool::new(false);
        if !WARNED.swap(true, Ordering::Relaxed) {
            eprintln!(
                "[xezim][warning] value width {} exceeds cap {}; clamping \
                       — likely a parameter underflow (`[N-1:0]` with N=0)",
                width,
                Self::MAX_WIDTH
            );
        }
        Self::MAX_WIDTH
    }

    /// §5.7.1: an unbased-unsized literal — 1-bit, replicating into any
    /// consuming context (see `is_fill`).
    pub fn fill_of(c: char) -> Self {
        let mut v = match c {
            '0' => Value::zero(1),
            '1' => Value::from_u64(1, 1),
            'z' | 'Z' => Value::all_z(1),
            _ => Value::new(1), // x
        };
        v.is_fill = true;
        v
    }

    /// Replicate this fill value's bit to `width` (flag cleared).
    #[cold]
    #[inline(never)]
    fn fill_at(&self, width: u32) -> Value {
        let width = Self::cap_width(width.max(1));
        let bit = self.get_bit(0);
        if width <= 64 {
            let m = Self::mask(width);
            let (v, x) = match bit {
                LogicBit::Zero => (0, 0),
                LogicBit::One => (m, 0),
                LogicBit::X => (0, m),
                LogicBit::Z => (m, m),
            };
            Value {
                storage: ValueStorage::Inline {
                    val_bits: v,
                    xz_bits: x,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Value {
                storage: wide_filled_bits(width, bit),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Normalize a binary op's operands when either is a §5.7.1 fill value:
    /// the fill side widens (by bit replication) to the other side's integral
    /// width, or keeps its self-determined 1-bit width for a real operand.
    /// Returns None on the hot path (no fill involved).
    ///
    /// Every binary operator starts with this, so the hot path must be nothing
    /// but two flag loads and a branch. The widening itself (two `Value`
    /// clones plus `fill_at`) is out of line and `#[cold]` so it does not get
    /// inlined into `add`/`bitwise_and`/`is_equal`/… and push them past the
    /// cross-crate inlining threshold.
    #[inline(always)]
    fn fill_pair(&self, other: &Value) -> Option<(Value, Value)> {
        if self.is_fill || other.is_fill {
            Some(self.fill_pair_cold(other, true))
        } else {
            None
        }
    }

    /// Keep the existing case-matching path (§12.5) separate from numeric
    /// comparison normalization.
    #[inline(always)]
    fn case_fill_pair(&self, other: &Value) -> Option<(Value, Value)> {
        if self.is_fill || other.is_fill {
            Some(self.fill_pair_cold(other, false))
        } else {
            None
        }
    }

    #[cold]
    #[inline(never)]
    fn fill_pair_cold(&self, other: &Value, real_context: bool) -> (Value, Value) {
        // §5.7.1, §11.8.2: a non-real operand is self-determined before
        // conversion to real. A real's storage width is not a fill context.
        let w = if real_context && (self.is_real || other.is_real) {
            1
        } else {
            self.width.max(other.width).max(1)
        };
        let a = if self.is_fill {
            self.fill_at(w)
        } else {
            self.clone()
        };
        let b = if other.is_fill {
            other.fill_at(w)
        } else {
            other.clone()
        };
        (a, b)
    }

    /// `#[inline]`: `xezim` builds with `lto = false`, so an unannotated
    /// `pub fn` in this crate is a real cross-crate call. `Value::new(1)` (a
    /// 1-bit X) is the X-propagation result of nearly every operator, so it
    /// must collapse to two immediate stores at the call site.
    #[inline]
    pub fn new(width: u32) -> Self {
        let width = Self::cap_width(width);
        if width <= 64 {
            // All X: xz_bits = all 1s for width bits, val_bits = 0
            Self {
                storage: ValueStorage::Inline {
                    val_bits: 0,
                    xz_bits: Self::mask(width),
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_filled(width, LogicBit::X),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    #[inline]
    pub fn zero(width: u32) -> Self {
        let width = Self::cap_width(width);
        if width <= 64 {
            Self {
                storage: ValueStorage::Inline {
                    val_bits: 0,
                    xz_bits: 0,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_zeroed(width),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    #[inline]
    pub fn from_u64(val: u64, width: u32) -> Self {
        let width = Self::cap_width(width);
        if width <= 64 {
            let mask = Self::mask(width);
            Self {
                storage: ValueStorage::Inline {
                    val_bits: val & mask,
                    xz_bits: 0,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_from_val_words(&[val], width),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Construct a Value from a u128, populating up to 128 bits at the given width.
    /// Bits beyond 128 are zero-filled.
    #[inline]
    pub fn from_u128(val: u128, width: u32) -> Self {
        let width = Self::cap_width(width);
        if width <= 64 {
            let mask = Self::mask(width);
            Self {
                storage: ValueStorage::Inline {
                    val_bits: (val as u64) & mask,
                    xz_bits: 0,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_from_val_words(
                    &[val as u64, (val >> 64) as u64],
                    width,
                ),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Extract value as u128. Returns low 128 bits, treating X/Z as 0.
    #[inline]
    pub fn to_u128(&self) -> u128 {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => (*val_bits & !*xz_bits) as u128,
            ValueStorage::Wide2State(val) => {
                let w0 = val.first().copied().unwrap_or(0);
                let w1 = val.get(1).copied().unwrap_or(0);
                (w0 as u128) | ((w1 as u128) << 64)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let w0 = val.first().copied().unwrap_or(0) & !xz.first().copied().unwrap_or(0);
                let w1 = val.get(1).copied().unwrap_or(0) & !xz.get(1).copied().unwrap_or(0);
                (w0 as u128) | ((w1 as u128) << 64)
            }
            ValueStorage::Bytes(bytes) => {
                let w0 = ValueStorage::bytes_word(bytes, 0);
                let w1 = ValueStorage::bytes_word(bytes, 1);
                (w0 as u128) | ((w1 as u128) << 64)
            }
        }
    }

    /// Create a Value from pre-computed inline bits (for cached number literals).
    #[inline]
    pub fn from_inline(val_bits: u64, xz_bits: u64, width: u32) -> Self {
        Self {
            storage: ValueStorage::Inline { val_bits, xz_bits },
            width,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Create a Value holding an f64 (stored as its IEEE 754 bit pattern in a 64-bit inline).
    pub fn from_f64(f: f64) -> Self {
        Self {
            storage: ValueStorage::Inline {
                val_bits: f.to_bits(),
                xz_bits: 0,
            },
            width: 64,
            is_signed: false,
            is_real: true,
            is_fill: false,
        }
    }

    /// Build a packed string `Value` from an SV string literal (the source
    /// text between double quotes, macros already expanded). Per §6.16 an
    /// empty literal `""` is a single NUL byte, width 8 (`Value::zero(8)`),
    /// not a zero-width value. Non-empty literals map to bytes via
    /// `from_string` (issue #2029 #2).
    pub fn from_sv_string_literal(s: &str) -> Self {
        if s.is_empty() {
            Value::zero(8)
        } else {
            Value::from_string(s)
        }
    }

    pub fn from_string(s: &str) -> Self {
        // A SystemVerilog string is a BYTE string. ASCII maps 1:1; any char
        // above 0x7F is taken as its Latin-1 byte (one byte per char, the
        // inverse of `to_sv_string`) so raw-byte content — §21.2.1.4
        // unformatted `%u`/`%z` dumps — round-trips instead of expanding
        // into multi-byte UTF-8.
        let latin1: Vec<u8>;
        let bytes: &[u8] = if s.is_ascii() {
            s.as_bytes()
        } else {
            latin1 = s.chars().map(|c| (c as u32) as u8).collect();
            &latin1
        };
        Self::from_bytes(bytes)
    }

    /// Construct a packed SystemVerilog string `Value` directly from raw
    /// bytes (big-endian, MSB = byte 0). An empty slice returns `Value::zero(0)`
    /// with zero heap allocations.
    pub fn from_bytes(bytes: &[u8]) -> Self {
        let width = (bytes.len() * 8) as u32;
        if width <= 64 {
            let mut val_bits = 0u64;
            for (i, &b) in bytes.iter().rev().enumerate() {
                val_bits |= (b as u64) << (i * 8);
            }
            Self {
                storage: ValueStorage::Inline {
                    val_bits,
                    xz_bits: 0,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            // §6.16: the rightmost byte occupies the least-significant bits.
            // Retain the big-endian byte slice under `Arc<[u8]>` for O(1)
            // clones and zero-copy byte reads in string operations.
            Self {
                storage: ValueStorage::Bytes(Arc::from(bytes)),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Construct a `string` `Value` from `bytes` with all `\0` bytes removed
    /// (§6.16). Allocates only when `bytes` actually contains a NUL byte.
    pub fn from_bytes_strip_nul(bytes: &[u8]) -> Self {
        if !bytes.contains(&0) {
            return Self::from_bytes(bytes);
        }
        let stripped: Vec<u8> = bytes.iter().copied().filter(|&b| b != 0).collect();
        Self::from_bytes(&stripped)
    }

    /// Extract f64 from a real-typed value.
    pub fn to_f64(&self) -> f64 {
        if self.is_real {
            match &self.storage {
                ValueStorage::Inline { val_bits, .. } => f64::from_bits(*val_bits),
                _ => 0.0,
            }
        } else if let ValueStorage::Bytes(bytes) = &self.storage {
            let val = ValueStorage::bytes_to_words(bytes, self.width);
            Self::wide_to_f64(&val, &[], self.width, self.is_signed)
        } else if let Some((val, xz)) = self.storage.wide_planes() {
            Self::wide_to_f64(val, xz, self.width, self.is_signed)
        } else {
            if self.is_signed {
                self.to_i64().unwrap_or(0) as f64
            } else {
                self.to_u64().unwrap_or(0) as f64
            }
        }
    }

    /// §20.5: convert the whole integral operand to real. Real operands
    /// first round to an integer value, including a positive zero.
    pub fn itor(&self) -> Value {
        let value = self.to_f64();
        let integral = if self.is_real { value.round() } else { value };
        Value::from_f64(if integral == 0.0 { 0.0 } else { integral })
    }

    #[inline]
    fn words_mag_to_f64(words: &[u64], negative: bool) -> f64 {
        let Some(hi) = words.iter().rposition(|&w| w != 0) else {
            return 0.0;
        };
        let msb = hi * 64 + 63 - words[hi].leading_zeros() as usize;
        let magnitude = if msb < 64 {
            words[0] as f64
        } else {
            let low = msb - 63;
            let wi = low / 64;
            let off = low % 64;
            let mut top = if off == 0 {
                words[wi]
            } else {
                (words[wi] >> off) | (words[wi + 1] << (64 - off))
            };
            let sticky = words[..wi].iter().any(|&w| w != 0)
                || (off != 0 && (words[wi] & ((1u64 << off) - 1)) != 0);
            if sticky {
                top |= 1;
            }
            top as f64 * 2f64.powi(low as i32)
        };
        if negative { -magnitude } else { magnitude }
    }

    /// §6.12.2: an integral value wider than 64 bits converted to real,
    /// rounded to nearest; x and z bits read as 0. The top 64 significant
    /// bits with a sticky bit for the rest round exactly as the whole value.
    fn wide_to_f64(val: &[u64], xz: &[u64], width: u32, signed: bool) -> f64 {
        let w = width as usize;
        if w == 0 {
            return 0.0;
        }
        let nw = ValueStorage::wide_nwords(width);
        let top_mask = ValueStorage::top_word_mask(width);
        let word_at = |i: usize| -> u64 {
            let v = val.get(i).copied().unwrap_or(0);
            let x = xz.get(i).copied().unwrap_or(0);
            let m = if i + 1 == nw { top_mask } else { u64::MAX };
            (v & !x) & m
        };
        let negative = signed && ((word_at((w - 1) / 64) >> ((w - 1) % 64)) & 1 == 1);
        if !negative && xz.is_empty() && val.len() >= nw && (w.is_multiple_of(64) || val[nw - 1] <= top_mask) {
            return Self::words_mag_to_f64(&val[..nw], false);
        }
        let mut stack = [0u64; 8];
        let mut heap = Vec::new();
        let words: &mut [u64] = if nw <= stack.len() {
            &mut stack[..nw]
        } else {
            heap.resize(nw, 0);
            &mut heap[..]
        };
        for (i, slot) in words.iter_mut().enumerate() {
            *slot = word_at(i);
        }
        if negative {
            let mut carry = 1u64;
            for wd in words.iter_mut() {
                let (sum, c) = (!*wd).overflowing_add(carry);
                *wd = sum;
                carry = c as u64;
            }
            if w % 64 != 0 {
                words[nw - 1] &= top_mask;
            }
        }
        Self::words_mag_to_f64(words, negative)
    }

    /// Extract inline bits for caching. Returns None for Wide values.
    #[inline]
    pub fn inline_bits(&self) -> Option<(u64, u64)> {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => Some((*val_bits, *xz_bits)),
            _ => None,
        }
    }

    /// Overwrite inline storage in place.
    #[inline]
    pub fn set_inline_bits(&mut self, val_bits: u64, xz_bits: u64) -> bool {
        match &mut self.storage {
            ValueStorage::Inline {
                val_bits: v,
                xz_bits: x,
            } => {
                *v = val_bits;
                *x = xz_bits;
                true
            }
            _ => false,
        }
    }

    /// Hot-path; called by `check_edge_id` per edge signal per settle
    /// iteration (millions of times on c910-scale runs). Marked
    /// `#[inline(always)]` so the Inline arm collapses to a direct
    /// (u64,u64) load with no enum match in the caller's frame.
    #[inline(always)]
    /// Both planes when storage is `Inline`, else None — the cheap
    /// discriminant check fast paths need without exposing the storage enum.
    pub fn inline_planes(&self) -> Option<(u64, u64)> {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => Some((*val_bits, *xz_bits)),
            ValueStorage::Wide2State(_) | ValueStorage::Wide4State(_) | ValueStorage::Bytes(_) => {
                None
            }
        }
    }

    /// Overwrite both planes in place. Caller guarantees the storage is
    /// already `Inline` and the bits are masked to `self.width`.
    #[inline]
    pub fn set_inline_planes(&mut self, v: u64, x: u64) {
        self.storage = ValueStorage::Inline {
            val_bits: v,
            xz_bits: x,
        };
    }

    pub fn raw_bits(&self) -> (u64, u64) {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => (*val_bits, *xz_bits),
            ValueStorage::Wide2State(val) => (val.first().copied().unwrap_or(0), 0),
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                (
                    buf[..n].first().copied().unwrap_or(0),
                    buf[n..].first().copied().unwrap_or(0),
                )
            }
            ValueStorage::Bytes(bytes) => (ValueStorage::bytes_word(bytes, 0), 0),
        }
    }

    /// The low 128 bits of both planes, masked to `width` (bits at or
    /// above the width read zero).
    #[inline]
    pub fn bits128(&self) -> (u128, u128) {
        let w = self.width.min(128);
        let mask: u128 = if w >= 128 {
            u128::MAX
        } else {
            (1u128 << w) - 1
        };
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                ((*val_bits as u128) & mask, (*xz_bits as u128) & mask)
            }
            ValueStorage::Wide2State(val) => {
                let w0 = val.first().copied().unwrap_or(0) as u128;
                let w1 = val.get(1).copied().unwrap_or(0) as u128;
                ((w0 | (w1 << 64)) & mask, 0)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let word = |p: &[u64], i: usize| p.get(i).copied().unwrap_or(0) as u128;
                (
                    (word(val, 0) | (word(val, 1) << 64)) & mask,
                    (word(xz, 0) | (word(xz, 1) << 64)) & mask,
                )
            }
            ValueStorage::Bytes(bytes) => {
                let w0 = ValueStorage::bytes_word(bytes, 0) as u128;
                let w1 = ValueStorage::bytes_word(bytes, 1) as u128;
                ((w0 | (w1 << 64)) & mask, 0)
            }
        }
    }

    /// Replace this value with `nbits` copies of one bit (`v`/`x` are the
    /// bit's planes, 0 or 1), REUSING the existing wide allocation when it
    /// already has the right word count. `{N{sel}}` masks over wide buses
    /// are the RTL idiom this serves: a c906 CoreMark iteration replicates
    /// a single bit 6.6 million times for 1.48 billion copies in total, and
    /// the per-copy splice was the last wide-value hot spot.
    pub fn assign_replicated_bit(&mut self, v: u64, x: u64, nbits: u32) {
        let (vw, xw) = (0u64.wrapping_sub(v & 1), 0u64.wrapping_sub(x & 1));
        if nbits <= 64 {
            let m = Self::mask(nbits);
            self.storage = ValueStorage::Inline {
                val_bits: vw & m,
                xz_bits: xw & m,
            };
        } else {
            let n = ValueStorage::wide_nwords(nbits);
            let top = ValueStorage::top_word_mask(nbits);
            if xw == 0 {
                match &mut self.storage {
                    ValueStorage::Wide2State(val) if val.len() == n => {
                        val.fill(vw);
                        val[n - 1] &= top;
                    }
                    ValueStorage::Wide4State(buf) if buf.len() == 2 * n => {
                        let (val, xz) = buf.split_at_mut(n);
                        val.fill(vw);
                        val[n - 1] &= top;
                        xz.fill(0);
                    }
                    storage => {
                        let mut val = vec![vw; n].into_boxed_slice();
                        val[n - 1] &= top;
                        *storage = ValueStorage::Wide2State(val);
                    }
                }
            } else {
                match &mut self.storage {
                    ValueStorage::Wide4State(buf) if buf.len() == 2 * n => {
                        let (val, xz) = buf.split_at_mut(n);
                        val.fill(vw);
                        val[n - 1] &= top;
                        xz.fill(xw);
                        xz[n - 1] &= top;
                    }
                    storage => {
                        let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                        buf[..n].fill(vw);
                        buf[n - 1] &= top;
                        buf[n..].fill(xw);
                        buf[2 * n - 1] &= top;
                        *storage = ValueStorage::Wide4State(buf);
                    }
                }
            }
        }
        self.width = nbits;
        self.is_signed = false;
        self.is_real = false;
        self.is_fill = false;
    }

    #[inline(always)]
    fn repeated_word(bits: u64, width: u32) -> Option<u64> {
        match width {
            1 => Some(0u64.wrapping_sub(bits & 1)),
            2 => Some((bits & 0x3).wrapping_mul(0x5555_5555_5555_5555)),
            4 => Some((bits & 0xf).wrapping_mul(0x1111_1111_1111_1111)),
            8 => Some((bits & 0xff).wrapping_mul(0x0101_0101_0101_0101)),
            16 => Some((bits & 0xffff).wrapping_mul(0x0001_0001_0001_0001)),
            32 => Some((bits & 0xffff_ffff).wrapping_mul(0x0000_0001_0000_0001)),
            64 => Some(bits),
            _ => None,
        }
    }

    /// `{n{self}}`: `n` copies of this value, MSB-first like `concat_refs`.
    /// A one-bit source is a fill; a source of at most 64 bits is laid down
    /// a word at a time from its period; anything wider takes the general
    /// concatenation.
    pub fn replicate(&self, n: usize) -> Value {
        let total = (self.width as u64).saturating_mul(n as u64);
        let total = if total > u32::MAX as u64 {
            u32::MAX
        } else {
            total as u32
        };
        let total = Self::cap_width(total);
        if n == 0 || self.width == 0 || total == 0 {
            return Value::zero(0);
        }
        if self.is_fill || self.is_real || self.width > 64 {
            return Value::concat_refs(std::iter::repeat_n(self, n));
        }
        if self.width == 1 {
            let (v, x) = self.raw_bits();
            let mut out = Value::zero(0);
            out.assign_replicated_bit(v, x, total);
            return out;
        }
        let w = self.width as usize;
        let (sv, sx) = self.raw_bits();
        let m = Self::mask(self.width);
        let (sv, sx) = (sv & m, sx & m);
        let fill_word = |src: u64, wi: usize| -> u64 {
            let base = wi * 64;
            let end = (base + 64).min(total as usize);
            let mut k = base / w;
            let mut out = 0u64;
            while k * w < end {
                let pos = k * w;
                if pos >= base {
                    out |= src << (pos - base);
                } else {
                    out |= src >> (base - pos);
                }
                k += 1;
            }
            out
        };
        if total <= 64 {
            let tm = Self::mask(total);
            let val0 = Self::repeated_word(sv, self.width).unwrap_or_else(|| fill_word(sv, 0));
            let xz0 = Self::repeated_word(sx, self.width).unwrap_or_else(|| fill_word(sx, 0));
            return Value {
                storage: ValueStorage::Inline {
                    val_bits: val0 & tm,
                    xz_bits: xz0 & tm,
                },
                width: total,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }
        let nw = ValueStorage::wide_nwords(total);
        let top = ValueStorage::top_word_mask(total);
        let fill_plane = |src: u64, dst: &mut [u64]| {
            if let Some(word) = Self::repeated_word(src, self.width) {
                dst.fill(word);
            } else {
                for (wi, d) in dst.iter_mut().enumerate() {
                    *d = fill_word(src, wi);
                }
            }
            dst[nw - 1] &= top;
        };
        let storage = if sx == 0 {
            let mut val = vec![0u64; nw].into_boxed_slice();
            fill_plane(sv, &mut val);
            ValueStorage::Wide2State(val)
        } else {
            let mut buf = vec![0u64; 2 * nw].into_boxed_slice();
            let (val, xz) = buf.split_at_mut(nw);
            fill_plane(sv, val);
            fill_plane(sx, xz);
            ValueStorage::Wide4State(buf)
        };
        Value {
            storage,
            width: total,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Replace this value with a 65..=128-bit two-plane value given as
    /// 128-bit words, REUSING the existing wide allocation when this value
    /// already holds exactly two words. A bytecode register that receives
    /// the same-shaped wide concatenation every evaluation then never
    /// reallocates. Flags reset as for a freshly built concatenation.
    #[inline]
    pub fn assign_wide128(&mut self, v: u128, x: u128, nbits: u32) {
        debug_assert!(nbits > 64 && nbits <= 128);
        let (v0, v1, x0, x1) = (v as u64, (v >> 64) as u64, x as u64, (x >> 64) as u64);
        if (x0 | x1) == 0 {
            match &mut self.storage {
                ValueStorage::Wide2State(p) if p.len() == 2 => {
                    p[0] = v0;
                    p[1] = v1;
                }
                ValueStorage::Wide4State(p) if p.len() == 4 => {
                    p[0] = v0;
                    p[1] = v1;
                    p[2] = 0;
                    p[3] = 0;
                }
                storage => {
                    *storage = ValueStorage::Wide2State(Box::new([v0, v1]));
                }
            }
        } else {
            match &mut self.storage {
                ValueStorage::Wide4State(p) if p.len() == 4 => {
                    p[0] = v0;
                    p[1] = v1;
                    p[2] = x0;
                    p[3] = x1;
                }
                storage => {
                    *storage = ValueStorage::Wide4State(Box::new([v0, v1, x0, x1]));
                }
            }
        }
        self.width = nbits;
        self.is_signed = false;
        self.is_real = false;
        self.is_fill = false;
    }

    /// Access the bits field (compatibility layer for existing code).
    /// Returns a temporary Vec for wide values, or constructs from inline.
    pub fn get_bits(&self) -> BitsRef<'_> {
        BitsRef { value: self }
    }

    #[inline(always)]
    /// (value, xz) bits of the ≤64-bit slice `[lo +: w]`, SWAR-chunked over
    /// the repr(u8) Wide layout (val bit = code bit0, xz bit = code bit1).
    /// Out-of-range positions read 0/0 — callers bound `lo..lo+w` themselves
    /// or treat the zeros as their existing get_bit loop did.
    pub fn slice_bits_swar(&self, lo: usize, w: usize) -> (u64, u64) {
        let w = w.min(64);
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if w == 0 || lo >= 64 {
                    return (0, 0);
                }
                let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                ((val_bits >> lo) & mask, (xz_bits >> lo) & mask)
            }
            ValueStorage::Wide2State(val) => {
                ValueStorage::wide_extract64(val, &[], self.width, lo, w)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                ValueStorage::wide_extract64(val, xz, self.width, lo, w)
            }
            ValueStorage::Bytes(bytes) => ValueStorage::bytes_slice64(bytes, self.width, lo, w),
        }
    }

    /// Two-state word extraction for widths ≤ 128 (P5 wide islands):
    /// fills `v` with the value bits and returns true iff the value is
    /// X/Z-free (and representable: not fill, not real). The word layout is
    /// little-endian: v[0] = bits 63..0, v[1] = bits 127..64.
    pub fn words128_if_clean(&self, v: &mut [u64; 2]) -> bool {
        if self.is_fill || self.is_real || self.width > 128 {
            return false;
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if *xz_bits != 0 {
                    return false;
                }
                v[0] = *val_bits;
                v[1] = 0;
                true
            }
            ValueStorage::Wide2State(val) => {
                v[0] = val.first().copied().unwrap_or(0);
                v[1] = val.get(1).copied().unwrap_or(0);
                true
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                if xz.iter().any(|&w| w != 0) {
                    return false;
                }
                v[0] = val.first().copied().unwrap_or(0);
                v[1] = val.get(1).copied().unwrap_or(0);
                true
            }
            ValueStorage::Bytes(bytes) => {
                v[0] = ValueStorage::bytes_word(bytes, 0);
                v[1] = ValueStorage::bytes_word(bytes, 1);
                true
            }
        }
    }

    /// Two-state word writeback for widths ≤ 128 (P5 wide islands): sets the
    /// value to exactly `v` (X/Z cleared) at the CURRENT width, preserving
    /// the storage kind. Returns true when the stored value CHANGED. Bits of
    /// `v` above the width must already be masked by the caller.
    pub fn set_words128(&mut self, v: [u64; 2]) -> bool {
        self.storage.materialize_bytes_to_wide2(self.width);
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let changed = *val_bits != v[0] || *xz_bits != 0;
                *val_bits = v[0];
                *xz_bits = 0;
                changed
            }
            ValueStorage::Wide2State(val) => {
                let nb = self.width;
                let n = ValueStorage::wide_nwords(nb).min(2).min(val.len());
                let mut want = [0u64; 2];
                want[0] = v[0];
                if n > 1 {
                    want[1] = v[1];
                }
                if ValueStorage::wide_nwords(nb) <= 2 && n > 0 {
                    want[n - 1] &= ValueStorage::top_word_mask(nb);
                }
                let mut changed = false;
                for wi in 0..n {
                    if val[wi] != want[wi] {
                        val[wi] = want[wi];
                        changed = true;
                    }
                }
                changed
            }
            ValueStorage::Wide4State(buf) => {
                let nb = self.width;
                let half = buf.len() / 2;
                let n = ValueStorage::wide_nwords(nb).min(2).min(half);
                let (val, xz) = buf.split_at_mut(half);
                let mut want = [0u64; 2];
                want[0] = v[0];
                if n > 1 {
                    want[1] = v[1];
                }
                if ValueStorage::wide_nwords(nb) <= 2 && n > 0 {
                    want[n - 1] &= ValueStorage::top_word_mask(nb);
                }
                let mut changed = false;
                for wi in 0..n {
                    if val[wi] != want[wi] {
                        val[wi] = want[wi];
                        changed = true;
                    }
                    if xz[wi] != 0 {
                        xz[wi] = 0;
                        changed = true;
                    }
                }
                changed
            }
            ValueStorage::Bytes(_) => unreachable!(),
        }
    }

    /// Construct a two-state value of `width` (65..=128 uses Wide storage)
    /// from little-endian words. Bits above `width` must be pre-masked.
    pub fn from_words128(v: [u64; 2], width: u32) -> Value {
        if width <= 64 {
            return Value::from_u64(v[0], width);
        }
        Value {
            storage: ValueStorage::wide_from_val_words(&v, width),
            width,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Two-state word extraction for any width ≤ 64·`v.len()` (the 128- and
    /// 512-bit wide islands): fills `v` (little-endian words, unused high
    /// words zeroed) and returns true iff the value is X/Z-free and
    /// representable (not fill, not real).
    pub fn words_if_clean(&self, v: &mut [u64]) -> bool {
        if self.is_fill || self.is_real || self.width as usize > 64 * v.len() {
            return false;
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if *xz_bits != 0 {
                    return false;
                }
                v[0] = *val_bits;
                for w in &mut v[1..] {
                    *w = 0;
                }
                true
            }
            ValueStorage::Wide2State(val) => {
                for (i, w) in v.iter_mut().enumerate() {
                    *w = val.get(i).copied().unwrap_or(0);
                }
                true
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                if xz.iter().any(|&w| w != 0) {
                    return false;
                }
                for (i, w) in v.iter_mut().enumerate() {
                    *w = val.get(i).copied().unwrap_or(0);
                }
                true
            }
            ValueStorage::Bytes(bytes) => {
                for (i, w) in v.iter_mut().enumerate() {
                    *w = ValueStorage::bytes_word(bytes, i);
                }
                true
            }
        }
    }

    /// Two-state word writeback for any width ≤ 64·`v.len()`: sets the value
    /// to exactly `v` (X/Z cleared) at the CURRENT width, preserving the
    /// storage kind. Returns true when the stored value CHANGED. Bits of `v`
    /// above the width must already be masked by the caller.
    pub fn set_words(&mut self, v: &[u64]) -> bool {
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let w0 = v.first().copied().unwrap_or(0);
                let changed = *val_bits != w0 || *xz_bits != 0;
                *val_bits = w0;
                *xz_bits = 0;
                changed
            }
            ValueStorage::Wide2State(val) => {
                let nb = self.width;
                let n = ValueStorage::wide_nwords(nb).min(val.len());
                let top = ValueStorage::top_word_mask(nb);
                let mut changed = false;
                for (wi, d) in val[..n].iter_mut().enumerate() {
                    let mut want = v.get(wi).copied().unwrap_or(0);
                    if wi + 1 == n {
                        want &= top;
                    }
                    if *d != want {
                        *d = want;
                        changed = true;
                    }
                }
                changed
            }
            ValueStorage::Wide4State(buf) => {
                let nb = self.width;
                let half = buf.len() / 2;
                let n = ValueStorage::wide_nwords(nb).min(half);
                let top = ValueStorage::top_word_mask(nb);
                let (val, xz) = buf.split_at_mut(half);
                let mut changed = false;
                for wi in 0..n {
                    let mut want = v.get(wi).copied().unwrap_or(0);
                    if wi + 1 == n {
                        want &= top;
                    }
                    if val[wi] != want {
                        val[wi] = want;
                        changed = true;
                    }
                    if xz[wi] != 0 {
                        xz[wi] = 0;
                        changed = true;
                    }
                }
                changed
            }
            ValueStorage::Bytes(bytes) => {
                let nb = self.width;
                let n = ValueStorage::wide_nwords(nb);
                let top = ValueStorage::top_word_mask(nb);
                let mut changed = false;
                for wi in 0..n {
                    let mut want = v.get(wi).copied().unwrap_or(0);
                    if wi + 1 == n {
                        want &= top;
                    }
                    if ValueStorage::bytes_word(bytes, wi) != want {
                        changed = true;
                        break;
                    }
                }
                if changed {
                    self.storage = ValueStorage::wide_from_val_words(v, nb);
                }
                changed
            }
        }
    }

    /// IEEE 1800-2023 §11.4.13: one bound of the tolerance range `[a +/- b]`,
    /// or of `[a +%- b]` when `relative`. The tolerance is `b`, or
    /// `a * b / 100.0`, converted to the type of `a` -- truncated, not
    /// rounded, from real to integral -- and the range runs from the lower to
    /// the higher of `a - tolerance` and `a + tolerance`.
    pub fn tolerance_bound(a: &Value, b: &Value, relative: bool, upper: bool) -> Value {
        if a.is_real {
            let c = a.to_f64();
            let t = if relative {
                c * b.to_f64() / 100.0
            } else {
                b.to_f64()
            };
            let (lo, hi) = if t < 0.0 {
                (c + t, c - t)
            } else {
                (c - t, c + t)
            };
            return Value::from_f64(if upper { hi } else { lo });
        }
        let width = a.width.max(1);
        if a.has_xz() || (!b.is_real && b.has_xz()) {
            let mut unknown = Value::all_x(width);
            unknown.is_signed = a.is_signed;
            return unknown;
        }
        let mut tolerance = if relative {
            Value::from_real_wrapped((a.to_f64() * b.to_f64() / 100.0).trunc(), width)
        } else if b.is_real {
            Value::from_real_wrapped(b.to_f64().trunc(), width)
        } else {
            b.resize(width)
        };
        tolerance.is_signed = a.is_signed;
        let lo = a.sub(&tolerance);
        let hi = a.add(&tolerance);
        if upper == lo.less_than(&hi).is_true() { hi } else { lo }
    }

    /// IEEE 1800-2023 §20.5: `$rtoi(r)`, a signed 32-bit `integer` holding `r`
    /// truncated toward zero. The truncated value is taken as a 64-bit
    /// integer whose low 32 bits are the result; a value outside the 64-bit
    /// signed range (or a NaN or infinity) has no such integer and yields 0,
    /// as the reference simulator does (`$rtoi(1.0e19)` is 0). Saturating it
    /// gave -1.
    pub fn rtoi(f: f64) -> Value {
        let t = f.trunc();
        let i = if (-9.223_372_036_854_775_808e18..9.223_372_036_854_775_808e18).contains(&t) {
            t as i64
        } else {
            0
        };
        let mut v = Value::from_u64(i as u64, 32);
        v.is_signed = true;
        v
    }

    /// IEEE 1800-2023 §6.12.2: a real converted to an integral type of
    /// `width` bits. It rounds to the nearest integer, ties away from zero,
    /// and that integer lands in the target like any integral value: its
    /// two's-complement bits wrap modulo 2^width (a real 2^64 in a `longint`
    /// is 0), and a target wider than 64 bits keeps every bit (`1.0e30` or
    /// `-(2.0**100)` in a `bit [127:0]`). No real saturates: it is a 53-bit
    /// integer times a power of two. A NaN or infinity converts to 0.
    #[inline]
    pub fn from_real_wrapped(f: f64, width: u32) -> Value {
        let width = width.max(1);
        if !f.is_finite() {
            return Value::zero(width);
        }
        // `f64::round` is already ties-away-from-zero.
        let r = f.round();
        if width <= 64 && r.abs() < 9.223_372_036_854_775_808e18 {
            return Value::from_u64(r as i64 as u64, width);
        }
        Self::from_real_wrapped_wide(r, width)
    }

    /// `from_real_wrapped` of a rounded `r` that does not fit an i64 or a
    /// target wider than 64 bits: its two's-complement bits, word by word.
    #[inline(never)]
    fn from_real_wrapped_wide(r: f64, width: u32) -> Value {
        let nwords = width.div_ceil(64) as usize;
        let mut words = vec![0u64; nwords];
        if r != 0.0 {
            // |r| = mant * 2^exp exactly (|r| >= 1, so `exp >= -52`).
            let bits = r.abs().to_bits();
            let exp = ((bits >> 52) & 0x7ff) as i64 - 1075;
            let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
            if exp < 0 {
                words[0] = mant >> (-exp);
            } else {
                let (wi, sh) = ((exp / 64) as usize, (exp % 64) as u32);
                if wi < nwords {
                    words[wi] = mant << sh;
                }
                if sh > 0 && wi + 1 < nwords {
                    words[wi + 1] = mant >> (64 - sh);
                }
            }
            if r < 0.0 {
                let mut carry = true;
                for w in words.iter_mut() {
                    let (v, c) = (!*w).overflowing_add(carry as u64);
                    *w = v;
                    carry = c;
                }
            }
        }
        Value::from_words(&words, width)
    }

    /// Build an X/Z-free value from little-endian two-state words; bits of
    /// `v` above `width` are dropped.
    pub fn from_words(v: &[u64], width: u32) -> Value {
        if width <= 64 {
            return Value::from_u64(v.first().copied().unwrap_or(0), width);
        }
        Value {
            storage: ValueStorage::wide_from_val_words(v, width),
            width,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Build a 4-state value from little-endian value and x/z word slices.
    pub fn from_val_xz_words(v: &[u64], x: &[u64], width: u32, signed: bool) -> Value {
        if width <= 64 {
            let mut val = Value::from_inline(
                v.first().copied().unwrap_or(0),
                x.first().copied().unwrap_or(0),
                width,
            );
            val.is_signed = signed;
            return val;
        }
        let n = ValueStorage::wide_nwords(width);
        let mut val = vec![0u64; n];
        let mut xz = vec![0u64; n];
        let vn = v.len().min(n);
        val[..vn].copy_from_slice(&v[..vn]);
        let xn = x.len().min(n);
        xz[..xn].copy_from_slice(&x[..xn]);
        val[n - 1] &= ValueStorage::top_word_mask(width);
        xz[n - 1] &= ValueStorage::top_word_mask(width);
        let storage = if xz.iter().any(|&w| w != 0) {
            let mut buf = vec![0u64; 2 * n].into_boxed_slice();
            buf[..n].copy_from_slice(&val);
            buf[n..].copy_from_slice(&xz);
            ValueStorage::Wide4State(buf)
        } else {
            ValueStorage::Wide2State(val.into_boxed_slice())
        };
        Value {
            storage,
            width,
            is_signed: signed,
            is_real: false,
            is_fill: false,
        }
    }

    /// Extract little-endian value and x/z words from `self` into `out_val` and
    /// `out_xz` (whose length must match `ValueStorage::wide_nwords(self.width)`).
    pub fn write_val_xz_words(&self, out_val: &mut [u64], out_xz: &mut [u64]) {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if !out_val.is_empty() {
                    out_val[0] = *val_bits;
                    out_xz[0] = *xz_bits;
                }
                for w in out_val.iter_mut().skip(1) {
                    *w = 0;
                }
                for w in out_xz.iter_mut().skip(1) {
                    *w = 0;
                }
            }
            ValueStorage::Wide2State(val) => {
                for (i, w) in out_val.iter_mut().enumerate() {
                    *w = val.get(i).copied().unwrap_or(0);
                }
                for w in out_xz.iter_mut() {
                    *w = 0;
                }
            }
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at(n);
                for (i, w) in out_val.iter_mut().enumerate() {
                    *w = val.get(i).copied().unwrap_or(0);
                }
                for (i, w) in out_xz.iter_mut().enumerate() {
                    *w = xz.get(i).copied().unwrap_or(0);
                }
            }
            ValueStorage::Bytes(bytes) => {
                let width = (bytes.len() * 8) as u32;
                let nwords = ValueStorage::wide_nwords(width);
                for (i, w) in out_val.iter_mut().enumerate() {
                    *w = if i < nwords {
                        ValueStorage::bytes_word(bytes, i)
                    } else {
                        0
                    };
                }
                for w in out_xz.iter_mut() {
                    *w = 0;
                }
            }
        }
    }

    /// Convert X/Z bits to `0` at every position where `mask` is `1`,
    /// returning `true` if any bit changed.
    pub fn clear_xz_with_mask(&mut self, mask: &Value) -> bool {
        if self.is_real || mask.is_real || !self.has_xz() {
            return false;
        }
        // `self` is Inline or Wide4State here (Wide2State/Bytes carry no X/Z).
        // mask_known_word yields the known-1 word of `mask` at word index `i`.
        macro_rules! mask_known_word {
            ($i:expr) => {{
                match &mask.storage {
                    ValueStorage::Inline { val_bits, xz_bits } => {
                        if $i == 0 {
                            *val_bits & !*xz_bits
                        } else {
                            0
                        }
                    }
                    ValueStorage::Wide2State(val) => val.get($i).copied().unwrap_or(0),
                    ValueStorage::Wide4State(buf) => {
                        let h = buf.len() / 2;
                        let v = buf.get($i).copied().unwrap_or(0);
                        let x = buf.get(h + $i).copied().unwrap_or(0);
                        v & !x
                    }
                    ValueStorage::Bytes(bytes) => ValueStorage::bytes_word(bytes, $i),
                }
            }};
        }
        let mut changed = false;
        match &mut self.storage {
            ValueStorage::Inline { val_bits: dv, xz_bits: dx } => {
                let m = mask_known_word!(0);
                let cleared = *dx & m;
                if cleared != 0 {
                    *dv &= !cleared;
                    *dx &= !cleared;
                    changed = true;
                }
            }
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at_mut(n);
                for i in 0..n {
                    let m = mask_known_word!(i);
                    let cleared = xz[i] & m;
                    if cleared != 0 {
                        val[i] &= !cleared;
                        xz[i] &= !cleared;
                        changed = true;
                    }
                }
            }
            ValueStorage::Wide2State(_) | ValueStorage::Bytes(_) => {}
        }
        changed
    }

    #[inline]
    pub fn has_xz(&self) -> bool {
        match &self.storage {
            ValueStorage::Inline { xz_bits, .. } => *xz_bits != 0,
            ValueStorage::Wide2State(_) | ValueStorage::Bytes(_) => false,
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                buf[n..].iter().any(|&w| w != 0)
            }
        }
    }

    /// §6.11.1 / §10.7: coerce to a 2-state value by mapping every X and Z
    /// bit to 0. A 2-state object (`bit`/`byte`/`int`/…) can never hold X or Z,
    /// so an implicit conversion of a 4-state RHS drops the unknowns before the
    /// bits land in the destination. Known bits are preserved; the result is
    /// fully defined (xz cleared).
    #[inline]
    pub fn to_two_state(&self) -> Value {
        if self.is_real {
            return self.clone();
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if *xz_bits == 0 {
                    return self.clone();
                }
                Value {
                    storage: ValueStorage::Inline {
                        val_bits: *val_bits & !*xz_bits,
                        xz_bits: 0,
                    },
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            ValueStorage::Wide2State(_) | ValueStorage::Bytes(_) => self.clone(),
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at(n);
                let mut out = Vec::with_capacity(n);
                for i in 0..n {
                    out.push(val[i] & !xz[i]);
                }
                Value {
                    storage: ValueStorage::Wide2State(out.into_boxed_slice()),
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: self.is_fill,
                }
            }
        }
    }

    /// Coerce to 2-state in place (X/Z -> 0), avoiding `clone()` allocations.
    #[inline]
    pub fn drop_xz_in_place(&mut self) {
        if self.is_real {
            return;
        }
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                *val_bits &= !*xz_bits;
                *xz_bits = 0;
            }
            ValueStorage::Wide2State(_) | ValueStorage::Bytes(_) => {}
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at_mut(n);
                for i in 0..n {
                    val[i] &= !xz[i];
                    xz[i] = 0;
                }
            }
        }
    }

    /// IEEE 1800 §11.4.14.2 `{<< slice { ... }}`: reverse contiguous `slice_bits`
    /// slices (with any partial remainder moved to the LSB position) in word
    /// chunks rather than bit by bit.
    pub fn reverse_slices(&self, slice_bits: usize) -> Value {
        let total_w = self.width as usize;
        if total_w == 0 || slice_bits == 0 || slice_bits >= total_w {
            return Value {
                storage: self.storage.clone(),
                width: self.width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }
        if let ValueStorage::Inline { val_bits, xz_bits } = self.storage {
            let mask = Self::mask(self.width);
            let sv = val_bits & mask;
            let sx = xz_bits & mask;
            if slice_bits == 1 {
                let sh = 64 - total_w;
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: sv.reverse_bits() >> sh,
                        xz_bits: sx.reverse_bits() >> sh,
                    },
                    width: self.width,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
            if slice_bits == 8 && total_w.is_multiple_of(8) {
                let nbytes = total_w / 8;
                let sh = (8 - nbytes) * 8;
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: sv.swap_bytes() >> sh,
                        xz_bits: sx.swap_bytes() >> sh,
                    },
                    width: self.width,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
            let full = total_w / slice_bits;
            let rem = total_w % slice_bits;
            let chunk_mask = (1u64 << slice_bits) - 1;
            let (mut ov, mut ox) = (0u64, 0u64);
            for k in 0..full {
                let src_off = k * slice_bits;
                let dst_off = (full - 1 - k) * slice_bits + rem;
                ov |= ((sv >> src_off) & chunk_mask) << dst_off;
                ox |= ((sx >> src_off) & chunk_mask) << dst_off;
            }
            if rem > 0 {
                let rem_mask = (1u64 << rem) - 1;
                ov |= (sv >> (full * slice_bits)) & rem_mask;
                ox |= (sx >> (full * slice_bits)) & rem_mask;
            }
            return Value {
                storage: ValueStorage::Inline {
                    val_bits: ov,
                    xz_bits: ox,
                },
                width: self.width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }

        let bytes_words;
        let (sv_words, sx_words): (&[u64], &[u64]) = match &self.storage {
            ValueStorage::Bytes(b) => {
                bytes_words = ValueStorage::bytes_to_words(b, self.width);
                (&bytes_words, &[])
            }
            _ => {
                let Some(planes) = self.storage.wide_planes() else {
                    return Value::zero(self.width);
                };
                planes
            }
        };
        let has_xz = self.has_xz();
        let n = ValueStorage::wide_nwords(self.width);
        let mut storage = if has_xz {
            ValueStorage::Wide4State(vec![0u64; 2 * n].into_boxed_slice())
        } else {
            ValueStorage::Wide2State(vec![0u64; n].into_boxed_slice())
        };
        if slice_bits == 1 {
            let mut dst_pos = 0usize;
            for wi in 0..n {
                let chunk_n = (total_w - dst_pos).min(64);
                let src_lo = total_w - dst_pos - chunk_n;
                let (rv, rx) = ValueStorage::wide_extract64(
                    sv_words, sx_words, self.width, src_lo, chunk_n,
                );
                let sh = 64 - chunk_n;
                if let Some((dv, dx)) = storage.wide_planes_mut() {
                    dv[wi] = rv.reverse_bits() >> sh;
                    if let Some(dx) = dx {
                        dx[wi] = rx.reverse_bits() >> sh;
                    }
                }
                dst_pos += chunk_n;
            }
        } else {
            let full = total_w / slice_bits;
            let rem = total_w % slice_bits;
            for k in 0..full {
                let src_base = k * slice_bits;
                let dst_base = (full - 1 - k) * slice_bits + rem;
                let mut off = 0usize;
                while off < slice_bits {
                    let take = (slice_bits - off).min(64);
                    let (v, x) = ValueStorage::wide_extract64(
                        sv_words,
                        sx_words,
                        self.width,
                        src_base + off,
                        take,
                    );
                    storage.wide_splice64(self.width, dst_base + off, v, x, take);
                    off += take;
                }
            }
            if rem > 0 {
                let src_base = full * slice_bits;
                let mut off = 0usize;
                while off < rem {
                    let take = (rem - off).min(64);
                    let (v, x) = ValueStorage::wide_extract64(
                        sv_words,
                        sx_words,
                        self.width,
                        src_base + off,
                        take,
                    );
                    storage.wide_splice64(self.width, off, v, x, take);
                    off += take;
                }
            }
        }
        Value {
            storage,
            width: self.width,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Get bit at position i.
    /// Hot-path; called per gate input from `exec_fused_gate` on
    /// gate-level netlists (>1 billion calls on picorv32 test_synth).
    /// Marked `#[inline(always)]` so the Inline arm collapses to two
    /// shifts and a small match in the caller's frame.
    #[inline(always)]
    pub fn get_bit(&self, i: usize) -> LogicBit {
        // Compare in `usize`: `i as u32` TRUNCATES, so a 64-bit index whose low
        // 32 bits happen to be small (what a negative part-select base becomes
        // after wrapping — `w[-4 +: 8]`) slipped past the range guard and
        // panicked on the shift below. Widening `self.width` instead of
        // narrowing `i` costs nothing on this hot path.
        if i >= self.width as usize {
            // §5.7.1: a fill value replicates its bit into any wider context.
            if self.is_fill {
                return self.get_bit(0);
            }
            return LogicBit::Zero;
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let v = (*val_bits >> i) & 1;
                let x = (*xz_bits >> i) & 1;
                match (v, x) {
                    (0, 0) => LogicBit::Zero,
                    (1, 0) => LogicBit::One,
                    (0, 1) => LogicBit::X,
                    (_, _) => LogicBit::Z,
                }
            }
            ValueStorage::Wide2State(val) => ValueStorage::wide_get(val, &[], i),
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                ValueStorage::wide_get(val, xz, i)
            }
            ValueStorage::Bytes(bytes) => ValueStorage::bytes_get(bytes, i),
        }
    }

    /// Hot 4-state bit accessor returning compact codes:
    /// 0=0, 1=1, 2=X, 3=Z. This avoids constructing/matching `LogicBit`
    /// in fused gate simulation.
    #[inline(always)]
    pub fn get_bit_code(&self, i: usize) -> u8 {
        if i >= self.width as usize {
            if self.is_fill {
                return self.get_bit_code(0);
            }
            return 0;
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                (((*xz_bits >> i) & 1) << 1 | ((*val_bits >> i) & 1)) as u8
            }
            ValueStorage::Wide2State(val) => ValueStorage::wide_get(val, &[], i) as u8,
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                ValueStorage::wide_get(val, xz, i) as u8
            }
            ValueStorage::Bytes(bytes) => ValueStorage::bytes_get_code(bytes, i),
        }
    }

    /// Set one bit from compact 4-state code. Returns true when the bit changed.
    #[inline(always)]
    /// Replace the `n` (≤ 64) bits starting at `pos` with the planes
    /// `(v, x)`; bits past the value's width are dropped, everything else
    /// (X included) is untouched. Returns whether any bit changed. Word-level
    /// on wide storage — the per-bit `set_bit` walk this replaces was the
    /// cost of every two-state range store into a wide bus.
    pub fn splice_bits64(&mut self, pos: usize, v: u64, x: u64, n: usize) -> bool {
        let width = self.width as usize;
        if n == 0 || pos >= width {
            return false;
        }
        let n = n.min(64).min(width - pos);
        let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
        let (v, x) = (v & mask, x & mask);
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let m = mask << pos;
                let nv = (*val_bits & !m) | (v << pos);
                let nx = (*xz_bits & !m) | (x << pos);
                if nv == *val_bits && nx == *xz_bits {
                    return false;
                }
                *val_bits = nv;
                *xz_bits = nx;
                true
            }
            ValueStorage::Wide2State(val) => {
                let (cv, cx) = ValueStorage::wide_extract64(val, &[], self.width, pos, n);
                if cv == v && cx == x {
                    return false;
                }
                self.storage.wide_splice64(self.width, pos, v, x, n);
                true
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let (cv, cx) = ValueStorage::wide_extract64(val, xz, self.width, pos, n);
                if cv == v && cx == x {
                    return false;
                }
                self.storage.wide_splice64(self.width, pos, v, x, n);
                true
            }
            ValueStorage::Bytes(bytes) => {
                let (cv, cx) = ValueStorage::bytes_slice64(bytes, self.width, pos, n);
                if cv == v && cx == x {
                    return false;
                }
                self.storage.materialize_bytes_to_wide2(self.width);
                self.storage.wide_splice64(self.width, pos, v, x, n);
                true
            }
        }
    }

    pub fn set_bit_code(&mut self, i: usize, code: u8) -> bool {
        if i >= self.width as usize {
            return false;
        }
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = 1u64 << i;
                let cur = (((*xz_bits >> i) & 1) << 1 | ((*val_bits >> i) & 1)) as u8;
                if cur == code {
                    return false;
                }
                if code & 1 == 0 {
                    *val_bits &= !mask;
                } else {
                    *val_bits |= mask;
                }
                if code & 2 == 0 {
                    *xz_bits &= !mask;
                } else {
                    *xz_bits |= mask;
                }
                true
            }
            ValueStorage::Wide2State(val) => {
                let bit = LogicBit::from_code(code);
                if ValueStorage::wide_get(val, &[], i) == bit {
                    return false;
                }
                self.storage.wide_set(i, bit);
                true
            }
            ValueStorage::Wide4State(buf) => {
                let bit = LogicBit::from_code(code);
                let (val, xz) = buf.split_at(buf.len() / 2);
                if ValueStorage::wide_get(val, xz, i) == bit {
                    return false;
                }
                self.storage.wide_set(i, bit);
                true
            }
            ValueStorage::Bytes(bytes) => {
                if ValueStorage::bytes_get_code(bytes, i) == code {
                    return false;
                }
                self.storage.materialize_bytes_to_wide2(self.width);
                self.storage.wide_set(i, LogicBit::from_code(code));
                true
            }
        }
    }

    /// Set the compact 4-state code of a one-bit value.
    #[inline(always)]
    pub fn set_scalar_code(&mut self, code: u8) -> bool {
        debug_assert_eq!(self.width, 1);
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let new_val = (code & 1) as u64;
                let new_xz = ((code >> 1) & 1) as u64;
                if *val_bits == new_val && *xz_bits == new_xz {
                    return false;
                }
                *val_bits = new_val;
                *xz_bits = new_xz;
                true
            }
            ValueStorage::Wide2State(_) | ValueStorage::Wide4State(_) | ValueStorage::Bytes(_) => {
                self.set_bit_code(0, code)
            }
        }
    }

    /// Set bit at position i. Hot-path mirror of `get_bit`; same
    /// rationale for `#[inline(always)]`.
    #[inline(always)]
    pub fn set_bit(&mut self, i: usize, bit: LogicBit) {
        if i >= self.width as usize {
            return;
        }
        match &mut self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = 1u64 << i;
                match bit {
                    LogicBit::Zero => {
                        *val_bits &= !mask;
                        *xz_bits &= !mask;
                    }
                    LogicBit::One => {
                        *val_bits |= mask;
                        *xz_bits &= !mask;
                    }
                    LogicBit::X => {
                        *val_bits &= !mask;
                        *xz_bits |= mask;
                    }
                    LogicBit::Z => {
                        *val_bits |= mask;
                        *xz_bits |= mask;
                    }
                }
            }
            ValueStorage::Wide2State(_) | ValueStorage::Wide4State(_) | ValueStorage::Bytes(_) => {
                self.storage.wide_set(i, bit);
            }
        }
    }

    /// Copy a contiguous bit slice into this value and report whether any bit
    /// changed. Bounds are clipped to both values. Wide-to-wide transfers use
    /// slice operations instead of dispatching once per bit.
    pub fn copy_bits_from(
        &mut self,
        dst_start: usize,
        source: &Value,
        src_start: usize,
        count: usize,
    ) -> bool {
        let count = count
            .min((self.width as usize).saturating_sub(dst_start))
            .min((source.width as usize).saturating_sub(src_start));
        if count == 0 {
            return false;
        }
        self.storage.materialize_bytes_to_wide2(self.width);
        let src_bytes_words;
        let src_planes = match &source.storage {
            ValueStorage::Bytes(b) => {
                src_bytes_words = ValueStorage::bytes_to_words(b, source.width);
                Some((&src_bytes_words[..], &[][..]))
            }
            _ => source.storage.wide_planes(),
        };
        match (&mut self.storage, src_planes) {
            (
                ValueStorage::Inline {
                    val_bits: dst_v,
                    xz_bits: dst_x,
                },
                None,
            ) => {
                let ValueStorage::Inline {
                    val_bits: src_v,
                    xz_bits: src_x,
                } = &source.storage
                else {
                    return false;
                };
                let low_mask = if count >= 64 {
                    u64::MAX
                } else {
                    (1u64 << count) - 1
                };
                let mask = low_mask << dst_start;
                let next_v = (*dst_v & !mask) | (((*src_v >> src_start) & low_mask) << dst_start);
                let next_x = (*dst_x & !mask) | (((*src_x >> src_start) & low_mask) << dst_start);
                let changed = next_v != *dst_v || next_x != *dst_x;
                *dst_v = next_v;
                *dst_x = next_x;
                changed
            }
            (
                ValueStorage::Inline {
                    val_bits: dst_v,
                    xz_bits: dst_x,
                },
                Some((sv_p, sx_p)),
            ) => {
                let (sv, sx) = ValueStorage::wide_extract64(
                    sv_p,
                    sx_p,
                    source.width,
                    src_start,
                    count,
                );
                let low_mask = if count >= 64 {
                    u64::MAX
                } else {
                    (1u64 << count) - 1
                };
                let mask = low_mask << dst_start;
                let next_v = (*dst_v & !mask) | (sv << dst_start);
                let next_x = (*dst_x & !mask) | (sx << dst_start);
                let changed = next_v != *dst_v || next_x != *dst_x;
                *dst_v = next_v;
                *dst_x = next_x;
                changed
            }
            (dst_wide, Some((sv_p, sx_p))) => {
                let mut changed = false;
                let mut off = 0usize;
                let dst_w = self.width;
                while off < count {
                    let n = (count - off).min(64);
                    let (sv, sx) = ValueStorage::wide_extract64(
                        sv_p,
                        sx_p,
                        source.width,
                        src_start + off,
                        n,
                    );
                    let (dv, dx) = match &*dst_wide {
                        ValueStorage::Wide2State(val) => {
                            ValueStorage::wide_extract64(val, &[], dst_w, dst_start + off, n)
                        }
                        ValueStorage::Wide4State(buf) => {
                            let (val, xz) = buf.split_at(buf.len() / 2);
                            ValueStorage::wide_extract64(val, xz, dst_w, dst_start + off, n)
                        }
                        ValueStorage::Inline { .. } | ValueStorage::Bytes(_) => unreachable!(),
                    };
                    if sv != dv || sx != dx {
                        dst_wide.wide_splice64(dst_w, dst_start + off, sv, sx, n);
                        changed = true;
                    }
                    off += n;
                }
                changed
            }
            (dst_wide, None) => {
                let ValueStorage::Inline { val_bits, xz_bits } = &source.storage else {
                    return false;
                };
                let mut changed = false;
                let mut off = 0usize;
                let dst_w = self.width;
                while off < count {
                    let n = (count - off).min(64);
                    let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
                    let pos = src_start + off;
                    let (sv, sx) = if pos >= 64 {
                        (0, 0)
                    } else {
                        ((*val_bits >> pos) & mask, (*xz_bits >> pos) & mask)
                    };
                    let (dv, dx) = match &*dst_wide {
                        ValueStorage::Wide2State(val) => {
                            ValueStorage::wide_extract64(val, &[], dst_w, dst_start + off, n)
                        }
                        ValueStorage::Wide4State(buf) => {
                            let (val, xz) = buf.split_at(buf.len() / 2);
                            ValueStorage::wide_extract64(val, xz, dst_w, dst_start + off, n)
                        }
                        ValueStorage::Inline { .. } | ValueStorage::Bytes(_) => unreachable!(),
                    };
                    if sv != dv || sx != dx {
                        dst_wide.wide_splice64(dst_w, dst_start + off, sv, sx, n);
                        changed = true;
                    }
                    off += n;
                }
                changed
            }
        }
    }

    #[inline(always)]
    pub fn to_u64(&self) -> Option<u64> {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => Some(*val_bits & !*xz_bits),
            ValueStorage::Wide2State(val) => Some(val.first().copied().unwrap_or(0)),
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let result = val.first().copied().unwrap_or(0) & !xz.first().copied().unwrap_or(0);
                Some(result)
            }
            ValueStorage::Bytes(bytes) => Some(ValueStorage::bytes_word(bytes, 0)),
        }
    }

    /// §20.8.1: the ceiling of log2 of this unsigned bit pattern.
    pub fn clog2_unsigned(&self) -> u32 {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let v = val_bits & !xz_bits;
                if v <= 1 {
                    0
                } else {
                    64 - (v - 1).leading_zeros()
                }
            }
            ValueStorage::Wide2State(val) => {
                let mut highest = None;
                for (i, &v) in val.iter().enumerate().rev() {
                    if v == 0 {
                        continue;
                    }
                    if let Some(width) = highest {
                        return width;
                    }
                    let width = i as u32 * 64 + (64 - v.leading_zeros());
                    if !v.is_power_of_two() {
                        return width;
                    }
                    highest = Some(width);
                }
                highest.map_or(0, |width| width - 1)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let mut highest = None;
                for (i, (&v, &x)) in val.iter().zip(xz).enumerate().rev() {
                    let v = v & !x;
                    if v == 0 {
                        continue;
                    }
                    if let Some(width) = highest {
                        return width;
                    }
                    let width = i as u32 * 64 + (64 - v.leading_zeros());
                    if !v.is_power_of_two() {
                        return width;
                    }
                    highest = Some(width);
                }
                highest.map_or(0, |width| width - 1)
            }
            ValueStorage::Bytes(bytes) => {
                let nw = ValueStorage::wide_nwords(self.width);
                let top = ValueStorage::top_word_mask(self.width);
                let mut highest = None;
                for i in (0..nw).rev() {
                    let mut v = ValueStorage::bytes_word(bytes, i);
                    if i + 1 == nw {
                        v &= top;
                    }
                    if v == 0 {
                        continue;
                    }
                    if let Some(width) = highest {
                        return width;
                    }
                    let width = i as u32 * 64 + (64 - v.leading_zeros());
                    if !v.is_power_of_two() {
                        return width;
                    }
                    highest = Some(width);
                }
                highest.map_or(0, |width| width - 1)
            }
        }
    }

    /// §11.5.1 select index: `None` when any bit is x or z (such an index
    /// selects nothing: reads give x, writes are discarded), otherwise the
    /// value as a signed or unsigned integer per its own type. `to_u64` and
    /// `to_i64` mask unknown bits to zero and never fail, so every select
    /// that converted its index through them read or wrote bit 0 when the
    /// index was unknown.
    #[inline]
    pub fn to_index(&self) -> Option<i64> {
        if self.has_xz() {
            return None;
        }
        self.to_i64()
    }

    /// Convert to i64 (sign-extended if is_signed).
    #[inline]
    pub fn to_i64(&self) -> Option<i64> {
        let raw = self.to_u64()?;
        if self.is_signed && self.width > 0 && self.width < 64 {
            let sign_bit = 1u64 << (self.width - 1);
            if raw & sign_bit != 0 {
                Some((raw | !Self::mask(self.width)) as i64)
            } else {
                Some(raw as i64)
            }
        } else {
            Some(raw as i64)
        }
    }

    /// Resize to target width. If narrowing, truncate. If widening, zero/sign-extend.
    ///
    /// Split into an `#[inline]` head and an out-of-line tail. The head covers
    /// everything an inline (≤64-bit) value can hit — the same-width no-op and
    /// the truncate/extend mask — as straight-line register work with no heap
    /// traffic; `Wide` storage, reals, fills and `target == 0` go to
    /// `resize_slow`, whose body is unchanged. Previously the whole function
    /// (including the `Vec`-building generic arm) was one unannotated
    /// `pub fn`, i.e. a cross-crate call for every resize.
    ///
    /// The head no longer carries the `target == self.width` early-out: for
    /// `Inline` storage the widen arm below already reproduces `self.clone()`
    /// exactly when `target == self.width` (the sign-extension mask
    /// `mask(target) & !mask(self.width)` is empty, so both words pass through
    /// and every header field is copied), and for `Wide` storage the clone
    /// belongs in the out-of-line tail rather than in a head that every VM
    /// `Resize` wants inlined. Dropping it takes the `Vec`-clone code — the
    /// only bulky thing left in the head — out of the inlining cost estimate,
    /// which is what kept LLVM emitting a real cross-crate call here.
    #[inline]
    pub fn resize(&self, target: u32) -> Value {
        if !self.is_fill && !self.is_real && target != 0 {
            if let ValueStorage::Inline { val_bits, xz_bits } = self.storage {
                if target <= 64 {
                    let mask = Self::mask(target);
                    if target < self.width {
                        // Truncate
                        return Value {
                            storage: ValueStorage::Inline {
                                val_bits: val_bits & mask,
                                xz_bits: xz_bits & mask,
                            },
                            width: target,
                            is_signed: self.is_signed,
                            is_real: false,
                            is_fill: false,
                        };
                    }
                    // Widen: sign-extend only for a signed source whose MSB is
                    // a KNOWN 1 (an X/Z MSB does not replicate here — that is
                    // `resize_for_assign`'s job).
                    let mut v = val_bits;
                    if self.is_signed
                        && self.width > 0
                        && self.width <= 64
                        && (xz_bits >> (self.width - 1)) & 1 == 0
                        && (val_bits >> (self.width - 1)) & 1 == 1
                    {
                        v |= mask & !Self::mask(self.width);
                    }
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: v,
                            xz_bits,
                        },
                        width: target,
                        is_signed: self.is_signed,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
        }
        self.resize_slow(target)
    }

    #[inline(never)]
    fn resize_slow(&self, target: u32) -> Value {
        if self.is_fill {
            // §5.7.1: an unbased-unsized literal replicates into the target.
            return self.fill_at(target);
        }
        if target == 0 {
            return Value::zero(0);
        }
        if self.is_real {
            if target == 64 {
                return self.clone();
            }
            // convert the real value to an integer (rounding to nearest,
            // ties away from zero). Cast via i64 so a negative real keeps its
            // two's-complement low bits — a direct `as u64` saturates any
            // negative value to 0 (§10.7 real→integral, e.g. -7.0 -> 4'd9).
            // §6.12.2: the rounded integer wraps to the target width, and a
            // target wider than 64 bits keeps every bit (an i64 cast
            // saturated `-(2.0**100)` in a `bit [127:0]`).
            return Value::from_real_wrapped(self.to_f64(), target);
        }
        if target == self.width {
            return self.clone();
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } if target <= 64 => {
                let mask = Self::mask(target);
                if target < self.width {
                    // Truncate
                    Value {
                        storage: ValueStorage::Inline {
                            val_bits: *val_bits & mask,
                            xz_bits: *xz_bits & mask,
                        },
                        width: target,
                        is_signed: self.is_signed,
                        is_real: false,
                        is_fill: false,
                    }
                } else {
                    // Widen
                    if self.is_signed && self.width > 0 {
                        let sign_bit = if self.width <= 64 {
                            (*xz_bits >> (self.width - 1)) & 1 == 0
                                && (*val_bits >> (self.width - 1)) & 1 == 1
                        } else {
                            false
                        };
                        if sign_bit {
                            let ext_mask = mask & !Self::mask(self.width);
                            Value {
                                storage: ValueStorage::Inline {
                                    val_bits: *val_bits | ext_mask,
                                    xz_bits: *xz_bits,
                                },
                                width: target,
                                is_signed: self.is_signed,
                                is_real: false,
                                is_fill: false,
                            }
                        } else {
                            Value {
                                storage: ValueStorage::Inline {
                                    val_bits: *val_bits,
                                    xz_bits: *xz_bits,
                                },
                                width: target,
                                is_signed: self.is_signed,
                                is_real: false,
                                is_fill: false,
                            }
                        }
                    } else {
                        Value {
                            storage: ValueStorage::Inline {
                                val_bits: *val_bits,
                                xz_bits: *xz_bits,
                            },
                            width: target,
                            is_signed: self.is_signed,
                            is_real: false,
                            is_fill: false,
                        }
                    }
                }
            }
            _ => {
                // Fall back to bit-by-bit
                let mut result = if self.is_signed {
                    let sign = self.get_bit(self.width.saturating_sub(1) as usize);
                    let fill = if sign == LogicBit::One {
                        LogicBit::One
                    } else {
                        LogicBit::Zero
                    };
                    Value {
                        storage: if target <= 64 {
                            let fill_val = if fill == LogicBit::One {
                                Self::mask(target)
                            } else {
                                0
                            };
                            ValueStorage::Inline {
                                val_bits: fill_val,
                                xz_bits: 0,
                            }
                        } else {
                            wide_filled_bits(target, fill)
                        },
                        width: target,
                        is_signed: self.is_signed,
                        is_real: false,
                        is_fill: false,
                    }
                } else {
                    Value::zero(target)
                };
                result.is_signed = self.is_signed;
                let copy_bits = self.width.min(target) as usize;
                // Word-wise through `copy_bits_from` (see there).
                result.copy_bits_from(0, self, 0, copy_bits);
                result
            }
        }
    }

    // === Arithmetic ===

    /// Two-state little-endian words of the value at `w` bits (x/z read as
    /// 0), sign-extended from the value's own width when `sext`. The
    /// multi-word arithmetic below works on these for results wider than
    /// 128 bits, where the `u128` paths silently dropped every higher bit.
    fn arith_words(&self, w: u32, sext: bool) -> Vec<u64> {
        let n = ValueStorage::wide_nwords(w);
        let mut out = vec![0u64; n];
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => out[0] = *val_bits & !*xz_bits,
            ValueStorage::Wide2State(val) => {
                let copy_n = val.len().min(n);
                out[..copy_n].copy_from_slice(&val[..copy_n]);
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                for (i, o) in out.iter_mut().enumerate() {
                    *o = val.get(i).copied().unwrap_or(0) & !xz.get(i).copied().unwrap_or(0);
                }
            }
            ValueStorage::Bytes(bytes) => {
                let nw = ValueStorage::wide_nwords((bytes.len() * 8) as u32);
                let copy_n = nw.min(n);
                for (wi, o) in out[..copy_n].iter_mut().enumerate() {
                    *o = ValueStorage::bytes_word(bytes, wi);
                }
            }
        }
        let sw = self.width.min(w) as usize;
        let neg = sext && sw > 0 && (out[(sw - 1) / 64] >> ((sw - 1) % 64)) & 1 == 1;
        for (i, o) in out.iter_mut().enumerate() {
            let lo = i * 64;
            if lo + 64 <= sw {
                continue;
            }
            let keep = if lo >= sw { 0 } else { (1u64 << (sw - lo)) - 1 };
            *o &= keep;
            if neg {
                *o |= !keep;
            }
        }
        out
    }

    fn words_add(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut carry = 0u64;
        a.iter()
            .zip(b)
            .map(|(x, y)| {
                let (s1, c1) = x.overflowing_add(*y);
                let (s2, c2) = s1.overflowing_add(carry);
                carry = (c1 | c2) as u64;
                s2
            })
            .collect()
    }

    fn words_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut borrow = 0u64;
        a.iter()
            .zip(b)
            .map(|(x, y)| {
                let (d1, b1) = x.overflowing_sub(*y);
                let (d2, b2) = d1.overflowing_sub(borrow);
                borrow = (b1 | b2) as u64;
                d2
            })
            .collect()
    }

    /// In-place `dst -= b` (borrow across all words). Used by the long-division
    /// loop and two's-complement negation so those hot paths allocate no
    /// per-step intermediate (issue #2026 Part 2.1: in-place words_divmod).
    fn words_sub_into(dst: &mut [u64], b: &[u64]) {
        let mut borrow = 0u64;
        for (x, y) in dst.iter_mut().zip(b.iter()) {
            let (d1, b1) = x.overflowing_sub(*y);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *x = d2;
            borrow = (b1 | b2) as u64;
        }
    }

    /// Product modulo 2^(64·len).
    fn words_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len();
        let mut out = vec![0u64; n];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..n - i {
                let t = (ai as u128) * (b[j] as u128) + out[i + j] as u128 + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
        }
        out
    }

    /// Product modulo 2^(64·len) into a caller-owned buffer. `out` must not
    /// alias `a` or `b` and is zeroed first. The square-and-multiply in
    /// `words_pow_into` reuses fixed scratch buffers instead of returning a
    /// fresh Vec per step, so a wide `**` allocates O(width) once rather than
    /// twice per exponent bit (issue #2026 Part 2.1: zero-alloc Value::power).
    fn words_mul_into(out: &mut [u64], a: &[u64], b: &[u64]) {
        out.fill(0);
        let n = a.len();
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..n - i {
                let t = (ai as u128) * (b[j] as u128) + out[i + j] as u128 + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
        }
    }

    fn words_neg(a: &[u64]) -> Vec<u64> {
        let mut out = a.to_vec();
        Self::words_neg_into(&mut out);
        out
    }

    /// In-place two's-complement negation (`a = ~a + 1`) — a negation runs
    /// borrow-free per word, so no zero-fill intermediate is needed (issue
    /// #2026 Part 2.1: in-place words_neg).
    fn words_neg_into(dst: &mut [u64]) {
        let mut carry = 1u64; // the + 1
        for w in dst.iter_mut() {
            let n = !*w; // invert
            let (s, c) = n.overflowing_add(carry);
            *w = s;
            carry = c as u64;
        }
    }

    fn words_is_zero(a: &[u64]) -> bool {
        a.iter().all(|w| *w == 0)
    }

    /// Unsigned quotient and remainder (shift-subtract, one bit per step).
    fn words_divmod(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let n = a.len();
        let mut q = vec![0u64; n];
        let mut r = vec![0u64; n];
        let top = a
            .iter()
            .rposition(|w| *w != 0)
            .map(|i| i * 64 + 64 - a[i].leading_zeros() as usize)
            .unwrap_or(0);
        for bit in (0..top).rev() {
            let mut c = (a[bit / 64] >> (bit % 64)) & 1;
            for w in r.iter_mut() {
                let nc = *w >> 63;
                *w = (*w << 1) | c;
                c = nc;
            }
            if Self::words_cmp(&r, b) != std::cmp::Ordering::Less {
                Self::words_sub_into(&mut r, b); // in-place, no per-step alloc
                q[bit / 64] |= 1u64 << (bit % 64);
            }
        }
        (q, r)
    }

    fn words_cmp(a: &[u64], b: &[u64]) -> std::cmp::Ordering {
        for (x, y) in a.iter().rev().zip(b.iter().rev()) {
            if x != y {
                return x.cmp(y);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn words_msb(a: &[u64], w: u32) -> bool {
        w > 0 && (a[(w as usize - 1) / 64] >> ((w - 1) % 64)) & 1 == 1
    }

    /// `a / b` (or `a % b` when `rem`) at `w > 128` bits. Signed when both
    /// operands are: magnitudes divide, the quotient takes the XOR of the
    /// signs and the remainder the dividend's (§11.4.2).
    fn wide_divmod(&self, other: &Value, w: u32, rem: bool) -> Value {
        let signed = self.is_signed && other.is_signed;
        let a = self.arith_words(w, signed);
        let b = other.arith_words(w, signed);
        if Self::words_is_zero(&b) {
            let mut v = Value::new(w);
            v.is_signed = signed;
            return v;
        }
        let an = signed && Self::words_msb(&a, w);
        let bn = signed && Self::words_msb(&b, w);
        let am = if an { Self::words_neg(&a) } else { a };
        let bm = if bn { Self::words_neg(&b) } else { b };
        let (q, r) = Self::words_divmod(&am, &bm);
        let res = if rem {
            if an { Self::words_neg(&r) } else { r }
        } else if an != bn {
            Self::words_neg(&q)
        } else {
            q
        };
        let mut v = Value::from_words(&res, w);
        v.is_signed = signed;
        v
    }

    /// Relational compare of x/z-free operands at their common width (the
    /// wider side's); signed only when both are.
    fn wide_cmp(&self, other: &Value) -> std::cmp::Ordering {
        let w = self.width.max(other.width);
        if w == 0 {
            return std::cmp::Ordering::Equal;
        }
        let signed = self.is_signed && other.is_signed;
        let nw = ValueStorage::wide_nwords(w);
        let top_mask = ValueStorage::top_word_mask(w);
        let raw_word = |v: &Value, i: usize| -> u64 {
            match &v.storage {
                ValueStorage::Inline { val_bits, xz_bits } => {
                    if i == 0 {
                        *val_bits & !*xz_bits
                    } else {
                        0
                    }
                }
                ValueStorage::Wide2State(val) => val.get(i).copied().unwrap_or(0),
                ValueStorage::Wide4State(buf) => {
                    let (val, xz) = buf.split_at(buf.len() / 2);
                    val.get(i).copied().unwrap_or(0) & !xz.get(i).copied().unwrap_or(0)
                }
                ValueStorage::Bytes(bytes) => ValueStorage::bytes_word(bytes, i),
            }
        };
        let sign_of = |v: &Value| -> (bool, u64) {
            let sw = v.width.min(w) as usize;
            if signed && sw > 0 {
                let neg = ((raw_word(v, (sw - 1) / 64) >> ((sw - 1) % 64)) & 1) == 1;
                (neg, if neg { u64::MAX } else { 0 })
            } else {
                (false, 0)
            }
        };
        let (an, a_fill) = sign_of(self);
        let (bn, b_fill) = sign_of(other);
        if signed && an != bn {
            return if an {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            };
        }
        let word_at = |v: &Value, fill: u64, wi: usize| -> u64 {
            let sw = v.width.min(w) as usize;
            let lo = wi * 64;
            let mut res = if lo >= sw {
                fill
            } else if lo + 64 <= sw {
                raw_word(v, wi)
            } else {
                let keep = (1u64 << (sw - lo)) - 1;
                (raw_word(v, wi) & keep) | (fill & !keep)
            };
            if wi + 1 == nw {
                res &= top_mask;
            }
            res
        };
        for wi in (0..nw).rev() {
            match word_at(self, a_fill, wi).cmp(&word_at(other, b_fill, wi)) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    #[inline]
    pub fn negate(&self) -> Value {
        if self.is_real {
            return Value::from_f64(-self.to_f64());
        }
        if self.has_xz() {
            let mut r = Value::new(self.width);
            r.is_signed = self.is_signed;
            return r;
        }
        let w = self.width;
        if w > 64 {
            let mut r = Value::from_words(&Self::words_neg(&self.arith_words(w, false)), w);
            r.is_signed = self.is_signed;
            return r;
        }
        let v = self.to_u64().unwrap_or(0);
        let mut r = Value::from_u64(v.wrapping_neg(), w);
        r.is_signed = self.is_signed;
        r
    }

    /// IEEE 1800-2017 §10.7 assignment-padding resize. When widening, if the MSB
    /// of the source is X or Z the extension bits are X or Z respectively;
    /// otherwise behaves like `resize` (zero- or sign-extension). Used when padding
    /// a nonblocking/blocking assignment RHS to the LHS width. Only a SIGNED
    /// source replicates its MSB; an unsigned source always zero-extends, even
    /// when its MSB (or any lower bit) is X/Z.
    ///
    /// Every case that is a plain `resize` — which is all of them but a signed
    /// widening off an X/Z MSB — is decided here in flag tests and one
    /// `get_bit`, so `resize`'s inline arm lands directly in the caller instead
    /// of behind two calls. The `||` chain short-circuits before the `get_bit`
    /// whenever `self.width == 0`, so the `width - 1` cannot underflow.
    #[inline]
    pub fn resize_for_assign(&self, target: u32) -> Value {
        // Same width, ordinary value: the result is a copy of `self` (no
        // extension, no truncation, no fill), so skip the sign/x/z probe
        // and the resize branches — the most common non-blocking write
        // shape on a CPU core.
        if target == self.width && !self.is_fill && !self.is_real && target != 0 {
            return self.clone();
        }
        if !self.is_fill
            && (!self.is_signed || target <= self.width || self.width == 0 || self.is_real || {
                let msb = self.get_bit(self.width as usize - 1);
                msb != LogicBit::X && msb != LogicBit::Z
            })
        {
            return self.resize(target);
        }
        self.resize_for_assign_slow(target)
    }

    #[cold]
    #[inline(never)]
    fn resize_for_assign_slow(&self, target: u32) -> Value {
        if self.is_fill {
            // §5.7.1: an unbased-unsized literal replicates into the target.
            return self.fill_at(target);
        }
        let msb = self.get_bit(self.width.saturating_sub(1) as usize);
        // X/Z extend
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } if target <= 64 => {
                let mask = Self::mask(target);
                let ext_mask = mask & !Self::mask(self.width);
                let (new_val, new_xz) = if msb == LogicBit::Z {
                    (*val_bits | ext_mask, *xz_bits | ext_mask)
                } else {
                    (*val_bits, *xz_bits | ext_mask)
                };
                Value {
                    storage: ValueStorage::Inline {
                        val_bits: new_val,
                        xz_bits: new_xz,
                    },
                    width: target,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            _ => {
                let mut result = self.resize(target);
                for i in self.width as usize..target as usize {
                    result.set_bit(i, msb);
                }
                result
            }
        }
    }

    /// IEEE 1800-2017 §11.8.2 step 2: in a SIGNED expression every operand is
    /// converted to the expression's width by **sign** extension before the
    /// operation. `to_u64` zero-extends, which turns a narrow signed `-3` into
    /// 253 — so an 8-bit `parameter signed [7:0]` met a 32-bit literal as a
    /// positive number and `SP * 2` evaluated to 506 instead of -6 (likewise
    /// `SP - 1` → 252, `SP + 1` → 254). `div`/`mod` already sign-extended via
    /// `to_i64`, which is why only `+`/`-`/`*` were wrong.
    ///
    /// Equal-width operands are untouched: two's-complement add/sub/mul are
    /// sign-agnostic at a fixed width, so this changes only the mixed-width
    /// signed case.
    #[inline]
    fn operand_bits_u64(&self, signed_expr: bool, w: u32) -> u64 {
        if signed_expr && self.width < w && self.width < 64 {
            self.to_i64().unwrap_or(0) as u64
        } else {
            self.to_u64().unwrap_or(0)
        }
    }

    #[inline]
    fn operand_bits_u128(&self, signed_expr: bool, w: u32) -> u128 {
        if signed_expr && self.width < w && self.width < 64 {
            self.to_i64().unwrap_or(0) as i128 as u128
        } else if signed_expr && self.width < w {
            Self::i128_at_width(self.to_u128(), self.width) as u128
        } else {
            self.to_u128()
        }
    }

    /// `#[inline]` (like `sub`, which already had it): with `lto = false` the
    /// unannotated version was a cross-crate call whose whole ≤64-bit body is
    /// ~10 instructions of register arithmetic once inlined.
    #[inline]
    pub fn add(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.add(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64() + other.to_f64());
        }
        if self.has_xz() || other.has_xz() {
            return Value::new(self.width.max(other.width));
        }
        let w = self.width.max(other.width);
        let result_signed = self.is_signed && other.is_signed;
        let mut v = if w <= 64 {
            let a = self.operand_bits_u64(result_signed, w);
            let b = other.operand_bits_u64(result_signed, w);
            Value::from_u64(a.wrapping_add(b), w)
        } else if w <= 128 {
            let a = self.operand_bits_u128(result_signed, w);
            let b = other.operand_bits_u128(result_signed, w);
            Value::from_u128(a.wrapping_add(b), w)
        } else {
            let a = self.arith_words(w, result_signed);
            let b = other.arith_words(w, result_signed);
            Value::from_words(&Self::words_add(&a, &b), w)
        };
        v.is_signed = result_signed;
        v
    }

    #[inline]
    pub fn sub(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.sub(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64() - other.to_f64());
        }
        if self.has_xz() || other.has_xz() {
            return Value::new(self.width.max(other.width));
        }
        let w = self.width.max(other.width);
        let result_signed = self.is_signed && other.is_signed;
        let mut v = if w <= 64 {
            let a = self.operand_bits_u64(result_signed, w);
            let b = other.operand_bits_u64(result_signed, w);
            Value::from_u64(a.wrapping_sub(b), w)
        } else if w <= 128 {
            let a = self.operand_bits_u128(result_signed, w);
            let b = other.operand_bits_u128(result_signed, w);
            Value::from_u128(a.wrapping_sub(b), w)
        } else {
            let a = self.arith_words(w, result_signed);
            let b = other.arith_words(w, result_signed);
            Value::from_words(&Self::words_sub(&a, &b), w)
        };
        v.is_signed = result_signed;
        v
    }

    #[inline]
    pub fn mul(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.mul(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64() * other.to_f64());
        }
        if self.has_xz() || other.has_xz() {
            return Value::new(self.width.max(other.width));
        }
        let w = self.width.max(other.width);
        let result_signed = self.is_signed && other.is_signed;
        let mut v = if w <= 64 {
            let a = self.operand_bits_u64(result_signed, w);
            let b = other.operand_bits_u64(result_signed, w);
            Value::from_u64(a.wrapping_mul(b), w)
        } else if w <= 128 {
            let a = self.operand_bits_u128(result_signed, w);
            let b = other.operand_bits_u128(result_signed, w);
            Value::from_u128(a.wrapping_mul(b), w)
        } else {
            let a = self.arith_words(w, result_signed);
            let b = other.arith_words(w, result_signed);
            Value::from_words(&Self::words_mul(&a, &b), w)
        };
        v.is_signed = result_signed;
        v
    }

    pub fn div(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.div(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64() / other.to_f64());
        }
        if self.has_xz() || other.has_xz() {
            // §11.8.1: a divided X result retains the both-signed signedness.
            let mut v = Value::new(self.width.max(other.width));
            v.is_signed = self.is_signed && other.is_signed;
            return v;
        }
        let w = self.width.max(other.width);
        if w <= 64 {
            let a = self.to_u64().unwrap_or(0);
            let b = other.to_u64().unwrap_or(0);
            if b == 0 {
                let mut v = Value::new(w);
                v.is_signed = self.is_signed && other.is_signed;
                return v;
            }
            // IEEE 1800 §11.6.1: signed only when BOTH operands are signed;
            // the result then carries that signedness.
            if self.is_signed && other.is_signed {
                let sa = self.to_i64().unwrap_or(0);
                let sb = other.to_i64().unwrap_or(0);
                if sb == 0 {
                    return Value::new(w);
                }
                let mut r = Value::from_u64(sa.wrapping_div(sb) as u64, w);
                r.is_signed = true;
                r
            } else {
                Value::from_u64(a / b, w)
            }
        } else if w > 128 {
            self.wide_divmod(other, w, false)
        } else {
            let a = self.to_u128();
            let b = other.to_u128();
            if b == 0 {
                let mut v = Value::new(w);
                v.is_signed = self.is_signed && other.is_signed;
                return v;
            }
            // §11.6.1: signed only when BOTH operands are signed — the WIDE
            // path ignored signedness entirely, so a 128-bit `-5 / 3` divided
            // the raw two's-complement pattern and returned a huge positive
            // number.
            if self.is_signed && other.is_signed {
                let sa = Self::i128_at_width(a, self.width);
                let sb = Self::i128_at_width(b, other.width);
                if sb == 0 {
                    let mut v = Value::new(w);
                    v.is_signed = true;
                    return v;
                }
                let q = sa.wrapping_div(sb);
                let mut r = Value::from_u128(q as u128, w);
                r.is_signed = true;
                return r;
            }
            Value::from_u128(a / b, w)
        }
    }

    /// Sign-extend a `width`-bit pattern to i128 (width capped at 128).
    #[inline]
    fn i128_at_width(raw: u128, width: u32) -> i128 {
        if width == 0 || width >= 128 {
            return raw as i128;
        }
        let sign = 1u128 << (width - 1);
        if raw & sign != 0 {
            (raw | (!0u128 << width)) as i128
        } else {
            raw as i128
        }
    }

    pub fn modulo(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.modulo(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64() % other.to_f64());
        }
        if self.has_xz() || other.has_xz() {
            let mut v = Value::new(self.width.max(other.width));
            v.is_signed = self.is_signed && other.is_signed;
            return v;
        }
        let w = self.width.max(other.width);
        if w <= 64 {
            let b = other.to_u64().unwrap_or(0);
            if b == 0 {
                let mut v = Value::new(w);
                v.is_signed = self.is_signed && other.is_signed;
                return v;
            }
            // IEEE 1800 §11.6.1: signed only when BOTH operands are signed.
            if self.is_signed && other.is_signed {
                let sa = self.to_i64().unwrap_or(0);
                let sb = other.to_i64().unwrap_or(0);
                if sb == 0 {
                    let mut v = Value::new(w);
                    v.is_signed = true;
                    return v;
                }
                let mut r = Value::from_u64(sa.wrapping_rem(sb) as u64, w);
                r.is_signed = true;
                r
            } else {
                let a = self.to_u64().unwrap_or(0);
                Value::from_u64(a % b, w)
            }
        } else if w > 128 {
            self.wide_divmod(other, w, true)
        } else {
            let a = self.to_u128();
            let b = other.to_u128();
            if b == 0 {
                let mut v = Value::new(w);
                v.is_signed = self.is_signed && other.is_signed;
                return v;
            }
            // §11.6.1: signed remainder in the wide path too (sign follows
            // the FIRST operand, as in the 64-bit arm).
            if self.is_signed && other.is_signed {
                let sa = Self::i128_at_width(a, self.width);
                let sb = Self::i128_at_width(b, other.width);
                if sb == 0 {
                    let mut v = Value::new(w);
                    v.is_signed = true;
                    return v;
                }
                let q = sa.wrapping_rem(sb);
                let mut r = Value::from_u128(q as u128, w);
                r.is_signed = true;
                return r;
            }
            Value::from_u128(a % b, w)
        }
    }

    /// `base ** exp` by square-and-multiply, `exp` as little-endian words
    /// read up to its highest set bit; `mul` multiplies modulo the width.
    fn pow_words<T>(mut base: T, one: T, exp: &[u64], mul: impl Fn(&T, &T) -> T) -> T {
        let mut acc = one;
        let Some(top) = exp.iter().rposition(|&w| w != 0) else {
            return acc;
        };
        for (i, &word) in exp[..=top].iter().enumerate() {
            let bits = if i == top {
                64 - word.leading_zeros()
            } else {
                64
            };
            for b in 0..bits {
                if (word >> b) & 1 == 1 {
                    acc = mul(&acc, &base);
                }
                if i != top || b + 1 != bits {
                    base = mul(&base, &base);
                }
            }
        }
        acc
    }

    /// In-place square-and-multiply `base ** exp` (mod 2^(64·n)) over four
    /// fixed-size n-word buffers: `acc` (result, starts as the identity) and
    /// `base` are both mutated, with `scratch1`/`scratch2` as the multiply
    /// targets that are then swapped back into place. The generic `pow_words`
    /// used by wide powers allocated a fresh Vec per multiply; with every
    /// word dropped and multiplied in these reused buffers the whole `**`
    /// allocates only the exponent/base reads up front, not per exponent bit
    /// (issue #2026 Part 2.1: zero-alloc Value::power).
    fn words_pow_into(
        acc: &mut [u64],
        base: &mut [u64],
        scratch1: &mut [u64],
        scratch2: &mut [u64],
        exp: &[u64],
    ) {
        let Some(top) = exp.iter().rposition(|&w| w != 0) else {
            return;
        };
        for (i, &word) in exp[..=top].iter().enumerate() {
            let bits = if i == top {
                64 - word.leading_zeros()
            } else {
                64
            };
            for b in 0..bits {
                if (word >> b) & 1 == 1 {
                    Self::words_mul_into(scratch1, acc, base);
                    scratch1.swap_with_slice(acc);
                }
                if i != top || b + 1 != bits {
                    Self::words_mul_into(scratch2, base, base);
                    scratch2.swap_with_slice(base);
                }
            }
        }
    }

    pub fn power(&self, other: &Value) -> Value {
        if self.is_real || other.is_real {
            return Value::from_f64(self.to_f64().powf(other.to_f64()));
        }
        // §11.8.1, Table 11-21: the exponent is self-determined, so the base
        // alone gives the result its type — `(-2) ** 2'd3` is -8, not
        // 4294967288; the exponent's sign only says whether it is negative.
        let result_signed = self.is_signed;
        if self.has_xz() || other.has_xz() {
            let mut v = Value::new(self.width);
            v.is_signed = result_signed;
            return v;
        }
        // §11.4.3 Table 11-4: a NEGATIVE exponent read at its full width (the
        // sign bit is the top bit). `arith_words` yields the self-determined
        // value words with X cleared, top bits masked.
        let exp_words = other.arith_words(other.width, false);
        let neg_exp = other.width != 0
            && other.is_signed
            && (exp_words[(other.width as usize - 1) / 64] >> ((other.width - 1) % 64)) & 1 == 1;
        if neg_exp {
            // |base| > 1 -> 0; base == 1 -> 1; base == 0 -> X (0**neg);
            // base == -1 -> 1 (even) / -1 (odd).
            let base_words = self.arith_words(self.width, false);
            let low = base_words.first().copied().unwrap_or(0) & Self::mask(self.width);
            let high_zero = low <= 1 && base_words.iter().skip(1).all(|w| *w == 0);
            let mut v = if low == 0 && high_zero {
                Value::new(self.width)
            } else if self.is_signed && self.reduce_and().get_bit(0) == LogicBit::One {
                if other.get_bit(0) == LogicBit::One {
                    Value::all_ones(self.width)
                } else {
                    Value::from_u64(1, self.width)
                }
            } else if low == 1 && high_zero {
                Value::from_u64(1, self.width)
            } else {
                Value::zero(self.width)
            };
            v.is_signed = result_signed;
            return v;
        }
        // §11.8.1/§11.4.3: positive exponent. Square-and-multiply modulo
        // 2^width over every bit of the self-determined exponent — its low 64
        // bits alone made `2 ** (128'd1 << 64)` read 1. A u128 accumulator
        // keeps wide results like `2**100` for widths <= 128.
        if self.width > 128 {
            let n = ValueStorage::wide_nwords(self.width);
            // Four fixed buffers — acc (identity), base, and two multiply
            // scratch targets — are reused across every step, so the whole
            // `**` allocates only these and the exponent read, not a fresh
            // Vec per exponent bit (issue #2026 Part 2.1: zero-alloc
            // Value::power).
            let mut acc = vec![0u64; n];
            acc[0] = 1;
            let mut base = self.arith_words(self.width, false);
            let mut scratch1 = vec![0u64; n];
            let mut scratch2 = vec![0u64; n];
            Self::words_pow_into(&mut acc, &mut base, &mut scratch1, &mut scratch2, &exp_words);
            let mut v = Value::from_words(&acc, self.width);
            v.is_signed = result_signed;
            return v;
        }
        let r = Self::pow_words(self.to_u128(), 1u128, &exp_words, |a, b| a.wrapping_mul(*b));
        let mut v = Value::from_u128(r, self.width);
        v.is_signed = result_signed;
        v
    }

    // === Bitwise ===

    #[inline]
    pub fn bitwise_and(&self, other: &Value) -> Value {
        // §11.8.1: the integral result of a binary op is signed when both
        // operands are signed; and the narrower signed operand is sign-
        // extended to the wider before a bitwise op. `resize` reproduces the
        // sign-extension for a signed source, so recursing once on widened
        // (now equal-width) operands both fixes the differing-width upper bits
        // and lets every downstream arm copy the both-signed flag directly.
        // A mixed-sign operand pair stays zero-extended and unsigned here.
        if self.is_signed && other.is_signed && self.width != other.width {
            let w = self.width.max(other.width);
            return self.resize(w).bitwise_and(&other.resize(w));
        }
        // §11.8.1: never cleared for a signed operand pair (issue #2026 #8).
        let rs = self.is_signed && other.is_signed;
        if !self.is_fill && !other.is_fill {
            if let (
                ValueStorage::Inline {
                    val_bits: av,
                    xz_bits: ax,
                },
                ValueStorage::Inline {
                    val_bits: bv,
                    xz_bits: bx,
                },
            ) = (&self.storage, &other.storage)
            {
                let w = self.width.max(other.width);
                if *ax == 0 && *bx == 0 {
                    // Fast path: no X/Z
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: av & bv,
                            xz_bits: 0,
                        },
                        width: w,
                        is_signed: rs,
                        is_real: false,
                        is_fill: false,
                    };
                }
                // X propagation for AND: 0 & X = 0, 1 & X = X
                let any_xz = ax | bx;
                let result_val = av & bv & !any_xz;
                let result_xz = any_xz & !((!av & !ax) | (!bv & !bx)); // known 0 kills X
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: result_val,
                        xz_bits: result_xz & Self::mask(w),
                    },
                    width: w,
                    is_signed: rs,
                    is_real: false,
                    is_fill: false,
                };
            }
        }
        self.bitwise_and_slow(other)
    }

    /// `Wide` operand or a §5.7.1 fill — same two steps `bitwise_and` used to
    /// run inline. Out of line so the monomorphised `bitwise_op_slow` closure
    /// and the `fill_pair` widening stop counting against the inlining budget
    /// of the two-word arm above, which is the one the VM executes.
    #[cold]
    #[inline(never)]
    fn bitwise_and_slow(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.bitwise_and(&b);
        }
        let op_bit = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::Zero, _) | (_, LogicBit::Zero) => LogicBit::Zero,
            (LogicBit::One, LogicBit::One) => LogicBit::One,
            _ => LogicBit::X,
        };
        if let Some((a, b, w)) = self.wide_bitwise_pair(other) {
            // A KNOWN 0 on either side forces 0; two known 1s give 1; anything
            // else is x. "known 0" is `!val & !xz`, "known 1" is `val & !xz`.
            let mut r = Self::wide_bitwise_lanes(
                a,
                b,
                w,
                |av, ax, bv, bx| {
                    let zero_out = (!av & !ax) | (!bv & !bx);
                    let one_out = av & !ax & bv & !bx;
                    (one_out, !zero_out & !one_out)
                },
                op_bit,
            );
            r.is_signed = self.is_signed && other.is_signed;
            return r;
        }
        self.bitwise_op_slow(other, op_bit)
    }

    #[inline]
    pub fn bitwise_or(&self, other: &Value) -> Value {
        // §11.8.1 signed result + narrower signed operand sign-extension
        // (issue #2026 #8), mirroring `bitwise_and`.
        if self.is_signed && other.is_signed && self.width != other.width {
            let w = self.width.max(other.width);
            return self.resize(w).bitwise_or(&other.resize(w));
        }
        let rs = self.is_signed && other.is_signed;
        if !self.is_fill && !other.is_fill {
            if let (
                ValueStorage::Inline {
                    val_bits: av,
                    xz_bits: ax,
                },
                ValueStorage::Inline {
                    val_bits: bv,
                    xz_bits: bx,
                },
            ) = (&self.storage, &other.storage)
            {
                let w = self.width.max(other.width);
                if *ax == 0 && *bx == 0 {
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: av | bv,
                            xz_bits: 0,
                        },
                        width: w,
                        is_signed: rs,
                        is_real: false,
                        is_fill: false,
                    };
                }
                let any_xz = ax | bx;
                let result_val = (av | bv) & !any_xz;
                let result_xz = any_xz & !((av & !ax) | (bv & !bx)); // known 1 kills X
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: result_val | ((av & !ax) | (bv & !bx)),
                        xz_bits: result_xz & Self::mask(w),
                    },
                    width: w,
                    is_signed: rs,
                    is_real: false,
                    is_fill: false,
                };
            }
        }
        self.bitwise_or_slow(other)
    }

    /// See `bitwise_and_slow`.
    #[cold]
    #[inline(never)]
    fn bitwise_or_slow(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.bitwise_or(&b);
        }
        let op_bit = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::One, _) | (_, LogicBit::One) => LogicBit::One,
            (LogicBit::Zero, LogicBit::Zero) => LogicBit::Zero,
            _ => LogicBit::X,
        };
        if let Some((a, b, w)) = self.wide_bitwise_pair(other) {
            // A KNOWN 1 on either side forces 1; two known 0s give 0; anything
            // else is x.
            let mut r = Self::wide_bitwise_lanes(
                a,
                b,
                w,
                |av, ax, bv, bx| {
                    let one_out = (av & !ax) | (bv & !bx);
                    let zero_out = !av & !ax & !bv & !bx;
                    (one_out, !one_out & !zero_out)
                },
                op_bit,
            );
            r.is_signed = self.is_signed && other.is_signed;
            return r;
        }
        self.bitwise_op_slow(other, op_bit)
    }

    #[inline]
    pub fn bitwise_xor(&self, other: &Value) -> Value {
        // §11.8.1 signed result + narrower signed operand sign-extension
        // (issue #2026 #8), mirroring `bitwise_and`.
        if self.is_signed && other.is_signed && self.width != other.width {
            let w = self.width.max(other.width);
            return self.resize(w).bitwise_xor(&other.resize(w));
        }
        let rs = self.is_signed && other.is_signed;
        if !self.is_fill && !other.is_fill {
            if let (
                ValueStorage::Inline {
                    val_bits: av,
                    xz_bits: ax,
                },
                ValueStorage::Inline {
                    val_bits: bv,
                    xz_bits: bx,
                },
            ) = (&self.storage, &other.storage)
            {
                let w = self.width.max(other.width);
                let any_xz = ax | bx;
                let result_val = (av ^ bv) & !any_xz;
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: result_val,
                        xz_bits: any_xz & Self::mask(w),
                    },
                    width: w,
                    is_signed: rs,
                    is_real: false,
                    is_fill: false,
                };
            }
        }
        self.bitwise_xor_slow(other)
    }

    /// See `bitwise_and_slow`.
    #[cold]
    #[inline(never)]
    fn bitwise_xor_slow(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.bitwise_xor(&b);
        }
        let op_bit = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::Zero, LogicBit::Zero) | (LogicBit::One, LogicBit::One) => LogicBit::Zero,
            (LogicBit::Zero, LogicBit::One) | (LogicBit::One, LogicBit::Zero) => LogicBit::One,
            _ => LogicBit::X,
        };
        if let Some((a, b, w)) = self.wide_bitwise_pair(other) {
            // Known on BOTH sides gives their xor; any unknown gives x.
            let mut r = Self::wide_bitwise_lanes(
                a,
                b,
                w,
                |av, ax, bv, bx| {
                    let unknown = ax | bx;
                    ((av ^ bv) & !unknown, unknown)
                },
                op_bit,
            );
            r.is_signed = self.is_signed && other.is_signed;
            return r;
        }
        self.bitwise_op_slow(other, op_bit)
    }

    #[inline]
    pub fn bitwise_xnor(&self, other: &Value) -> Value {
        let r = self.bitwise_xor(other);
        r.bitwise_not()
    }

    #[inline]
    pub fn bitwise_not(&self) -> Value {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = Self::mask(self.width);
                Value {
                    storage: ValueStorage::Inline {
                        val_bits: (!val_bits & !xz_bits) & mask,
                        xz_bits: *xz_bits,
                    },
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            ValueStorage::Wide2State(val) => {
                let nw = ValueStorage::wide_nwords(self.width).min(val.len());
                let top = ValueStorage::top_word_mask(self.width);
                let mut out = Vec::with_capacity(nw);
                for (i, &v) in val[..nw].iter().enumerate() {
                    let mut nv = !v;
                    if i + 1 == nw {
                        nv &= top;
                    }
                    out.push(nv);
                }
                Value {
                    storage: ValueStorage::Wide2State(out.into_boxed_slice()),
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            ValueStorage::Wide4State(buf) => {
                let half = buf.len() / 2;
                let (val, xz) = buf.split_at(half);
                let nw = ValueStorage::wide_nwords(self.width).min(half);
                let top = ValueStorage::top_word_mask(self.width);
                let mut out_v = Vec::with_capacity(nw);
                let mut out_x: Option<Vec<u64>> = None;
                for i in 0..nw {
                    let mut nv = !val[i] & !xz[i];
                    let mut nx = xz[i];
                    if i + 1 == nw {
                        nv &= top;
                        nx &= top;
                    }
                    out_v.push(nv);
                    if nx != 0 {
                        let xbuf = out_x.get_or_insert_with(|| vec![0u64; nw]);
                        xbuf[i] = nx;
                    }
                }
                let storage = match out_x {
                    None => ValueStorage::Wide2State(out_v.into_boxed_slice()),
                    Some(xbuf) => {
                        let mut combined = Vec::with_capacity(2 * nw);
                        combined.extend_from_slice(&out_v);
                        combined.extend_from_slice(&xbuf);
                        ValueStorage::Wide4State(combined.into_boxed_slice())
                    }
                };
                Value {
                    storage,
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            ValueStorage::Bytes(bytes) => {
                let nw = ValueStorage::wide_nwords(self.width);
                let top = ValueStorage::top_word_mask(self.width);
                let mut out = Vec::with_capacity(nw);
                for i in 0..nw {
                    let mut nv = !ValueStorage::bytes_word(bytes, i);
                    if i + 1 == nw {
                        nv &= top;
                    }
                    out.push(nv);
                }
                Value {
                    storage: ValueStorage::Wide2State(out.into_boxed_slice()),
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
        }
    }

    #[inline]
    fn wide_bitwise_pair<'v>(
        &'v self,
        other: &'v Value,
    ) -> Option<((&'v [u64], &'v [u64]), (&'v [u64], &'v [u64]), usize)> {
        if self.width != other.width || self.width <= 64 || self.width > Self::MAX_WIDTH {
            return None;
        }
        let w = self.width as usize;
        let nw = ValueStorage::wide_nwords(self.width);
        match (self.storage.wide_planes(), other.storage.wide_planes()) {
            (Some(a), Some(b)) if a.0.len() >= nw && b.0.len() >= nw => Some((a, b, w)),
            _ => None,
        }
    }

    #[inline(always)]
    fn wide_bitwise_lanes(
        a: (&[u64], &[u64]),
        b: (&[u64], &[u64]),
        w: usize,
        op_lanes: impl Fn(u64, u64, u64, u64) -> (u64, u64),
        _op_bit: impl Fn(LogicBit, LogicBit) -> LogicBit,
    ) -> Value {
        let nw = ValueStorage::wide_nwords(w as u32);
        let top = ValueStorage::top_word_mask(w as u32);
        let (av, ax) = a;
        let (bv, bx) = b;
        let mut val = vec![0u64; nw];
        let mut xz: Option<Vec<u64>> = None;
        for i in 0..nw {
            let (mut rv, mut rx) = op_lanes(
                av.get(i).copied().unwrap_or(0),
                ax.get(i).copied().unwrap_or(0),
                bv.get(i).copied().unwrap_or(0),
                bx.get(i).copied().unwrap_or(0),
            );
            if i + 1 == nw {
                rv &= top;
                rx &= top;
            }
            val[i] = rv;
            if rx != 0 {
                let xbuf = xz.get_or_insert_with(|| vec![0u64; nw]);
                xbuf[i] = rx;
            }
        }
        let storage = match xz {
            None => ValueStorage::Wide2State(val.into_boxed_slice()),
            Some(xbuf) => {
                let mut buf = Vec::with_capacity(2 * nw);
                buf.extend_from_slice(&val);
                buf.extend_from_slice(&xbuf);
                ValueStorage::Wide4State(buf.into_boxed_slice())
            }
        };
        Value {
            storage,
            width: w as u32,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    fn bitwise_op_slow(&self, other: &Value, op: impl Fn(LogicBit, LogicBit) -> LogicBit) -> Value {
        let w = self.width.max(other.width) as usize;
        let mut result = Value::zero(w as u32);
        for i in 0..w {
            let a = self.get_bit(i);
            let b = other.get_bit(i);
            result.set_bit(i, op(a, b));
        }
        // §11.8.1 (issue #2026 #8).
        result.is_signed = self.is_signed && other.is_signed;
        result
    }

    /// Per-bit merge following IEEE 1800 §11.4.11 Table 11-21: a bit is known
    /// only where `self` and `other` agree; every other bit becomes X. Used by
    /// the `?:` operator when the condition is X/Z: both branches are evaluated
    /// and combined bitwise.
    #[inline]
    pub fn merge_unknown(&self, other: &Value) -> Value {
        // §11.4.11, Table 7-1: unequal real arms yield the default real
        // value. Equality is numeric after conversion to the result type.
        if self.is_real || other.is_real {
            let a = self.to_f64();
            return Self::from_f64(if a == other.to_f64() { a } else { 0.0 });
        }
        if let Some((a, b, w)) = self.wide_bitwise_pair(other) {
            return Self::wide_bitwise_lanes(
                a,
                b,
                w,
                |av, ax, bv, bx| {
                    let agree = !ax & !bx & !(av ^ bv);
                    (av & agree, !agree)
                },
                |_, _| unreachable!(),
            );
        }
        let w = self.width.max(other.width);
        match (&self.storage, &other.storage) {
            (
                ValueStorage::Inline {
                    val_bits: av,
                    xz_bits: ax,
                },
                ValueStorage::Inline {
                    val_bits: bv,
                    xz_bits: bx,
                },
            ) if w <= 64 => {
                let mask = Self::mask(w);
                let ax = *ax & mask;
                let bx = *bx & mask;
                let av = *av & mask;
                let bv = *bv & mask;
                // Bit is known iff both sides are known and equal.
                let both_known = !ax & !bx & mask;
                let agree = both_known & !(av ^ bv);
                let xz_bits = mask & !agree;
                let val_bits = av & agree;
                Value {
                    storage: ValueStorage::Inline { val_bits, xz_bits },
                    width: w,
                    is_signed: self.is_signed && other.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            _ => {
                let mut result = Value::new(w);
                for i in 0..w as usize {
                    let a = if i < self.width as usize {
                        self.get_bit(i)
                    } else {
                        LogicBit::Zero
                    };
                    let b = if i < other.width as usize {
                        other.get_bit(i)
                    } else {
                        LogicBit::Zero
                    };
                    let bit = match (a, b) {
                        (LogicBit::Zero, LogicBit::Zero) => LogicBit::Zero,
                        (LogicBit::One, LogicBit::One) => LogicBit::One,
                        _ => LogicBit::X,
                    };
                    result.set_bit(i, bit);
                }
                result
            }
        }
    }

    // === Shifts ===

    #[inline]
    pub fn shift_left(&self, amount: &Value) -> Value {
        let amt_u64 = amount.shift_magnitude();
        if amount.has_xz() {
            let mut v = Value::new(self.width);
            v.is_signed = self.is_signed;
            return v;
        }
        // `as u32` used to wrap shift amounts >= 2^32 (e.g. `64'd1 << 32`)
        // to 0, turning an overshift into a no-op instead of the all-zero
        // result a shift by >= width mandates (issue #2026 #7). Compare in
        // u64 and clamp before the storage-specific work, which only ever
        // runs with amt < width.
        if amt_u64 >= self.width as u64 {
            // §11.8.1: a shift result retains the left operand's signedness,
            // even when overshifted to all-zero.
            let mut v = Value::zero(self.width);
            v.is_signed = self.is_signed;
            return v;
        }
        let amt = amt_u64 as u32;
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = Self::mask(self.width);
                if amt >= self.width {
                    let mut v = Value::zero(self.width);
                    v.is_signed = self.is_signed;
                    return v;
                }
                Value {
                    storage: ValueStorage::Inline {
                        val_bits: (val_bits << amt) & mask,
                        xz_bits: (xz_bits << amt) & mask,
                    },
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            _ => {
                let mut result = Value::zero(self.width);
                // IEEE 1800 §11.4.10: move both planes and zero-fill vacated bits.
                result.copy_bits_from(
                    amt as usize,
                    self,
                    0,
                    self.width.saturating_sub(amt) as usize,
                );
                // The result has the left operand's type, as the inline arm.
                result.is_signed = self.is_signed;
                result
            }
        }
    }

    #[inline]
    pub fn shift_right(&self, amount: &Value) -> Value {
        let amt_u64 = amount.shift_magnitude();
        if amount.has_xz() {
            let mut v = Value::new(self.width);
            v.is_signed = self.is_signed;
            return v;
        }
        // Overshift by >= width yields all zeros for a logical right shift;
        // compare in u64 so a shift amount >= 2^32 isn't truncated (issue
        // #2026 #7).
        if amt_u64 >= self.width as u64 {
            let mut v = Value::zero(self.width);
            v.is_signed = self.is_signed;
            return v;
        }
        let amt = amt_u64 as u32;
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if amt >= self.width {
                    return Value::zero(self.width);
                }
                Value {
                    storage: ValueStorage::Inline {
                        val_bits: val_bits >> amt,
                        xz_bits: xz_bits >> amt,
                    },
                    width: self.width,
                    is_signed: self.is_signed,
                    is_real: false,
                    is_fill: false,
                }
            }
            _ => {
                let mut result = Value::zero(self.width);
                result.copy_bits_from(
                    0,
                    self,
                    amt as usize,
                    self.width.saturating_sub(amt) as usize,
                );
                result.is_signed = self.is_signed;
                result
            }
        }
    }

    /// IEEE 1800-2017 §11.4.10: `>>>` fills with the sign bit ONLY when the left
    /// operand is signed. On an unsigned operand it is a plain logical shift —
    /// filling with the MSB there silently corrupts the high bits.
    #[inline]
    pub fn arith_shift_right(&self, amount: &Value) -> Value {
        if !self.is_signed {
            return self.shift_right(amount);
        }
        let amt_u64 = amount.shift_magnitude();
        if amount.has_xz() {
            let mut result = Value::new(self.width);
            result.is_signed = true;
            return result;
        }
        // For an arithmetic shift any amount >= width produces full sign
        // replication, so clamp to width (as u32) without losing the
        // overshift outcome. The `>= width` branches below then fire.
        let amt = amt_u64.min(self.width as u64) as u32;
        let sign = self.get_bit(self.width.saturating_sub(1) as usize);
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if amt >= self.width {
                    return if sign == LogicBit::One {
                        let mask = Self::mask(self.width);
                        Value {
                            storage: ValueStorage::Inline {
                                val_bits: mask,
                                xz_bits: 0,
                            },
                            width: self.width,
                            is_signed: true,
                            is_real: false,
                            is_fill: false,
                        }
                    } else {
                        // §11.4.10: an overshift replicates X/Z too and
                        // retains the signed left operand's type.
                        let mask = Self::mask(self.width);
                        Value {
                            storage: ValueStorage::Inline {
                                val_bits: if sign == LogicBit::Z { mask } else { 0 },
                                xz_bits: if sign.is_known() { 0 } else { mask },
                            },
                            width: self.width,
                            is_signed: true,
                            is_real: false,
                            is_fill: false,
                        }
                    };
                }
                let shifted_val = val_bits >> amt;
                let shifted_xz = xz_bits >> amt;
                if sign == LogicBit::One && self.width > 0 {
                    let mask = Self::mask(self.width);
                    let ext = mask & !Self::mask(self.width - amt);
                    Value {
                        storage: ValueStorage::Inline {
                            val_bits: shifted_val | ext,
                            xz_bits: shifted_xz,
                        },
                        width: self.width,
                        is_signed: true,
                        is_real: false,
                        is_fill: false,
                    }
                } else if !sign.is_known() && self.width > 0 {
                    // §11.4.10: arithmetic filling copies the four-state
                    // sign bit, rather than treating X/Z as known zero.
                    let ext = Self::mask(self.width) & !Self::mask(self.width - amt);
                    Value {
                        storage: ValueStorage::Inline {
                            val_bits: shifted_val | if sign == LogicBit::Z { ext } else { 0 },
                            xz_bits: shifted_xz | ext,
                        },
                        width: self.width,
                        is_signed: true,
                        is_real: false,
                        is_fill: false,
                    }
                } else {
                    Value {
                        storage: ValueStorage::Inline {
                            val_bits: shifted_val,
                            xz_bits: shifted_xz,
                        },
                        width: self.width,
                        is_signed: self.is_signed,
                        is_real: false,
                        is_fill: false,
                    }
                }
            }
            _ => {
                let mut result = Value {
                    storage: ValueStorage::wide_filled(self.width, sign),
                    width: self.width,
                    is_signed: true,
                    is_real: false,
                    is_fill: false,
                };
                if amt < self.width {
                    result.copy_bits_from(0, self, amt as usize, (self.width - amt) as usize);
                }
                result
            }
        }
    }

    // === Comparison ===

    /// The non-negative magnitude of `self` as a shift amount, collapsing any
    /// set bit at position >= 64 to `u64::MAX`. A shift amount that huge is an
    /// overshift for any realistic (<= 2^32) width; callers only need "at least
    /// u64::MAX". High stored X/Z bits are ignored because the calling shift
    /// methods return the all-X result for any X/Z amount *before* reaching
    /// here. (issue #2026 #7: `to_u64()` truncates amounts wider than 64 bits,
    /// e.g. `128'd1 << 64` read as shift amount 0 instead of an overshift.)
    fn shift_magnitude(&self) -> u64 {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => val_bits & !xz_bits,
            ValueStorage::Wide2State(w) => {
                for &v in &w[1..] {
                    if v != 0 {
                        return u64::MAX;
                    }
                }
                w.first().copied().unwrap_or(0)
            }
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                let (val, xz) = buf.split_at(n);
                for (i, v) in val.iter().enumerate().skip(1) {
                    if v & !xz[i] != 0 {
                        return u64::MAX;
                    }
                }
                val.first().copied().unwrap_or(0) & !xz.first().copied().unwrap_or(0)
            }
            ValueStorage::Bytes(bytes) => {
                // bytes[0] is MSB (big-endian); the low 64 bits are the last
                // 8 bytes. Any set byte above them means magnitude >= 2^64.
                let low = bytes.len().saturating_sub(8);
                for &b in &bytes[..low] {
                    if b != 0 {
                        return u64::MAX;
                    }
                }
                ValueStorage::bytes_word(bytes, 0)
            }
        }
    }
    #[inline]
    pub fn is_equal(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.is_equal(&b);
        }
        if self.is_real || other.is_real {
            return Value::from_u64((self.to_f64() == other.to_f64()) as u64, 1);
        }
        if self.has_xz() || other.has_xz() {
            // IEEE 1800: == returns X only when ambiguous.
            // If any position has both bits known and they differ -> 0.
            let w = self.width.max(other.width) as usize;
            // Two zero-width values (e.g. empty strings) are always equal
            // regardless of internal X/Z bits in the storage.  Class-property
            // string fields may have spurious X bits after allocation even
            // when logically empty (width 0).
            if w == 0 {
                return Value::from_u64(1, 1);
            }
            // §11.6.1: the comparison is signed only when BOTH operands are
            // signed; if either is unsigned the propagated type is unsigned and
            // the narrower operand is ZERO-extended. Extending by each
            // operand's OWN signedness made `byte b = 8'hfe; b == 32'hfe`
            // false (b sign-extended to 0xFFFFFFFE). Mirrors `case_eq_slow`.
            let both_signed_x = self.is_signed && other.is_signed;
            let sign_a = both_signed_x && (self.width as usize) < w;
            let sign_b = both_signed_x && (other.width as usize) < w;
            let top_a = if self.width > 0 {
                self.get_bit((self.width - 1) as usize)
            } else {
                LogicBit::Zero
            };
            let top_b = if other.width > 0 {
                other.get_bit((other.width - 1) as usize)
            } else {
                LogicBit::Zero
            };
            // SWAR fast path (issue #2026 Part 2.1): equal-width operands, both
            // stored in the inline 64-bit word. No sign/zero extension is needed
            // (widths match), so the X/0 result over the whole width is a purely
            // bit-parallel function of the val/xz masks. Falls through to the
            // per-bit loop whenever the widths or storage shapes differ.
            if self.width == other.width
                && self.width <= 64
                && self.is_fill == other.is_fill
            {
                let mask = if self.width == 64 {
                    u64::MAX
                } else {
                    (1u64 << self.width as usize) - 1
                };
                if let (
                    ValueStorage::Inline {
                        val_bits: va,
                        xz_bits: xa,
                    },
                    ValueStorage::Inline {
                        val_bits: vb,
                        xz_bits: xb,
                    },
                ) = (&self.storage, &other.storage)
                {
                    let va = va & mask;
                    let xa = xa & mask;
                    let vb = vb & mask;
                    let xb = xb & mask;
                    // Any bit where BOTH are known and differ -> definite 0.
                    let differ = !xa & !xb & (va ^ vb);
                    if differ != 0 {
                        return Value::from_u64(0, 1);
                    }
                    // No known mismatch; any unknown bit -> X.
                    if (xa | xb) != 0 {
                        return Value::new(1);
                    }
                    return Value::from_u64(1, 1);
                }
            }
            for i in 0..w {
                let a = if i < self.width as usize {
                    self.get_bit(i)
                } else if sign_a {
                    top_a
                } else {
                    LogicBit::Zero
                };
                let b = if i < other.width as usize {
                    other.get_bit(i)
                } else if sign_b {
                    top_b
                } else {
                    LogicBit::Zero
                };
                let a_known = matches!(a, LogicBit::Zero | LogicBit::One);
                let b_known = matches!(b, LogicBit::Zero | LogicBit::One);
                if a_known && b_known && a != b {
                    return Value::from_u64(0, 1);
                }
            }
            return Value::new(1);
        }
        // §11.4.5: an operand wider than 64 bits is compared in full —
        // `to_u64` reads only the low word, so two wide values differing
        // above bit 63 compared equal.
        if self.width > 64 || other.width > 64 {
            return Value::from_u64(
                (self.wide_cmp(other) == std::cmp::Ordering::Equal) as u64,
                1,
            );
        }
        // §11.6.1/§11.8.2: the expression is signed only when BOTH operands
        // are signed. Sign-extending whenever EITHER was signed made a signed
        // narrow operand compare as negative against a wider unsigned one
        // (`byte b = 8'hfe; b == 32'hfe` was false; the reference gives true).
        if self.width != other.width {
            let w = self.width.max(other.width);
            let both_signed = self.is_signed && other.is_signed;
            let widen = |v: &Value| -> Value {
                if both_signed {
                    v.resize(w)
                } else {
                    let mut u = v.clone();
                    u.is_signed = false;
                    u.resize(w)
                }
            };
            let (a, b) = (widen(self), widen(other));
            if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64()) {
                return Value::from_u64((x == y) as u64, 1);
            }
            // Wider than 64 bits: compare bit by bit rather than through the
            // `to_u64().unwrap_or(0)` fallback, which made two DIFFERENT wide
            // values of unequal width compare equal (both read back as 0).
            for i in 0..w as usize {
                if a.get_bit(i) != b.get_bit(i) {
                    return Value::from_u64(0, 1);
                }
            }
            return Value::from_u64(1, 1);
        }
        let eq = self.to_u64().unwrap_or(0) == other.to_u64().unwrap_or(0);
        Value::from_u64(eq as u64, 1)
    }

    #[inline]
    pub fn is_not_equal(&self, other: &Value) -> Value {
        let eq = self.is_equal(other);
        match eq.get_bit(0) {
            LogicBit::Zero => Value::from_u64(1, 1),
            LogicBit::One => Value::from_u64(0, 1),
            _ => Value::new(1),
        }
    }

    #[inline(always)]
    pub fn case_eq(&self, other: &Value) -> Value {
        // Nearly every dynamic case comparison in RTL is an inline value.
        // Compare its packed 4-state encoding a word at a time instead of
        // dispatching get_bit() for every bit. Preserve the LRM's signed
        // extension rule, including replication of an X/Z sign bit.
        if !self.is_fill && !other.is_fill {
            if let (Some((mut av, mut ax)), Some((mut bv, mut bx))) =
                (self.inline_bits(), other.inline_bits())
            {
                let w = self.width.max(other.width);
                let mask = Self::mask(w);
                if self.is_signed && other.is_signed {
                    if self.width > 0 && self.width < w {
                        let ext = mask & !Self::mask(self.width);
                        let sign = 1u64 << (self.width - 1);
                        if av & sign != 0 {
                            av |= ext;
                        }
                        if ax & sign != 0 {
                            ax |= ext;
                        }
                    }
                    if other.width > 0 && other.width < w {
                        let ext = mask & !Self::mask(other.width);
                        let sign = 1u64 << (other.width - 1);
                        if bv & sign != 0 {
                            bv |= ext;
                        }
                        if bx & sign != 0 {
                            bx |= ext;
                        }
                    }
                }
                let equal = (av & mask) == (bv & mask) && (ax & mask) == (bx & mask);
                return Value::from_u64(equal as u64, 1);
            }
        }
        self.case_eq_slow(other)
    }

    fn case_eq_words(&self, other: &Value, mode: u8) -> Value {
        if let Some((a, b)) = self.case_fill_pair(other) {
            return match mode {
                0 => a.case_eq(&b),
                1 => a.casez_eq(&b),
                _ => a.casex_eq(&b),
            };
        }
        let w = self.width.max(other.width) as usize;
        if w == 0 {
            return Value::from_u64(1, 1);
        }
        let both_signed = self.is_signed && other.is_signed;
        let ext_of = |v: &Value| -> (u64, u64) {
            if both_signed && (v.width as usize) < w && v.width > 0 {
                let c = v.get_bit_code((v.width - 1) as usize);
                (
                    0u64.wrapping_sub((c & 1) as u64),
                    0u64.wrapping_sub(((c >> 1) & 1) as u64),
                )
            } else {
                (0, 0)
            }
        };
        let (a_ext_v, a_ext_x) = ext_of(self);
        let (b_ext_v, b_ext_x) = ext_of(other);
        let sw = self.width as usize;
        let ow = other.width as usize;
        let slice_ext = |val: &Value, vw: usize, ext_v: u64, ext_x: u64, pos: usize, n: usize, m: u64| {
            if pos >= vw {
                (ext_v & m, ext_x & m)
            } else if pos + n <= vw {
                val.slice_bits_swar(pos, n)
            } else {
                let have = vw - pos;
                let (sv, sx) = val.slice_bits_swar(pos, have);
                let hi_mask = m & !((1u64 << have) - 1);
                (sv | (ext_v & hi_mask), sx | (ext_x & hi_mask))
            }
        };
        let mut pos = 0usize;
        while pos < w {
            let n = (w - pos).min(64);
            let m = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
            let (av, ax) = slice_ext(self, sw, a_ext_v, a_ext_x, pos, n, m);
            let (bv, bx) = slice_ext(other, ow, b_ext_v, b_ext_x, pos, n, m);
            let wild = match mode {
                1 => (av & ax) | (bv & bx),
                2 => ax | bx,
                _ => 0,
            };
            if (((av ^ bv) | (ax ^ bx)) & !wild & m) != 0 {
                return Value::from_u64(0, 1);
            }
            pos += n;
        }
        Value::from_u64(1, 1)
    }

    #[cold]
    #[inline(never)]
    fn case_eq_slow(&self, other: &Value) -> Value {
        self.case_eq_words(other, 0)
    }

    #[inline]
    pub fn case_neq(&self, other: &Value) -> Value {
        let eq = self.case_eq(other);
        if eq.to_u64() == Some(1) {
            Value::from_u64(0, 1)
        } else {
            Value::from_u64(1, 1)
        }
    }

    /// casez wildcard equality (IEEE 1800 §12.5.1): Z bits (also written
    /// `?` in literals — both lex to LogicBit::Z) on either side are
    /// treated as don't-care positions and always match.
    #[inline]
    pub fn casez_eq(&self, other: &Value) -> Value {
        // `wildcard_mask` = Z on either side: Z is the only code with both the
        // value and the xz bit set. See `case_wildcard_operands`.
        if let Some((av, ax, bv, bx, m)) = self.case_wildcard_operands(other) {
            let wild = (av & ax) | (bv & bx);
            return Self::case_wildcard_result(av, ax, bv, bx, wild, m);
        }
        self.casez_eq_slow(other)
    }

    #[cold]
    #[inline(never)]
    fn casez_eq_slow(&self, other: &Value) -> Value {
        self.case_eq_words(other, 1)
    }

    /// casex wildcard equality: X and Z bits on either side are
    /// treated as don't-care.
    #[inline]
    pub fn casex_eq(&self, other: &Value) -> Value {
        // `wildcard_mask` = X or Z on either side, i.e. simply "the xz bit is
        // set" — X and Z are exactly the two codes with `xz = 1`.
        if let Some((av, ax, bv, bx, m)) = self.case_wildcard_operands(other) {
            let wild = ax | bx;
            return Self::case_wildcard_result(av, ax, bv, bx, wild, m);
        }
        self.casex_eq_slow(other)
    }

    #[cold]
    #[inline(never)]
    fn casex_eq_slow(&self, other: &Value) -> Value {
        self.case_eq_words(other, 2)
    }

    /// Shared entry test for the `casez`/`casex` bit-algebra fast paths.
    ///
    /// Returns `(a_val, a_xz, b_val, b_xz, compare_mask)` when BOTH operands
    /// are ordinary inline (≤64-bit) values, which is what every dynamic
    /// `casez`/`casex` arm in RTL actually is. Each operand's words are masked
    /// to its OWN width first, reproducing `get_bit`'s "reads Zero past
    /// `width`" rule (neither wildcard comparison sign-extends — the per-bit
    /// loops call `get_bit` for the full `max(width)` range regardless of
    /// signedness). `compare_mask` covers `max(width)` bits.
    #[inline(always)]
    fn case_wildcard_operands(&self, other: &Value) -> Option<(u64, u64, u64, u64, u64)> {
        if self.is_fill || other.is_fill || self.width > 64 || other.width > 64 {
            return None;
        }
        let (av, ax) = self.inline_bits()?;
        let (bv, bx) = other.inline_bits()?;
        let am = Self::mask(self.width);
        let bm = Self::mask(other.width);
        let (mut av, mut ax) = (av & am, ax & am);
        let (mut bv, mut bx) = (bv & bm, bx & bm);
        let w = self.width.max(other.width);
        let m = Self::mask(w);
        // §11.6.1 as applied by §12.5: operands of unequal width extend to
        // the common width, sign-replicated only when BOTH are signed. The
        // sign bit is replicated in both planes, so an X/Z sign bit extends
        // as X/Z — for casez that turns a Z sign bit into wildcard fill,
        // exactly what the per-bit reference loop produces.
        if self.is_signed && other.is_signed {
            if self.width > 0 && self.width < w {
                let ext = m & !am;
                let sign = 1u64 << (self.width - 1);
                if av & sign != 0 {
                    av |= ext;
                }
                if ax & sign != 0 {
                    ax |= ext;
                }
            }
            if other.width > 0 && other.width < w {
                let ext = m & !bm;
                let sign = 1u64 << (other.width - 1);
                if bv & sign != 0 {
                    bv |= ext;
                }
                if bx & sign != 0 {
                    bx |= ext;
                }
            }
        }
        Some((av, ax, bv, bx, m))
    }

    /// The per-bit loops keep a position when it is a wildcard on either side
    /// and otherwise demand an exact 4-state match, i.e. the result is 1 iff no
    /// non-wildcard position differs in EITHER of the two encoding planes.
    #[inline(always)]
    fn case_wildcard_result(av: u64, ax: u64, bv: u64, bx: u64, wild: u64, mask: u64) -> Value {
        let differs = ((av ^ bv) | (ax ^ bx)) & !wild & mask;
        Value::from_u64((differs == 0) as u64, 1)
    }

    /// SV §11.4.6 wildcard equality (`==?`). X/Z bits in *either*
    /// operand are wildcards (always match) — LRM 1800-2017 explicitly
    /// says "either operand". A hard mismatch on a non-wildcard bit
    /// forces the result to 0; otherwise the result is 1.
    pub fn wildcard_eq(&self, other: &Value) -> Value {
        if let Some((lhs, rhs)) = self.fill_pair(other) {
            return lhs.wildcard_eq(&rhs);
        }
        // SV §11.4.6: only x/z bits in the RIGHT operand (the pattern) are
        // wildcards (don't-cares). An x/z in the LEFT operand at a non-masked
        // position is NOT a wildcard — it makes the result x, unless some
        // other position definitely mismatches (which forces 0).
        let w = self.width.max(other.width) as usize;
        // §11.4.6 extends operands like the equality operators: sign-replicate
        // only when BOTH are signed (an X/Z sign bit replicates as itself).
        let both_signed = self.is_signed && other.is_signed;
        let sign_l = both_signed && (self.width as usize) < w;
        let sign_r = both_signed && (other.width as usize) < w;
        let top_l = if self.width > 0 {
            self.get_bit((self.width - 1) as usize)
        } else {
            LogicBit::Zero
        };
        let top_r = if other.width > 0 {
            other.get_bit((other.width - 1) as usize)
        } else {
            LogicBit::Zero
        };
        // SWAR fast path (issue #2026 Part 2.1): equal-width operands stored in
        // the inline word. Right-operand X/Z are wildcards (excluded); a left
        // unknown at a non-wildcard position => saw_unknown; any known mismatch
        // => 0. Falls through when widths or storage shapes differ.
        if self.width == other.width && self.width <= 64 && self.is_fill == other.is_fill
        {
            let mask = if self.width == 64 {
                u64::MAX
            } else {
                (1u64 << self.width as usize) - 1
            };
            if let (
                ValueStorage::Inline {
                    val_bits: va,
                    xz_bits: xa,
                },
                ValueStorage::Inline {
                    val_bits: vb,
                    xz_bits: xb,
                },
            ) = (&self.storage, &other.storage)
            {
                let va = va & mask;
                let xa = xa & mask;
                let vb = vb & mask;
                let xb = xb & mask;
                // Right known (non-wildcard) and both known and differ -> 0.
                let differ = !xb & !xa & (va ^ vb);
                if differ != 0 {
                    return Value::from_u64(0, 1);
                }
                // Right known but left unknown -> saw_unknown -> X.
                let saw = !xb & xa;
                if saw != 0 {
                    return Value::new(1);
                }
                return Value::from_u64(1, 1);
            }
        }
        let mut saw_unknown = false;
        for i in 0..w {
            let l = if i < self.width as usize {
                self.get_bit(i)
            } else if sign_l {
                top_l
            } else {
                LogicBit::Zero
            };
            let r = if i < other.width as usize {
                other.get_bit(i)
            } else if sign_r {
                top_r
            } else {
                LogicBit::Zero
            };
            if matches!(r, LogicBit::X | LogicBit::Z) {
                continue; // wildcard position — excluded from comparison
            }
            if matches!(l, LogicBit::X | LogicBit::Z) {
                saw_unknown = true; // unknown here, but keep scanning for a 0
                continue;
            }
            if l != r {
                return Value::from_u64(0, 1);
            }
        }
        if saw_unknown {
            Value::new(1) // 1-bit x
        } else {
            Value::from_u64(1, 1)
        }
    }

    /// SV §11.4.6 wildcard inequality (`!=?`) — `wildcard_eq` inverted;
    /// X stays X.
    pub fn wildcard_ne(&self, other: &Value) -> Value {
        match self.wildcard_eq(other).get_bit(0) {
            LogicBit::Zero => Value::from_u64(1, 1),
            LogicBit::One => Value::from_u64(0, 1),
            _ => Value::new(1),
        }
    }

    #[inline]
    pub fn less_than(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.less_than(&b);
        }
        // §11.4.4, §6.12.1: convert to real (X/Z bits become zero)
        // before applying the integral-only unknown-operand rule.
        if self.is_real || other.is_real {
            return Value::from_u64((self.to_f64() < other.to_f64()) as u64, 1);
        }
        if self.has_xz() || other.has_xz() {
            return Value::new(1);
        }
        if self.width > 64 || other.width > 64 {
            return Value::from_u64((self.wide_cmp(other) == std::cmp::Ordering::Less) as u64, 1);
        }
        // Per IEEE 1364-2005 §5.5.1 (preserved through SystemVerilog): if
        // EITHER operand is unsigned, the relational comparison is unsigned.
        // Only when BOTH operands are signed do we use signed compare.
        if self.is_signed && other.is_signed {
            let a = self.to_i64().unwrap_or(0);
            let b = other.to_i64().unwrap_or(0);
            Value::from_u64((a < b) as u64, 1)
        } else {
            let a = self.to_u64().unwrap_or(0);
            let b = other.to_u64().unwrap_or(0);
            Value::from_u64((a < b) as u64, 1)
        }
    }

    #[inline]
    pub fn less_equal(&self, other: &Value) -> Value {
        if let Some((a, b)) = self.fill_pair(other) {
            return a.less_equal(&b);
        }
        // §11.4.4, §6.12.1: convert to real (X/Z bits become zero)
        // before applying the integral-only unknown-operand rule.
        if self.is_real || other.is_real {
            return Value::from_u64((self.to_f64() <= other.to_f64()) as u64, 1);
        }
        if self.has_xz() || other.has_xz() {
            return Value::new(1);
        }
        if self.width > 64 || other.width > 64 {
            return Value::from_u64(
                (self.wide_cmp(other) != std::cmp::Ordering::Greater) as u64,
                1,
            );
        }
        if self.is_signed && other.is_signed {
            Value::from_u64(
                (self.to_i64().unwrap_or(0) <= other.to_i64().unwrap_or(0)) as u64,
                1,
            )
        } else {
            Value::from_u64(
                (self.to_u64().unwrap_or(0) <= other.to_u64().unwrap_or(0)) as u64,
                1,
            )
        }
    }

    #[inline]
    pub fn greater_than(&self, other: &Value) -> Value {
        other.less_than(self)
    }
    #[inline]
    pub fn greater_equal(&self, other: &Value) -> Value {
        other.less_equal(self)
    }

    // === Logic ===

    /// `#[inline]` on the logic operators and on `is_nonzero`: with
    /// `lto = false` a `logic_and` in the VM was three cross-crate calls
    /// (`logic_and` + two `is_nonzero`) for what is, on inline storage,
    /// four ALU ops per operand.
    #[inline]
    pub fn logic_and(&self, other: &Value) -> Value {
        let a = self.is_nonzero();
        let b = other.is_nonzero();
        match (a, b) {
            (Some(true), Some(true)) => Value::from_u64(1, 1),
            (Some(false), _) | (_, Some(false)) => Value::from_u64(0, 1),
            _ => Value::new(1),
        }
    }

    #[inline]
    pub fn logic_or(&self, other: &Value) -> Value {
        let a = self.is_nonzero();
        let b = other.is_nonzero();
        match (a, b) {
            (Some(true), _) | (_, Some(true)) => Value::from_u64(1, 1),
            (Some(false), Some(false)) => Value::from_u64(0, 1),
            _ => Value::new(1),
        }
    }

    #[inline]
    pub fn logic_not(&self) -> Value {
        match self.is_nonzero() {
            Some(true) => Value::from_u64(0, 1),
            Some(false) => Value::from_u64(1, 1),
            None => Value::new(1),
        }
    }

    /// Logical implication `->` (IEEE 1800-2017 §11.4.7). `a -> b` is
    /// `!a || b`: definite-false left or definite-true right yields 1;
    /// true-left & false-right yields 0; otherwise X.
    pub fn logic_impl(&self, other: &Value) -> Value {
        match (self.is_nonzero(), other.is_nonzero()) {
            (Some(false), _) | (_, Some(true)) => Value::from_u64(1, 1),
            (Some(true), Some(false)) => Value::from_u64(0, 1),
            _ => Value::new(1),
        }
    }

    /// Logical equivalence `<->` (IEEE 1800-2017 §11.4.7). 1 when both
    /// sides reduce to the same bool, 0 when they disagree, X if either
    /// side is unknown.
    pub fn logic_equiv(&self, other: &Value) -> Value {
        match (self.is_nonzero(), other.is_nonzero()) {
            (Some(x), Some(y)) => Value::from_u64((x == y) as u64, 1),
            _ => Value::new(1),
        }
    }

    /// Returns Some(true) if nonzero, Some(false) if zero, None if contains X/Z.
    #[inline]
    pub fn is_nonzero(&self) -> Option<bool> {
        if self.is_real {
            return Some(self.to_f64() != 0.0);
        }
        // Matches a reference simulator's reduce-to-bool (NetEBLogic, eval_tree.cc):
        // a *definite* 1 anywhere makes the value truthy even if other
        // bits are X/Z. Only return None (unknown) when there are X/Z
        // bits and no definite 1 — i.e. the truth could still go either
        // way. Returning None on *any* X/Z over-propagates X through
        // `&&` / `||` / `!` / `->` / `<->`.
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                // A bit is a definite 1 where val=1 and xz=0.
                if *val_bits & !*xz_bits != 0 {
                    Some(true)
                } else if *xz_bits != 0 {
                    None
                } else {
                    Some(false)
                }
            }
            ValueStorage::Wide2State(val) => {
                if val.iter().any(|&w| w != 0) {
                    Some(true)
                } else {
                    Some(false)
                }
            }
            ValueStorage::Bytes(bytes) => Some(bytes.iter().any(|&b| b != 0)),
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                if val.iter().zip(xz).any(|(&v, &x)| (v & !x) != 0) {
                    Some(true)
                } else if xz.iter().any(|&x| x != 0) {
                    None
                } else {
                    Some(false)
                }
            }
        }
    }

    // === Reduction ===

    /// The live (value, xz) plane words of a `Wide` value, LSB word first,
    /// with any bits at or above `nbits` in the top word cleared.
    #[inline]
    fn wide_words<'a>(
        val: &'a [u64],
        xz: &'a [u64],
        nbits: u32,
    ) -> impl Iterator<Item = (u64, u64)> + 'a {
        let n = ValueStorage::wide_nwords(nbits);
        let top = ValueStorage::top_word_mask(nbits);
        (0..n).map(move |i| {
            let m = if i + 1 == n { top } else { u64::MAX };
            (
                val.get(i).copied().unwrap_or(0) & m,
                xz.get(i).copied().unwrap_or(0) & m,
            )
        })
    }

    #[inline]
    pub fn reduce_and(&self) -> Value {
        // §11.4.8 (Table 11-13): a known 0 bit forces the result to 0 even in
        // the presence of X/Z. Only when NO bit is 0 does an X/Z make the
        // result X; all-ones gives 1. (Previously an X/Z short-circuited to X
        // before the 0-check, so `&4'b1x0z` wrongly gave x instead of 0.)
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = Self::mask(self.width);
                // A bit is a known 0 when both its value and xz bits are clear.
                if (!*val_bits & !*xz_bits & mask) != 0 {
                    Value::from_u64(0, 1)
                } else if *xz_bits & mask != 0 {
                    Value::new(1)
                } else {
                    Value::from_u64(1, 1)
                }
            }
            ValueStorage::Wide2State(val) => {
                let n = ValueStorage::wide_nwords(self.width);
                let top = ValueStorage::top_word_mask(self.width);
                for (i, (v, _)) in Self::wide_words(val, &[], self.width).enumerate() {
                    let m = if i + 1 == n { top } else { u64::MAX };
                    if !v & m != 0 {
                        return Value::from_u64(0, 1);
                    }
                }
                Value::from_u64(1, 1)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                // Word-wise over both planes: a known 0 is `!v & !x` within
                // the live mask of each word.
                let n = ValueStorage::wide_nwords(self.width);
                let top = ValueStorage::top_word_mask(self.width);
                let mut any_x = false;
                for (i, (v, x)) in Self::wide_words(val, xz, self.width).enumerate() {
                    let m = if i + 1 == n { top } else { u64::MAX };
                    if !v & !x & m != 0 {
                        return Value::from_u64(0, 1);
                    }
                    any_x |= x != 0;
                }
                if any_x {
                    Value::new(1)
                } else {
                    Value::from_u64(1, 1)
                }
            }
            ValueStorage::Bytes(bytes) => {
                if self.width as usize == bytes.len() * 8 {
                    Value::from_u64(bytes.iter().all(|&b| b == 0xff) as u64, 1)
                } else {
                    let words = ValueStorage::bytes_to_words(bytes, self.width);
                    let n = ValueStorage::wide_nwords(self.width);
                    let top = ValueStorage::top_word_mask(self.width);
                    for (i, (v, _)) in Self::wide_words(&words, &[], self.width).enumerate() {
                        let m = if i + 1 == n { top } else { u64::MAX };
                        if !v & m != 0 {
                            return Value::from_u64(0, 1);
                        }
                    }
                    Value::from_u64(1, 1)
                }
            }
        }
    }

    #[inline]
    pub fn reduce_or(&self) -> Value {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = Self::mask(self.width);
                if (*val_bits & !xz_bits & mask) != 0 {
                    Value::from_u64(1, 1)
                } else if *xz_bits & mask != 0 {
                    Value::new(1)
                } else {
                    Value::from_u64(0, 1)
                }
            }
            ValueStorage::Wide2State(val) => {
                for (v, _) in Self::wide_words(val, &[], self.width) {
                    if v != 0 {
                        return Value::from_u64(1, 1);
                    }
                }
                Value::from_u64(0, 1)
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let mut any_x = false;
                for (v, x) in Self::wide_words(val, xz, self.width) {
                    if v & !x != 0 {
                        return Value::from_u64(1, 1);
                    }
                    any_x |= x != 0;
                }
                if any_x {
                    Value::new(1)
                } else {
                    Value::from_u64(0, 1)
                }
            }
            ValueStorage::Bytes(bytes) => {
                if self.width as usize == bytes.len() * 8 {
                    Value::from_u64(bytes.iter().any(|&b| b != 0) as u64, 1)
                } else {
                    let words = ValueStorage::bytes_to_words(bytes, self.width);
                    for (v, _) in Self::wide_words(&words, &[], self.width) {
                        if v != 0 {
                            return Value::from_u64(1, 1);
                        }
                    }
                    Value::from_u64(0, 1)
                }
            }
        }
    }

    /// §11.4.9: the parity of EVERY bit; any X/Z bit makes it x. The old
    /// form parity-counted `to_u64()`, which a `Wide` value cannot give, so
    /// every bit above 63 was dropped (`^(128'h1 << 64)` was 0).
    #[inline]
    pub fn reduce_xor(&self) -> Value {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let mask = Self::mask(self.width);
                if *xz_bits & mask != 0 {
                    Value::new(1)
                } else {
                    Value::from_u64(((*val_bits & mask).count_ones() & 1) as u64, 1)
                }
            }
            ValueStorage::Wide2State(val) => Self::reduce_xor_wide(val, &[], self.width),
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                Self::reduce_xor_wide(val, xz, self.width)
            }
            ValueStorage::Bytes(bytes) => {
                if self.width as usize == bytes.len() * 8 {
                    let ones: u32 = bytes.iter().map(|b| b.count_ones()).sum();
                    Value::from_u64((ones & 1) as u64, 1)
                } else {
                    let words = ValueStorage::bytes_to_words(bytes, self.width);
                    Self::reduce_xor_wide(&words, &[], self.width)
                }
            }
        }
    }

    // Keep the word loop out of callers that reduce mostly inline values.
    #[inline(never)]
    fn reduce_xor_wide(val: &[u64], xz: &[u64], nbits: u32) -> Value {
        let mut ones = 0u32;
        for (v, x) in Self::wide_words(val, xz, nbits) {
            if x != 0 {
                return Value::new(1);
            }
            ones ^= v.count_ones() & 1;
        }
        Value::from_u64(ones as u64, 1)
    }

    #[inline(always)]
    fn wire_resolve_word(av: u64, ax: u64, bv: u64, bx: u64) -> (u64, u64) {
        let az = av & ax;
        let bz = bv & bx;
        let ov = (az & bv) | (bz & av) | ((av & !ax) & (bv & !bx));
        let ox = (az & bx) | (bz & ax) | ((!az) & (!bz) & (ax | bx | (av ^ bv)));
        (ov, ox)
    }

    #[inline(always)]
    fn wired_logic_word(av: u64, ax: u64, bv: u64, bx: u64, is_and: bool) -> (u64, u64) {
        let (rv, rx) = Self::wire_resolve_word(av, ax, bv, bx);
        if is_and {
            let ctrl = ((!av) & (!ax)) | ((!bv) & (!bx));
            (rv & !ctrl, rx & !ctrl)
        } else {
            let ctrl = (av & (!ax)) | (bv & (!bx));
            (rv | ctrl, rx & !ctrl)
        }
    }

    #[inline(always)]
    fn wire_resolve_pull_word(sv: u64, sx: u64, wv: u64, wx: u64) -> (u64, u64) {
        let sz = sv & sx;
        ((sz & wv) | ((!sz) & sv), (sz & wx) | ((!sz) & sx))
    }

    #[inline(always)]
    fn tranif_uncertain_word(mv: u64, mx: u64, ov: u64, ox: u64) -> (u64, u64) {
        let same = !(mv ^ ov) & !(mx ^ ox);
        (same & mv, (same & mx) | !same)
    }

    #[inline(always)]
    fn word_planes_zero_padded(&self, wi: usize, target_w: u32) -> (u64, u64) {
        if self.is_fill && self.width > 0 {
            let (v, x) = match self.get_bit(0) {
                LogicBit::Zero => (0u64, 0u64),
                LogicBit::One => (u64::MAX, 0u64),
                LogicBit::X => (0u64, u64::MAX),
                LogicBit::Z => (u64::MAX, u64::MAX),
            };
            let bits_left = (target_w as usize).saturating_sub(wi * 64);
            let mask = if bits_left >= 64 {
                u64::MAX
            } else if bits_left == 0 {
                0
            } else {
                (1u64 << bits_left) - 1
            };
            return (v & mask, x & mask);
        }
        let valid_bits = (self.width as usize).saturating_sub(wi * 64);
        if valid_bits == 0 {
            return (0, 0);
        }
        let mask = if valid_bits >= 64 {
            u64::MAX
        } else {
            (1u64 << valid_bits) - 1
        };
        let (v, x) = match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if wi == 0 {
                    (*val_bits, *xz_bits)
                } else {
                    (0, 0)
                }
            }
            ValueStorage::Wide2State(val) => (val.get(wi).copied().unwrap_or(0), 0),
            ValueStorage::Wide4State(buf) => {
                let n = buf.len() / 2;
                (
                    buf[..n].get(wi).copied().unwrap_or(0),
                    buf[n..].get(wi).copied().unwrap_or(0),
                )
            }
            ValueStorage::Bytes(bytes) => (ValueStorage::bytes_word(bytes, wi), 0),
        };
        (v & mask, x & mask)
    }

    #[inline]
    fn binary_4state_word_op(
        &self,
        other: &Value,
        op: impl Fn(u64, u64, u64, u64) -> (u64, u64),
    ) -> Value {
        let w = self.width.max(other.width).max(1);
        if w <= 64 {
            let (av, ax) = self.word_planes_zero_padded(0, w);
            let (bv, bx) = other.word_planes_zero_padded(0, w);
            let (rv, rx) = op(av, ax, bv, bx);
            let mask = Self::mask(w);
            return Value {
                storage: ValueStorage::Inline {
                    val_bits: rv & mask,
                    xz_bits: rx & mask,
                },
                width: w,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }
        let nw = ValueStorage::wide_nwords(w);
        let top = ValueStorage::top_word_mask(w);
        let mut val = vec![0u64; nw];
        let mut xz: Option<Vec<u64>> = None;
        for (wi, vslot) in val.iter_mut().enumerate() {
            let (av, ax) = self.word_planes_zero_padded(wi, w);
            let (bv, bx) = other.word_planes_zero_padded(wi, w);
            let (mut rv, mut rx) = op(av, ax, bv, bx);
            if wi + 1 == nw {
                rv &= top;
                rx &= top;
            }
            *vslot = rv;
            if rx != 0 {
                let xbuf = xz.get_or_insert_with(|| vec![0u64; nw]);
                xbuf[wi] = rx;
            }
        }
        let storage = match xz {
            None => ValueStorage::Wide2State(val.into_boxed_slice()),
            Some(xbuf) => {
                let mut combined = Vec::with_capacity(2 * nw);
                combined.extend_from_slice(&val);
                combined.extend_from_slice(&xbuf);
                ValueStorage::Wide4State(combined.into_boxed_slice())
            }
        };
        Value {
            storage,
            width: w,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Word-parallel IEEE 1800 wired-net (`wire`/`tri`) resolution across two drivers.
    pub fn wire_resolve(&self, other: &Value) -> Value {
        self.binary_4state_word_op(other, Self::wire_resolve_word)
    }

    /// Word-parallel IEEE 1800 §6.6.2 wired-AND (`wand`) / wired-OR (`wor`) resolution.
    pub fn wired_logic(&self, other: &Value, is_and: bool) -> Value {
        self.binary_4state_word_op(other, |av, ax, bv, bx| {
            Self::wired_logic_word(av, ax, bv, bx, is_and)
        })
    }

    /// Word-parallel strong-over-weak resolution: `weak` fills only `z` bits of `self`.
    pub fn wire_resolve_pull(&self, weak: &Value) -> Value {
        self.binary_4state_word_op(weak, Self::wire_resolve_pull_word)
    }

    /// Word-parallel unknown-control switch resolution: agreeing bits pass, differing become `x`.
    pub fn tranif_uncertain(&self, other: &Value) -> Value {
        self.binary_4state_word_op(other, Self::tranif_uncertain_word)
    }

    // === Concatenation ===

    /// `#[inline]`: `concat_refs` is generic (so it is codegen'd in the calling
    /// crate) but this wrapper was not, which made every `Value::concat(&parts)`
    /// in the VM a cross-crate call into `xezim-core` that then called the
    /// monomorphised `concat_refs` again.
    #[inline]
    pub fn concat(values: &[Value]) -> Value {
        Self::concat_refs(values.iter())
    }

    /// Concatenate borrowed values without forcing callers to clone them into
    /// a temporary slice. `values[0]` is the leftmost (MSB) operand.
    pub fn concat_refs<'a, I>(values: I) -> Value
    where
        I: DoubleEndedIterator<Item = &'a Value> + Clone,
    {
        let total_width: u32 = values.clone().map(|v| v.width).sum();
        if total_width <= 64 {
            let mut out_v = 0u64;
            let mut out_x = 0u64;
            let mut offset = 0u32;
            for val in values.rev() {
                if val.width == 0 {
                    continue;
                }
                let (v, x) = val.raw_bits();
                let mask = Self::mask(val.width);
                out_v |= (v & mask) << offset;
                out_x |= (x & mask) << offset;
                offset += val.width;
            }
            return Value {
                storage: ValueStorage::Inline {
                    val_bits: out_v,
                    xz_bits: out_x,
                },
                width: total_width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }

        // Up to 128 bits: accumulate in two 128-bit words. A c906 run
        // executes 3.5 M wide concatenations per CoreMark iteration, 83 % of
        // them at most 128 bits wide and many-part, so the per-part
        // `splice64` walk below was the dominant cost.
        if total_width <= 128 {
            let (mut out_v, mut out_x, mut offset) = (0u128, 0u128, 0u32);
            for val in values.rev() {
                if val.width == 0 {
                    continue;
                }
                let (v, x) = val.bits128();
                out_v |= v << offset;
                out_x |= x << offset;
                offset += val.width;
            }
            let mut out = Value::zero(0);
            out.assign_wide128(out_v, out_x, total_width);
            return out;
        }

        // Wide result: build the two word planes directly. The former
        // byte-buffer construction (one byte per bit + raw-pointer stores)
        // served the byte-coded layout and is obsolete with planes; this is
        // one `splice64` per ≤64-bit run of each operand, no unsafe.
        let total = total_width as usize;
        let capped = Self::cap_width(total_width) as usize;
        let any_xz = values.clone().any(|v| v.has_xz());
        let mut storage = if any_xz {
            let nw = ValueStorage::wide_nwords(capped as u32);
            ValueStorage::Wide4State(vec![0u64; 2 * nw].into_boxed_slice())
        } else {
            ValueStorage::wide_zeroed(capped as u32)
        };
        let clamped = capped != total;
        let mut len = 0usize;
        for val in values.rev() {
            let mut take = val.width as usize;
            if clamped {
                let room = capped - len;
                if room == 0 {
                    break;
                }
                if take > room {
                    take = room;
                }
            }
            match &val.storage {
                ValueStorage::Inline { val_bits, xz_bits } => {
                    storage.wide_splice64(capped as u32, len, *val_bits, *xz_bits, take.min(64));
                }
                ValueStorage::Wide2State(src) => {
                    let mut j = 0usize;
                    while j < take {
                        let n = (take - j).min(64);
                        let (v, _) = ValueStorage::wide_extract64(src, &[], val.width, j, n);
                        storage.wide_splice64(capped as u32, len + j, v, 0, n);
                        j += n;
                    }
                }
                ValueStorage::Wide4State(buf) => {
                    let (src_v, src_x) = buf.split_at(buf.len() / 2);
                    let mut j = 0usize;
                    while j < take {
                        let n = (take - j).min(64);
                        let (v, x) = ValueStorage::wide_extract64(src_v, src_x, val.width, j, n);
                        storage.wide_splice64(capped as u32, len + j, v, x, n);
                        j += n;
                    }
                }
                ValueStorage::Bytes(bytes) => {
                    let mut j = 0usize;
                    while j < take {
                        let n = (take - j).min(64);
                        let (v, _) = ValueStorage::bytes_slice64(bytes, val.width, j, n);
                        storage.wide_splice64(capped as u32, len + j, v, 0, n);
                        j += n;
                    }
                }
            }
            len += take;
        }
        Value {
            storage,
            width: capped as u32,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Format as hex string.
    pub fn to_hex(&self) -> String {
        if self.width == 0 {
            return "0".into();
        }
        let ndigits = self.width.div_ceil(4) as usize;
        let mut s = String::with_capacity(ndigits);
        for d in (0..ndigits).rev() {
            // §21.2.1.2 unknown casing, per hex digit (matches reference/commercial
            // tools): a nibble that is entirely x prints `x`, entirely z prints
            // `z`, and one that MIXES unknown bits with known bits (or x with z)
            // prints uppercase `X` (any x) or `Z` (some z, no x). Only a fully
            // known nibble is a hex digit. The old code collapsed every unknown
            // nibble to lowercase `x`, losing z and mis-casing partials.
            let mut digit = 0u8;
            let (mut n_x, mut n_z, mut n_bits) = (0u32, 0u32, 0u32);
            for b in 0..4 {
                let bit_idx = d * 4 + b;
                if bit_idx >= self.width as usize {
                    continue;
                }
                n_bits += 1;
                match self.get_bit(bit_idx) {
                    LogicBit::One => digit |= 1 << b,
                    LogicBit::X => n_x += 1,
                    LogicBit::Z => n_z += 1,
                    _ => {}
                }
            }
            let ch = if n_x == 0 && n_z == 0 {
                char::from_digit(digit as u32, 16).unwrap()
            } else if n_x == n_bits {
                'x'
            } else if n_z == n_bits {
                'z'
            } else if n_x > 0 {
                'X'
            } else {
                'Z'
            };
            s.push(ch);
        }
        s
    }

    /// Format as binary string.
    pub fn to_bin(&self) -> String {
        let mut s = String::with_capacity(self.width as usize);
        for i in (0..self.width as usize).rev() {
            s.push(match self.get_bit(i) {
                LogicBit::Zero => '0',
                LogicBit::One => '1',
                LogicBit::X => 'x',
                LogicBit::Z => 'z',
            });
        }
        if s.is_empty() {
            s.push('0');
        }
        s
    }

    /// Compatibility: access bits as a slice-like interface.
    /// This is for existing code that uses value.bits[i] or value.bits.first().
    pub fn bits_first(&self) -> LogicBit {
        self.get_bit(0)
    }

    /// Extract string content from bit vector.
    pub fn to_string(&self) -> String {
        let mut s = Vec::new();
        let bytes = self.width / 8;
        for b in 0..bytes {
            let mut byte_val = 0u8;
            for bit in 0..8 {
                if self.get_bit((b * 8 + bit) as usize) == LogicBit::One {
                    byte_val |= 1 << bit;
                }
            }
            if byte_val == 0 {
                break;
            }
            s.push(byte_val);
        }
        // SV strings are MSB-first, so byte 0 is the LAST character.
        s.reverse();
        String::from_utf8_lossy(&s).into_owned()
    }
}

/// A reference wrapper for accessing bits, providing compatibility with
/// code that uses `value.bits`.
pub struct BitsRef<'a> {
    value: &'a Value,
}

impl<'a> BitsRef<'a> {
    pub fn first(&self) -> Option<LogicBit> {
        if self.value.width > 0 {
            Some(self.value.get_bit(0))
        } else {
            None
        }
    }

    pub fn get(&self, i: usize) -> Option<LogicBit> {
        if (i as u32) < self.value.width {
            Some(self.value.get_bit(i))
        } else {
            None
        }
    }

    pub fn len(&self) -> usize {
        self.value.width as usize
    }

    pub fn iter(&self) -> BitsIter<'a> {
        BitsIter {
            value: self.value,
            pos: 0,
        }
    }
}

impl<'a> PartialEq for BitsRef<'a> {
    fn eq(&self, other: &Self) -> bool {
        if self.value.width != other.value.width {
            return false;
        }
        for i in 0..self.value.width as usize {
            if self.value.get_bit(i) != other.value.get_bit(i) {
                return false;
            }
        }
        true
    }
}

pub struct BitsIter<'a> {
    value: &'a Value,
    pos: usize,
}

impl<'a> Iterator for BitsIter<'a> {
    type Item = LogicBit;
    fn next(&mut self) -> Option<Self::Item> {
        if (self.pos as u32) < self.value.width {
            let bit = self.value.get_bit(self.pos);
            self.pos += 1;
            Some(bit)
        } else {
            None
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}'", self.width)?;
        if self.has_xz() {
            write!(f, "b{}", self.to_bin())
        } else {
            write!(f, "h{}", self.to_hex())
        }
    }
}

#[cfg(test)]
#[path = "value_real_relational_tests.rs"]
mod real_relational_tests;

#[cfg(test)]
mod tests {
    /// §11.4.9: every reduction against a bit-by-bit model, on widths that
    /// straddle the inline/wide boundary and 4-state contents.
    #[test]
    fn reductions_match_a_bitwise_model() {
        use super::*;
        fn model(v: &Value) -> (LogicBit, LogicBit, LogicBit) {
            let bits: Vec<LogicBit> = (0..v.width as usize).map(|i| v.get_bit(i)).collect();
            let and = if bits.contains(&LogicBit::Zero) {
                LogicBit::Zero
            } else if bits.iter().any(|b| !b.is_known()) {
                LogicBit::X
            } else {
                LogicBit::One
            };
            let or = if bits.contains(&LogicBit::One) {
                LogicBit::One
            } else if bits.iter().any(|b| !b.is_known()) {
                LogicBit::X
            } else {
                LogicBit::Zero
            };
            let xor = if bits.iter().any(|b| !b.is_known()) {
                LogicBit::X
            } else if bits.iter().filter(|b| **b == LogicBit::One).count() % 2 == 1 {
                LogicBit::One
            } else {
                LogicBit::Zero
            };
            (and, or, xor)
        }
        let states = [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z];
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for width in [1u32, 7, 63, 64, 65, 96, 127, 128, 129, 200] {
            for case in 0..24 {
                let mut v = Value::zero(width);
                for i in 0..width as usize {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    let b = match case % 4 {
                        // mostly-ones (exercises &), sparse ones, 2-state, 4-state
                        0 => {
                            if seed % 31 == 0 {
                                LogicBit::Zero
                            } else {
                                LogicBit::One
                            }
                        }
                        1 => {
                            if seed % 29 == 0 {
                                LogicBit::One
                            } else {
                                LogicBit::Zero
                            }
                        }
                        2 => {
                            if seed & 1 == 1 {
                                LogicBit::One
                            } else {
                                LogicBit::Zero
                            }
                        }
                        _ => states[(seed % 4) as usize],
                    };
                    v.set_bit(i, b);
                }
                let (a, o, x) = model(&v);
                assert_eq!(v.reduce_and().get_bit(0), a, "& width {width} case {case}");
                assert_eq!(v.reduce_or().get_bit(0), o, "| width {width} case {case}");
                assert_eq!(v.reduce_xor().get_bit(0), x, "^ width {width} case {case}");
            }
        }
        // The reported shape: a single 1 above bit 63.
        let mut hi = Value::zero(128);
        hi.set_bit(64, LogicBit::One);
        assert_eq!(hi.reduce_xor().to_u64(), Some(1));
    }

    #[test]
    fn wide_unknown_merge_matches_scalar_reference() {
        use super::*;
        let states = [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z];
        for width in [65, 127, 128, 129, 292, 512, 4097] {
            let mut known = Value::zero(width);
            for i in 0..width as usize {
                known.set_bit(i, LogicBit::One);
            }
            let identical = known.merge_unknown(&known);
            assert!(!identical.has_xz(), "padding must not contain unknown bits");
            assert!((0..width as usize).all(|i| identical.get_bit(i) == LogicBit::One));
            for other_width in [32, width, width + 7] {
                let mut a = Value::zero(width);
                let mut b = Value::zero(other_width);
                for i in 0..width as usize {
                    a.set_bit(i, states[i % 4]);
                }
                for i in 0..other_width as usize {
                    b.set_bit(i, states[(i / 4) % 4]);
                }
                let merged = a.merge_unknown(&b);
                assert_eq!(merged.width, width.max(other_width));
                for i in 0..merged.width as usize {
                    let expected = match (a.get_bit(i), b.get_bit(i)) {
                        (LogicBit::Zero, LogicBit::Zero) => LogicBit::Zero,
                        (LogicBit::One, LogicBit::One) => LogicBit::One,
                        _ => LogicBit::X,
                    };
                    assert_eq!(
                        merged.get_bit(i),
                        expected,
                        "width={width} other={other_width} bit={i}"
                    );
                }
            }
        }
    }

    #[test]
    fn wide_logical_shifts_match_scalar_reference() {
        use super::*;
        for width in [65, 127, 128, 129, 292, 512, 4097] {
            let mut input = Value::zero(width);
            for i in 0..width as usize {
                input.set_bit(
                    i,
                    [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z][i % 4],
                );
            }
            for amount in [
                0,
                1,
                31,
                63,
                64,
                65,
                127,
                width - 1,
                width,
                width + 1,
                u32::MAX,
            ] {
                let shift = Value::from_u64(amount as u64, 32);
                let left = input.shift_left(&shift);
                let right = input.shift_right(&shift);
                for i in 0..width as usize {
                    let l = i
                        .checked_sub(amount as usize)
                        .map(|s| input.get_bit(s))
                        .unwrap_or(LogicBit::Zero);
                    let r = if (i as u64 + amount as u64) < width as u64 {
                        input.get_bit(i + amount as usize)
                    } else {
                        LogicBit::Zero
                    };
                    assert_eq!(
                        left.get_bit(i),
                        l,
                        "left width={width} amount={amount} bit={i}"
                    );
                    assert_eq!(
                        right.get_bit(i),
                        r,
                        "right width={width} amount={amount} bit={i}"
                    );
                }
            }
            for unknown in [LogicBit::X, LogicBit::Z] {
                let mut shift = Value::zero(32);
                shift.set_bit(0, unknown);
                for result in [input.shift_left(&shift), input.shift_right(&shift)] {
                    assert!((0..width as usize).all(|i| result.get_bit(i) == LogicBit::X));
                }
            }
        }
    }

    #[test]
    fn wide_helpers_word_paths_match_bit_semantics() {
        use super::*;
        // A 200-bit value with a known pattern and x/z bits in the top word.
        let mut src = Value::zero(200);
        for i in 0..200usize {
            let b = match i % 7 {
                0 => LogicBit::One,
                3 => LogicBit::X,
                5 => LogicBit::Z,
                _ => LogicBit::Zero,
            };
            src.set_bit(i, b);
        }
        assert!(src.has_xz());
        let mut clean = Value::zero(200);
        for i in (0..200usize).step_by(2) {
            clean.set_bit(i, LogicBit::One);
        }
        assert!(!clean.has_xz());

        // Wide -> Wide copy at an unaligned offset, then bit-check.
        let mut dst = Value::zero(300);
        assert!(dst.copy_bits_from(37, &src, 5, 150));
        for i in 0..150usize {
            assert_eq!(dst.get_bit(37 + i), src.get_bit(5 + i), "bit {i}");
        }
        assert_eq!(dst.get_bit(36), LogicBit::Zero);
        assert_eq!(dst.get_bit(187), LogicBit::Zero);
        // Same copy again reports no change.
        assert!(!dst.copy_bits_from(37, &src, 5, 150));

        // Inline -> Wide and Wide -> Inline.
        let small = Value::from_u64(0xDEAD_BEEF_0123_4567, 64);
        let mut wide = Value::zero(130);
        assert!(wide.copy_bits_from(70, &small, 4, 60));
        for i in 0..60usize {
            assert_eq!(wide.get_bit(70 + i), small.get_bit(4 + i), "iw bit {i}");
        }
        let mut narrow = Value::zero(64);
        assert!(narrow.copy_bits_from(3, &src, 100, 40));
        for i in 0..40usize {
            assert_eq!(narrow.get_bit(3 + i), src.get_bit(100 + i), "wi bit {i}");
        }
        assert_eq!(narrow.get_bit(2), LogicBit::Zero);
        assert_eq!(narrow.get_bit(43), LogicBit::Zero);

        // Wide resize keeps the low bits, sign-extends a signed wide value.
        let widened = src.resize(260);
        for i in 0..200usize {
            assert_eq!(widened.get_bit(i), src.get_bit(i), "rz bit {i}");
        }
        assert_eq!(widened.get_bit(259), LogicBit::Zero);
        let mut neg = Value::zero(100);
        neg.set_bit(99, LogicBit::One);
        neg.is_signed = true;
        let ext = neg.resize(140);
        assert_eq!(ext.get_bit(139), LogicBit::One);
        assert_eq!(ext.get_bit(99), LogicBit::One);
        assert_eq!(ext.get_bit(98), LogicBit::Zero);
        let truncated = src.resize(70);
        for i in 0..70usize {
            assert_eq!(truncated.get_bit(i), src.get_bit(i), "tr bit {i}");
        }

        // 65..=128-bit concatenation of mixed inline/wide parts equals the
        // bit-by-bit definition, and an in-place assign reuses storage.
        let a = Value::from_u64(0xF0F0_1234_5678_9ABC, 40);
        let mut b = Value::zero(70);
        for i in (1..70usize).step_by(3) {
            b.set_bit(
                i,
                if i % 2 == 0 {
                    LogicBit::X
                } else {
                    LogicBit::One
                },
            );
        }
        let c = Value::from_u64(0b101, 3);
        let cat = Value::concat_refs([&a, &b, &c].into_iter());
        assert_eq!(cat.width, 113);
        for i in 0..3usize {
            assert_eq!(cat.get_bit(i), c.get_bit(i), "c bit {i}");
        }
        for i in 0..70usize {
            assert_eq!(cat.get_bit(3 + i), b.get_bit(i), "b bit {i}");
        }
        for i in 0..40usize {
            assert_eq!(cat.get_bit(73 + i), a.get_bit(i), "a bit {i}");
        }
        assert!(cat.has_xz());
        // Replication equals the concatenation definition for a 1-bit
        // source (0/1/x/z), a 3-bit source, a 40-bit source, and reuses a
        // register's storage in place.
        for bit in [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z] {
            let mut one = Value::zero(1);
            one.set_bit(0, bit);
            for n in [1usize, 7, 64, 65, 200, 257] {
                let r = one.replicate(n);
                let c = Value::concat_refs(std::iter::repeat_n(&one, n));
                assert_eq!(r.width, c.width);
                for i in 0..r.width as usize {
                    assert_eq!(r.get_bit(i), c.get_bit(i), "1-bit {bit:?} n={n} bit {i}");
                }
            }
        }
        let mut three = Value::from_u64(0b101, 3);
        three.set_bit(1, LogicBit::X);
        for n in [1usize, 5, 21, 22, 43, 100] {
            let r = three.replicate(n);
            let c = Value::concat_refs(std::iter::repeat_n(&three, n));
            assert_eq!(r.width, c.width);
            for i in 0..r.width as usize {
                assert_eq!(r.get_bit(i), c.get_bit(i), "3-bit n={n} bit {i}");
            }
        }
        for width in [2u32, 4, 8, 16, 32, 64] {
            let mut tiled = Value::from_u64(0xa5a5_a5a5_a5a5_a5a5, width);
            tiled.set_bit((width / 2) as usize, LogicBit::Z);
            for n in [1usize, 2, 3, 17, 65] {
                let r = tiled.replicate(n);
                let c = Value::concat_refs(std::iter::repeat_n(&tiled, n));
                assert_eq!(r.width, c.width);
                for i in 0..r.width as usize {
                    assert_eq!(r.get_bit(i), c.get_bit(i), "{width}-bit n={n} bit {i}");
                }
            }
        }
        for n in [1usize, 2, 3, 9] {
            let r = a.replicate(n);
            let c = Value::concat_refs(std::iter::repeat_n(&a, n));
            for i in 0..r.width as usize {
                assert_eq!(r.get_bit(i), c.get_bit(i), "40-bit n={n} bit {i}");
            }
        }
        let mut slot = Value::zero(200);
        slot.assign_replicated_bit(1, 0, 200);
        assert_eq!(slot.width, 200);
        assert!(!slot.has_xz());
        assert_eq!(slot.get_bit(199), LogicBit::One);
        slot.assign_replicated_bit(0, 1, 150);
        assert_eq!(slot.width, 150);
        assert_eq!(slot.get_bit(149), LogicBit::X);
        assert_eq!(slot.get_bit(0), LogicBit::X);

        let mut reused = cat.clone();
        let (v, x) = cat.bits128();
        reused.assign_wide128(x, v, 100);
        assert_eq!(reused.width, 100);
        assert_eq!(
            reused.bits128(),
            (x & ((1u128 << 100) - 1), v & ((1u128 << 100) - 1))
        );
    }

    use super::*;

    #[test]
    fn signed_decimal_width_preserves_magnitude() {
        for (text, width) in [
            ("0", 32),
            ("2147483647", 32),
            ("2147483648", 33),
            ("2000000000000", 42),
            ("2_000_000_000_000", 42),
            ("18446744073709551616", 66),
        ] {
            assert_eq!(Value::unsized_integer_width(text, 10, true), width);
        }
        assert_eq!(Value::unsized_integer_width("ffffffff", 16, true), 32);
        assert_eq!(Value::unsized_integer_width("4294967295", 10, false), 32);
    }

    #[test]
    fn legacy_decimal_truncation_is_reported_at_the_2_31_boundary() {
        // Read at exactly 32 signed bits, an unsized decimal from 2^31 up
        // reads back negative (literals are not sized that way any more, see
        // `signed_decimal_width_preserves_magnitude`).
        assert_eq!(
            Value::unsized_decimal_wrap(None, 10, "3000000000"),
            Some(-1294967296)
        );
        // Above 2^32 the value truncates rather than merely flipping sign.
        assert_eq!(Value::unsized_decimal_wrap(None, 10, "4294967297"), Some(1));
        // Digit separators are not part of the value.
        assert_eq!(
            Value::unsized_decimal_wrap(None, 10, "3_000_000_000"),
            Some(-1294967296)
        );

        // The boundary itself, from both sides.
        assert_eq!(
            Value::unsized_decimal_wrap(None, 10, "2147483648"),
            Some(i32::MIN)
        );
        assert_eq!(Value::unsized_decimal_wrap(None, 10, "2147483647"), None);
        assert_eq!(Value::unsized_decimal_wrap(None, 10, "254837413"), None);
        assert_eq!(Value::unsized_decimal_wrap(None, 10, "0"), None);

        // A SIZED literal carries its own width and does not wrap.
        assert_eq!(
            Value::unsized_decimal_wrap(Some(64), 10, "3000000000"),
            None
        );
        // A BASED literal is unsigned by default (§5.7.1), so there is no sign
        // bit to lose -- 'hffffffff is 4294967295, not -1.
        assert_eq!(Value::unsized_decimal_wrap(None, 16, "ffffffff"), None);
    }

    #[test]
    fn test_basic_ops() {
        let a = Value::from_u64(5, 8);
        let b = Value::from_u64(3, 8);
        assert_eq!(a.add(&b).to_u64(), Some(8));
        assert_eq!(a.sub(&b).to_u64(), Some(2));
        assert_eq!(a.bitwise_and(&b).to_u64(), Some(1));
        assert_eq!(a.bitwise_or(&b).to_u64(), Some(7));
    }

    #[test]
    fn contiguous_bit_copy_reports_changes() {
        let source = Value::from_u64(0b1010, 4);
        let mut target = Value::from_u64(0xffff, 16);
        assert!(target.copy_bits_from(5, &source, 0, 4));
        assert_eq!(target.to_u64(), Some(0xff5f));
        assert!(!target.copy_bits_from(5, &source, 0, 4));

        let mut wide_source = Value::zero(128);
        wide_source.set_bit(0, LogicBit::One);
        wide_source.set_bit(1, LogicBit::X);
        wide_source.set_bit(2, LogicBit::Z);
        wide_source.set_bit(127, LogicBit::One);
        let mut wide_target = Value::zero(256);
        assert!(wide_target.copy_bits_from(32, &wide_source, 0, 128));
        for offset in 0..128 {
            assert_eq!(
                wide_target.get_bit(32 + offset),
                wide_source.get_bit(offset)
            );
        }
        assert_eq!(wide_target.get_bit(31), LogicBit::Zero);
        assert_eq!(wide_target.get_bit(160), LogicBit::Zero);
        assert!(!wide_target.copy_bits_from(32, &wide_source, 0, 128));
    }

    #[test]
    fn clear_xz_with_mask_inline_wide_and_bytes() {
        let mut v = Value::from_str_radix("xz10xz10", 2, 8);
        let mask = Value::from_u64(0b1111_0000, 8);
        assert!(v.clear_xz_with_mask(&mask));
        assert_eq!(v.to_bin(), "0010xz10");
        assert!(!v.clear_xz_with_mask(&mask));

        let mut wide = Value::new(130);
        wide.set_bit(129, LogicBit::Z);
        let mut wmask = Value::zero(130);
        wmask.set_bit(2, LogicBit::One);
        wmask.set_bit(70, LogicBit::One);
        wmask.set_bit(129, LogicBit::One);
        assert!(wide.clear_xz_with_mask(&wmask));
        assert_eq!(wide.get_bit(2), LogicBit::Zero);
        assert_eq!(wide.get_bit(70), LogicBit::Zero);
        assert_eq!(wide.get_bit(129), LogicBit::Zero);
        assert_eq!(wide.get_bit(0), LogicBit::X);
        assert_eq!(wide.get_bit(69), LogicBit::X);
        assert!(!wide.clear_xz_with_mask(&wmask));

        // #353: a byte-backed mask clears every word, not only the first.
        let mut bytes = Value::new(128);
        assert!(bytes.clear_xz_with_mask(&Value::from_bytes(&[0xff; 16])));
        assert!(!bytes.has_xz());
        let mut half = Value::new(128);
        let mut hmask = [0u8; 16];
        hmask[..8].fill(0xff);
        assert!(half.clear_xz_with_mask(&Value::from_bytes(&hmask)));
        assert_eq!(half.get_bit(127), LogicBit::Zero);
        assert_eq!(half.get_bit(64), LogicBit::Zero);
        assert_eq!(half.get_bit(63), LogicBit::X);
    }

    #[test]
    fn concat_refs_preserves_order_and_unknown_bits() {
        let a = Value::from_str_radix("10xz", 2, 4);
        let b = Value::from_str_radix("0110", 2, 4);
        let parts = [&a, &b];
        let result = Value::concat_refs(parts.into_iter());
        assert_eq!(result.width, 8);
        assert_eq!(result.to_bin(), "10xz0110");

        let wide_a = Value::from_str_radix(&"1".repeat(65), 2, 65);
        let wide_b = Value::from_u64(2, 2);
        let wide_parts = [&wide_a, &wide_b];
        let wide_result = Value::concat_refs(wide_parts.into_iter());
        assert_eq!(wide_result.width, 67);
        assert_eq!(wide_result.get_bit(0), LogicBit::Zero);
        assert_eq!(wide_result.get_bit(1), LogicBit::One);
        assert!((2..67).all(|bit| wide_result.get_bit(bit) == LogicBit::One));
    }

    /// §11.4.10: both storage representations replicate all four sign states.
    #[test]
    fn arithmetic_shifts_match_four_state_sign_extension() {
        use super::*;
        for width in [1u32, 8, 31, 63, 64, 65, 127, 128, 129] {
            for sign in [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z] {
                for signed in [false, true] {
                    let mut input = Value::zero(width);
                    input.is_signed = signed;
                    for i in 0..width as usize {
                        input.set_bit(
                            i,
                            [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z][i % 4],
                        );
                    }
                    input.set_bit((width - 1) as usize, sign);
                    for amount in [0, 1, width - 1, width, width + 1, u32::MAX] {
                        let result =
                            input.arith_shift_right(&Value::from_u64(u64::from(amount), 32));
                        assert_eq!(result.width, width);
                        assert_eq!(
                            result.is_signed, signed,
                            "width={width} amount={amount} sign={sign}"
                        );
                        for i in 0..u64::from(width) {
                            let source = i + u64::from(amount);
                            let expected = if source < u64::from(width) {
                                input.get_bit(source as usize)
                            } else if signed {
                                sign
                            } else {
                                LogicBit::Zero
                            };
                            assert_eq!(
                                result.get_bit(i as usize),
                                expected,
                                "width={width} amount={amount} bit={i} sign={sign}"
                            );
                        }
                    }
                    for unknown in [LogicBit::X, LogicBit::Z] {
                        let mut amount = Value::zero(8);
                        amount.set_bit(0, unknown);
                        let result = input.arith_shift_right(&amount);
                        assert_eq!(result.is_signed, signed);
                        assert!((0..width as usize).all(|i| result.get_bit(i) == LogicBit::X));
                    }
                }
            }
        }
    }

    #[test]
    fn test_shifts() {
        let v = Value::from_u64(0x0F, 8);
        assert_eq!(v.shift_left(&Value::from_u64(4, 8)).to_u64(), Some(0xF0));
        assert_eq!(v.shift_right(&Value::from_u64(2, 8)).to_u64(), Some(3));
    }

    /// issue #2026 #7: shift amounts >= 2^32 (and amounts stored wider than
    /// 64 bits) must overshift to 0 (logical) / sign-fill (arithmetic), not
    /// wrap mod 64 or truncate to the low 64 bits. `8'hFF << 2^32` is an
    /// overshift -> 0; `8'hFF >> (128'd1 << 64)` (amount = 2^64) is likewise
    /// an overshift -> 0.
    #[test]
    fn shift_amounts_huge_do_not_wrap() {
        let a = Value::from_u64(0xFF, 8);
        // 8-bit value shifted left by 2^32 (as a 64-bit amount) -> 0.
        let big = Value::from_u64(1u64 << 32, 64);
        assert_eq!(a.shift_left(&big).to_u64(), Some(0));
        assert_eq!(a.shift_right(&big).to_u64(), Some(0));
        // Shift amount 2^64 stored in a 128-bit value (high word nonzero).
        let wid = Value::from_u128(1u128 << 64, 128);
        assert_eq!(a.shift_right(&wid).to_u64(), Some(0));
        assert_eq!(a.shift_left(&wid).to_u64(), Some(0));
        // Arithmetic right shift of a signed value by a huge amount fills the
        // sign bit rather than wrapping. -8 (8'hF8) >> huge == -1 (8'hFF).
        let mut s = Value::from_u64(0xF8, 8);
        s.is_signed = true;
        assert_eq!(s.arith_shift_right(&big).to_u64(), Some(0xFF));
        // Unsigned arithmetic right shift is a logical shift: huge -> 0.
        assert_eq!(a.arith_shift_right(&big).to_u64(), Some(0));
    }

    /// #2028 #2 / #2026 (is_signed preservation): the result of a division,
    /// remainder, or shift is signed whenever both (or for a shift, the left)
    /// operand is signed — §11.8.1 — EVEN when the operation yields X (an
    /// x/z operand or a divide/remainder by zero) or an overshifted all-zero.
    /// A dropped `is_signed` makes a downstream `>>>` zero-fill instead of
    /// sign-filling the X, diverging from the reference simulator.
    #[test]
    fn signedness_preserved_on_div0_x_and_shift_x_overshift() {
        let x = { let mut v = Value::new(8); v.is_signed = true; v }; // 8'bx, signed
        let sig = { let mut v = Value::from_u64(0xFE, 8); v.is_signed = true; v }; // -2
        let uns = Value::from_u64(0xFE, 8); // unsigned
        let sd2 = { let mut v = Value::from_u64(2, 8); v.is_signed = true; v }; // signed 8'sd2

        // signed X / 2 and X % 2 stay signed -> a subsequent >>> sign-fills X.
        // (Both operands are signed, so the X result keeps that signedness.)
        let xd = x.div(&sd2);
        assert!(xd.is_signed, "signed X / n must stay signed");
        // The signedness is what makes `xd >>> 4` an ARITHMETIC shift: it
        // sign-fills the shifted-in X from the all-x value.
        assert!(xd.arith_shift_right(&Value::from_u64(4, 8)).is_signed);
        assert!(x.modulo(&sd2).is_signed);

        // Signed divide-by-zero is a signed X (when the zero is signed).
        let z0 = { let mut v = Value::from_u64(0, 8); v.is_signed = true; v }; // signed 8'sd0
        let z = sig.div(&z0);
        assert!(z.is_signed, "signed divide-by-zero must stay signed");
        assert!(sig.modulo(&z0).is_signed, "signed mod-by-zero must stay signed");

        // Unsigned operands never become signed via div/mod div0/X.
        assert!(x.modulo(&z0).is_signed, "signed X mod 0 stays signed");
        assert!(!uns.div(&Value::new(8)).is_signed);

        // A shift keeps the LEFT operand's signedness on an x/z amount and on
        // an overshift to all-zero.
        let xamt = Value::new(1); // 1'bx shift amount
        assert!(sig.shift_left(&xamt).is_signed, "shift-left-by-x keeps signed");
        assert!(sig.shift_right(&xamt).is_signed);
        assert!(sig.shift_left(&Value::from_u64(8, 8)).is_signed, "overshift keeps signed");
        assert!(sig.shift_right(&Value::from_u64(8, 8)).is_signed);
        assert!(!uns.shift_right(&xamt).is_signed, "unsigned stays unsigned");
    }

    /// Build the `code`-th 4-state pattern of `width` bits (2 bits per
    /// position: 0=0, 1=1, 2=x, 3=z) for exhaustive differential testing.
    fn four_state(mut code: usize, width: u32, signed: bool) -> Value {
        let mut v = Value::zero(width);
        v.is_signed = signed;
        for i in 0..width as usize {
            v.set_bit(i, LogicBit::from_code((code & 3) as u8));
            code >>= 2;
        }
        v
    }

    // `range_select`/`bit_select` grew shift+mask fast paths for inline
    // storage. `range_select_signed` is the untouched per-bit reference for
    // exactly the same §11.5.1 rule (source bits outside `0..width` read x),
    // so the two must agree bit-for-bit on every 4-state input — in range,
    // partially overhanging, and entirely out of range.
    #[test]
    fn range_and_bit_select_match_per_bit_reference() {
        for width in 1u32..=5 {
            for code in 0..(1usize << (2 * width)) {
                for signed in [false, true] {
                    let v = four_state(code, width, signed);
                    for left in 0..9usize {
                        for right in 0..9usize {
                            let got = v.range_select(left, right);
                            let want = v.range_select_signed(
                                left.max(right) as i64,
                                left.min(right) as i64,
                            );
                            assert_eq!(
                                got, want,
                                "range_select({left},{right}) on {v} (signed={signed})"
                            );
                        }
                    }
                    for i in 0..9usize {
                        let got = v.bit_select(i);
                        let want = if i < width as usize {
                            let mut b = Value::zero(1);
                            b.set_bit(0, v.get_bit(i));
                            b
                        } else {
                            Value::new(1)
                        };
                        assert_eq!(got, want, "bit_select({i}) on {v}");
                    }
                }
            }
        }
    }

    #[test]
    fn signed_range_select_handles_wide_partial_overlap() {
        let source = patterned(130, 7, false);
        let got = source.range_select_signed(159, -30);
        assert_eq!(got.width, 190);
        for bit in 0..190usize {
            let src = bit as i64 - 30;
            let expected = if (0..130).contains(&src) {
                source.get_bit(src as usize)
            } else {
                LogicBit::X
            };
            assert_eq!(got.get_bit(bit), expected, "result bit {bit}");
        }
    }

    #[test]
    fn signed_range_select_bounds_absurd_dynamic_span() {
        let source = patterned(130, 11, false);
        let got = source.range_select_signed(i64::MAX, i64::MIN + 1);
        assert_eq!(got.width, source.width);
        assert!((0..got.width as usize).all(|bit| got.get_bit(bit) == LogicBit::X));
    }

    // `resize` grew an inline fast path. Reference: copy the low bits, pad
    // with the sign bit only when the source is signed AND its MSB is a known
    // 1 (an x/z MSB pads with 0 — `resize_for_assign` is what replicates it).
    #[test]
    fn resize_matches_per_bit_reference() {
        for width in 1u32..=4 {
            for code in 0..(1usize << (2 * width)) {
                for signed in [false, true] {
                    let v = four_state(code, width, signed);
                    for target in 1u32..=7 {
                        let got = v.resize(target);
                        let mut want = Value::zero(target);
                        want.is_signed = signed;
                        let msb = v.get_bit((width - 1) as usize);
                        let pad = if signed && msb == LogicBit::One {
                            LogicBit::One
                        } else {
                            LogicBit::Zero
                        };
                        for i in 0..target as usize {
                            want.set_bit(
                                i,
                                if i < width as usize {
                                    v.get_bit(i)
                                } else {
                                    pad
                                },
                            );
                        }
                        assert_eq!(got, want, "resize({target}) on {v} (signed={signed})");
                    }
                }
            }
        }
    }

    // `concat_refs`' >64-bit arm now appends into one pre-sized `Vec` instead
    // of driving `set_bit` over a zero-filled value. `values[0]` is the MSB
    // operand, so the result reads back as the operands' bits concatenated.
    #[test]
    fn wide_concat_matches_per_bit_reference() {
        let a = Value::from_str_radix(&"10xz".repeat(10), 2, 40); // inline, 40 bits
        let b = Value::from_str_radix(&"1x0z".repeat(18), 2, 72); // wide, 72 bits
        let c = four_state(0b11_10_01_00, 4, false);
        let parts = [a.clone(), b.clone(), c.clone()];
        let got = Value::concat(&parts);
        assert_eq!(got.width, 40 + 72 + 4);
        // Expected bit i, LSB-first: c, then b, then a.
        for i in 0..4usize {
            assert_eq!(got.get_bit(i), c.get_bit(i), "c bit {i}");
        }
        for i in 0..72usize {
            assert_eq!(got.get_bit(4 + i), b.get_bit(i), "b bit {i}");
        }
        for i in 0..40usize {
            assert_eq!(got.get_bit(76 + i), a.get_bit(i), "a bit {i}");
        }
        // A zero-width operand contributes nothing.
        let with_empty = Value::concat(&[a.clone(), Value::zero(0), b.clone(), c.clone()]);
        assert_eq!(with_empty, got);
    }

    /// Deterministic 4-state pattern generator for widths that are too large to
    /// enumerate exhaustively. `seed` selects the pattern.
    fn patterned(width: u32, seed: u64, signed: bool) -> Value {
        let mut v = Value::zero(width);
        v.is_signed = signed;
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
        for i in 0..width as usize {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            v.set_bit(i, LogicBit::from_code(((s >> 33) & 3) as u8));
        }
        v
    }

    /// The bit-per-byte scatter/gather helpers must be exact inverses over all
    /// 256 byte patterns, preserving coverage of the earlier byte-lane
    /// representation while runtime wide values use packed planes.
    #[test]
    fn scatter_gather_round_trip() {
        for b in 0u16..=255 {
            let b = b as u8;
            let lanes = scatter_bits_to_bytes(b);
            for i in 0..8 {
                assert_eq!(
                    (lanes >> (8 * i)) & 0xff,
                    ((b >> i) & 1) as u64,
                    "scatter byte {i} of {b:#04x}"
                );
            }
            assert_eq!(gather_byte_lsbs(lanes), b, "round trip {b:#04x}");
            // A payload in the other bit lanes must not leak into the gather.
            assert_eq!(gather_byte_lsbs(lanes | 0xfefe_fefe_fefe_fefe), b);
        }
    }

    /// Per-bit reference for the `casez`/`casex` wildcard comparisons,
    /// transcribed from the `get_bit` loops the bit-algebra fast paths replaced.
    /// Neither comparison sign-extends: positions past an operand's width read
    /// Zero regardless of signedness.
    fn case_wildcard_reference(a: &Value, b: &Value, casex: bool) -> Value {
        let w = a.width.max(b.width) as usize;
        // §11.4.6 via §11.8.2: with BOTH operands signed, the narrower one
        // sign-extends to the comparison width (its top bit repeats, X/Z
        // included); any unsigned operand makes the context unsigned and
        // everything zero-extends. Mirrors `casez_eq_slow`, which was
        // verified against a reference simulator.
        let both_signed = a.is_signed && b.is_signed;
        let ext = |v: &Value| -> LogicBit {
            if both_signed && (v.width as usize) < w && v.width > 0 {
                v.get_bit((v.width - 1) as usize)
            } else {
                LogicBit::Zero
            }
        };
        let (ext_a, ext_b) = (ext(a), ext(b));
        for i in 0..w {
            let x = if i < a.width as usize {
                a.get_bit(i)
            } else {
                ext_a
            };
            let y = if i < b.width as usize {
                b.get_bit(i)
            } else {
                ext_b
            };
            let wild = if casex {
                matches!(x, LogicBit::X | LogicBit::Z) || matches!(y, LogicBit::X | LogicBit::Z)
            } else {
                x == LogicBit::Z || y == LogicBit::Z
            };
            if wild {
                continue;
            }
            if x != y {
                return Value::from_u64(0, 1);
            }
        }
        Value::from_u64(1, 1)
    }

    // `casez_eq`/`casex_eq` grew a whole-word bit-algebra fast path for two
    // inline operands. Exhaustive over every 4-state pattern of widths 1..=4 on
    // both sides, in all four signedness combinations, plus the mixed-width
    // cases that exercise the "reads Zero past `width`" masking.
    #[test]
    fn casez_casex_match_per_bit_reference() {
        for wa in 1u32..=4 {
            for wb in 1u32..=4 {
                for ca in 0..(1usize << (2 * wa)) {
                    for cb in 0..(1usize << (2 * wb)) {
                        for sa in [false, true] {
                            for sb in [false, true] {
                                let a = four_state(ca, wa, sa);
                                let b = four_state(cb, wb, sb);
                                assert_eq!(
                                    a.casez_eq(&b),
                                    case_wildcard_reference(&a, &b, false),
                                    "casez {a} ({wa},{sa}) vs {b} ({wb},{sb})"
                                );
                                assert_eq!(
                                    a.casex_eq(&b),
                                    case_wildcard_reference(&a, &b, true),
                                    "casex {a} ({wa},{sa}) vs {b} ({wb},{sb})"
                                );
                            }
                        }
                    }
                }
            }
        }
        // Wide (>64-bit) operands still take the per-bit path, and a §5.7.1
        // fill operand still replicates before comparing.
        for w in [65u32, 96, 100] {
            for seed in 0..8u64 {
                let a = patterned(w, seed, false);
                let b = patterned(w, seed ^ 1, true);
                assert_eq!(a.casez_eq(&b), case_wildcard_reference(&a, &b, false));
                assert_eq!(a.casex_eq(&b), case_wildcard_reference(&a, &b, true));
                assert_eq!(a.casez_eq(&a), Value::from_u64(1, 1));
            }
        }
        for c in ['0', '1', 'x', 'z'] {
            let f = Value::fill_of(c);
            for code in 0..(1usize << 6) {
                let v = four_state(code, 3, false);
                let widened = f.resize(3);
                assert_eq!(
                    f.casez_eq(&v),
                    widened.casez_eq(&v),
                    "fill '{c}' casez vs {v}"
                );
                assert_eq!(
                    f.casex_eq(&v),
                    widened.casex_eq(&v),
                    "fill '{c}' casex vs {v}"
                );
            }
        }
    }

    /// Per-bit reference for `concat_refs`: append each operand's `get_bit`s
    /// LSB-first, right-most operand first, stopping at `MAX_WIDTH`.
    fn concat_reference(parts: &[Value]) -> Value {
        let total: u32 = parts.iter().map(|v| v.width).sum();
        let capped = total.min(Value::MAX_WIDTH);
        let mut out = Value::zero(capped);
        let mut off = 0usize;
        for v in parts.iter().rev() {
            for i in 0..v.width as usize {
                if off >= capped as usize {
                    break;
                }
                out.set_bit(off, v.get_bit(i));
                off += 1;
            }
        }
        out
    }

    // `concat_refs`' >64-bit arm unpacks inline operands eight bits per store
    // and memcpy's wide ones. Differential against the per-bit reference over
    // operand shapes that straddle every boundary the byte-parallel code has:
    // widths that are and are not multiples of 8, operands that are inline
    // (≤64) and wide (>64), and totals just above 64.
    #[test]
    fn wide_concat_byte_parallel_matches_reference() {
        let shapes: &[&[u32]] = &[
            &[65],
            &[64, 1],
            &[1, 64],
            &[33, 32],
            &[7, 58],
            &[3, 5, 7, 11, 13, 17, 19],
            &[72, 8],
            &[8, 72],
            &[100, 100],
            &[64, 64, 64],
            &[1; 70],
            &[0, 65, 0, 3],
            &[65, 0],
            &[130, 2, 9],
        ];
        for shape in shapes {
            for seed in 0..4u64 {
                let parts: Vec<Value> = shape
                    .iter()
                    .enumerate()
                    .map(|(i, &w)| patterned(w, seed * 31 + i as u64, i % 2 == 0))
                    .collect();
                let got = Value::concat(&parts);
                let want = concat_reference(&parts);
                assert_eq!(got.width, want.width, "width for {shape:?} seed {seed}");
                for i in 0..want.width as usize {
                    assert_eq!(
                        got.get_bit(i),
                        want.get_bit(i),
                        "bit {i} of concat {shape:?} seed {seed}"
                    );
                }
                assert_eq!(got, want, "concat {shape:?} seed {seed}");
            }
        }
    }

    // `range_select`'s Wide→Inline gather now re-packs eight source bytes per
    // multiply. It must agree with the per-bit reference for every offset and
    // every result width up to 64, including the unaligned head and tail and
    // selects that run off the end of the source.
    #[test]
    fn wide_range_select_gather_matches_reference() {
        for src_w in [65u32, 71, 128, 130] {
            for seed in 0..3u64 {
                let v = patterned(src_w, seed, seed % 2 == 0);
                for lo in 0..(src_w as usize + 4) {
                    for w in [1usize, 2, 7, 8, 9, 15, 16, 31, 63, 64] {
                        let got = v.range_select(lo + w - 1, lo);
                        let want = v.range_select_signed((lo + w - 1) as i64, lo as i64);
                        assert_eq!(
                            got,
                            want,
                            "range_select({}, {lo}) on width {src_w} seed {seed}",
                            lo + w - 1
                        );
                    }
                }
            }
        }
    }

    // `resize_slow`'s generic arm builds its destination with a slice copy
    // (Wide→Wide) or the byte-parallel unpack (Inline→Wide) instead of driving
    // `set_bit` per bit. Same reference as `resize_matches_per_bit_reference`,
    // over widths that force the Wide paths.
    #[test]
    fn wide_resize_matches_per_bit_reference() {
        for width in [1u32, 7, 8, 33, 63, 64, 65, 70, 96, 129] {
            for seed in 0..3u64 {
                for signed in [false, true] {
                    let v = patterned(width, seed, signed);
                    for target in [1u32, 3, 8, 31, 63, 64, 65, 66, 71, 96, 128, 200] {
                        let got = v.resize(target);
                        let mut want = Value::zero(target);
                        want.is_signed = signed;
                        let msb = v.get_bit((width - 1) as usize);
                        let pad = if signed && msb == LogicBit::One {
                            LogicBit::One
                        } else {
                            LogicBit::Zero
                        };
                        for i in 0..target as usize {
                            want.set_bit(
                                i,
                                if i < width as usize {
                                    v.get_bit(i)
                                } else {
                                    pad
                                },
                            );
                        }
                        assert_eq!(
                            got, want,
                            "resize({target}) on width {width} seed {seed} signed {signed}"
                        );
                    }
                }
            }
        }
    }

    // `bitwise_and`/`or`/`xor` and `resize_for_assign` were split into an
    // inline two-word head and a `#[cold]` tail. Differential against the
    // per-bit truth tables / §10.7 padding rule they encode, exhaustively over
    // every 4-state pattern of widths 1..=3 on both sides and both
    // signednesses, plus §5.7.1 fill operands and `Wide` storage (which take
    // the tail).
    #[test]
    fn split_bitwise_and_assign_resize_match_reference() {
        let and = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::Zero, _) | (_, LogicBit::Zero) => LogicBit::Zero,
            (LogicBit::One, LogicBit::One) => LogicBit::One,
            _ => LogicBit::X,
        };
        let or = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::One, _) | (_, LogicBit::One) => LogicBit::One,
            (LogicBit::Zero, LogicBit::Zero) => LogicBit::Zero,
            _ => LogicBit::X,
        };
        let xor = |a: LogicBit, b: LogicBit| match (a, b) {
            (LogicBit::Zero, LogicBit::Zero) | (LogicBit::One, LogicBit::One) => LogicBit::Zero,
            (LogicBit::Zero, LogicBit::One) | (LogicBit::One, LogicBit::Zero) => LogicBit::One,
            _ => LogicBit::X,
        };
        // The per-bit reference the `Wide`/mixed arm still runs. §11.8.1: when
        // both operands are signed, the narrower operand's bits beyond its own
        // width come from sign-extension of its MSB; otherwise zero-extension.
        // (The old reference zero-extended unconditionally, which is the bug
        // fixed for issue #2026 #8 and contradicts the reference simulator.)
        let per_bit = |a: &Value, b: &Value, op: &dyn Fn(LogicBit, LogicBit) -> LogicBit| {
            let w = a.width.max(b.width) as usize;
            let mut r = Value::zero(w as u32);
            let both_signed = a.is_signed && b.is_signed;
            for i in 0..w {
                // `Value::resize` replicates the MSB only when it is a known 1
                // (an X/Z MSB widens as 0s), so mirror that here.
                let sign_ai = a.get_bit((a.width - 1) as usize);
                let sign_bi = b.get_bit((b.width - 1) as usize);
                let ai = if both_signed && (i as u32) >= a.width {
                    if sign_ai == LogicBit::One {
                        LogicBit::One
                    } else {
                        LogicBit::Zero
                    }
                } else {
                    a.get_bit(i)
                };
                let bi = if both_signed && (i as u32) >= b.width {
                    if sign_bi == LogicBit::One {
                        LogicBit::One
                    } else {
                        LogicBit::Zero
                    }
                } else {
                    b.get_bit(i)
                };
                r.set_bit(i, op(ai, bi));
            }
            r.is_signed = both_signed;
            r
        };
        for wa in 1u32..=3 {
            for wb in 1u32..=3 {
                for ca in 0..(1usize << (2 * wa)) {
                    for cb in 0..(1usize << (2 * wb)) {
                        for sa in [false, true] {
                            for sb in [false, true] {
                                let a = four_state(ca, wa, sa);
                                let b = four_state(cb, wb, sb);
                                for (got, want, nm) in [
                                    (a.bitwise_and(&b), per_bit(&a, &b, &and), "and"),
                                    (a.bitwise_or(&b), per_bit(&a, &b, &or), "or"),
                                    (a.bitwise_xor(&b), per_bit(&a, &b, &xor), "xor"),
                                ] {
                                    assert_eq!(got.width, want.width, "{nm} width {a} vs {b}");
                                    for i in 0..want.width as usize {
                                        assert_eq!(
                                            got.get_bit(i),
                                            want.get_bit(i),
                                            "{nm} bit {i}: {a} vs {b}"
                                        );
                                    }
                                }
                                // §10.7 assignment padding: only a signed source
                                // with an x/z MSB extends with x/z.
                                for target in 1u32..=8 {
                                    let got = a.resize_for_assign(target);
                                    let msb = a.get_bit((wa - 1) as usize);
                                    let want = if target > wa
                                        && sa
                                        && (msb == LogicBit::X || msb == LogicBit::Z)
                                    {
                                        let mut r = a.resize(target);
                                        for i in wa as usize..target as usize {
                                            r.set_bit(i, msb);
                                        }
                                        r
                                    } else {
                                        a.resize(target)
                                    };
                                    assert_eq!(
                                        got, want,
                                        "resize_for_assign({target}) on {a} signed={sa}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        // Fill operands and Wide storage take the `#[cold]` tails.
        for c in ['0', '1', 'x', 'z'] {
            let f = Value::fill_of(c);
            let v = four_state(0b11_10_01_00, 4, false);
            let w = f.resize(4);
            assert_eq!(f.bitwise_and(&v), w.bitwise_and(&v), "fill '{c}' and");
            assert_eq!(f.bitwise_or(&v), w.bitwise_or(&v), "fill '{c}' or");
            assert_eq!(f.bitwise_xor(&v), w.bitwise_xor(&v), "fill '{c}' xor");
            assert_eq!(f.resize_for_assign(5), f.resize(5), "fill '{c}' rfa");
        }
        // The byte-parallel `Wide` arm handles eight bits per word with a
        // per-bit tail, and only engages for two equal-width `Wide` buffers —
        // so cover widths that are and are not multiples of 8, and the mixed
        // shapes (unequal widths, Wide-vs-inline) that must still fall back.
        for &wa in &[65u32, 66, 71, 72, 96, 100, 128, 129] {
            for seed in 0..3u64 {
                for &wb in &[wa, wa + 1, 64, 8] {
                    let a = patterned(wa, seed, seed % 2 == 0);
                    let b = patterned(wb, seed + 7, wb % 2 == 0);
                    assert_eq!(a.bitwise_and(&b), per_bit(&a, &b, &and), "and {wa}x{wb}");
                    assert_eq!(a.bitwise_or(&b), per_bit(&a, &b, &or), "or {wa}x{wb}");
                    assert_eq!(a.bitwise_xor(&b), per_bit(&a, &b, &xor), "xor {wa}x{wb}");
                    assert_eq!(b.bitwise_and(&a), per_bit(&b, &a, &and), "and {wb}x{wa}");
                    assert_eq!(b.bitwise_or(&a), per_bit(&b, &a, &or), "or {wb}x{wa}");
                    assert_eq!(b.bitwise_xor(&a), per_bit(&b, &a, &xor), "xor {wb}x{wa}");
                }
            }
        }
        for seed in 0..4u64 {
            let a = patterned(96, seed, seed % 2 == 0);
            let b = patterned(96, seed + 7, false);
            // `ValueStorage::eq`'s Wide comparison moved to a `#[cold]` tail.
            let bits_equal =
                a.width == b.width && (0..a.width as usize).all(|i| a.get_bit(i) == b.get_bit(i));
            assert_eq!(a == b, bits_equal && a.is_signed == b.is_signed);
            assert!(a == a.clone());
            assert!(a != a.resize(97));
        }
    }

    // `Wide` equality is now compared a machine word at a time; it must still
    // detect a difference at ANY bit position, including the unaligned tail.
    #[test]
    fn wide_equality_detects_every_bit_position() {
        for width in [65u32, 70, 96, 128, 129, 200] {
            let base = Value::from_str_radix(&"1x0z".repeat(64), 2, width);
            assert_eq!(base, base.clone());
            for i in 0..width as usize {
                let mut other = base.clone();
                let flipped = match base.get_bit(i) {
                    LogicBit::Zero => LogicBit::One,
                    LogicBit::One => LogicBit::X,
                    LogicBit::X => LogicBit::Z,
                    LogicBit::Z => LogicBit::Zero,
                };
                other.set_bit(i, flipped);
                assert_ne!(base, other, "width {width}, bit {i}");
            }
            // Differing width or flags is a mismatch even with equal bits.
            let mut signed = base.clone();
            signed.is_signed = true;
            assert_ne!(base, signed);
            assert_ne!(base, base.resize(width + 8));
        }
    }

    // `copy_from`'s Wide→Wide arm takes a `copy_from_slice` shortcut when the
    // lengths already match; it must still handle a width change.
    #[test]
    fn copy_from_wide_handles_same_and_different_widths() {
        let src = Value::from_str_radix(&"1x0z".repeat(32), 2, 128);
        let mut dst = Value::zero(128);
        dst.copy_from(&src);
        assert_eq!(dst, src);
        let narrower = Value::from_str_radix(&"z1x0".repeat(20), 2, 80);
        dst.copy_from(&narrower);
        assert_eq!(dst, narrower);
        let wider = Value::ones(300);
        dst.copy_from(&wider);
        assert_eq!(dst, wider);
    }

    // IEEE 1800-2017 §5.7.1: a single-`x` decimal literal is all-X and a
    // single-`z`/`?` decimal literal is all-Z (previously mis-rendered as
    // all-X). Higher radices are unaffected.
    #[test]
    fn test_decimal_single_x_z_render() {
        let dx = Value::from_str_radix("x", 10, 8);
        assert_eq!(dx.to_bin(), "xxxxxxxx", "8'dx must be all-X");
        for i in 0..8 {
            assert_eq!(dx.get_bit(i), LogicBit::X);
        }

        let dz = Value::from_str_radix("z", 10, 8);
        assert_eq!(dz.to_bin(), "zzzzzzzz", "8'dz must be all-Z, not all-X");
        for i in 0..8 {
            assert_eq!(dz.get_bit(i), LogicBit::Z);
        }

        let dq = Value::from_str_radix("?", 10, 8);
        for i in 0..8 {
            assert_eq!(dq.get_bit(i), LogicBit::Z, "8'd? is all-Z");
        }

        // Sanity: hex x/z paths unchanged.
        assert_eq!(Value::from_str_radix("xx", 16, 8).to_bin(), "xxxxxxxx");
        assert_eq!(Value::from_str_radix("zz", 16, 8).to_bin(), "zzzzzzzz");
    }

    // A decimal literal wider than u64 used to read 0: `from_str_radix`'s
    // narrow `u64::from_str_radix` fast path fails on it, and the wide path
    // only handled the power-of-two radices and gave up on radix 10. Malformed
    // input has to read all-X like the narrow path does, not as whatever the
    // leading digits happen to spell.
    #[test]
    fn test_decimal_wide_and_malformed() {
        let d = |s: &str, w: u32| Value::from_str_radix(s, 10, w).to_hex();

        // The exact boundary: 2^63 still fits u64, 2^64 does not and used to
        // come back all-zero at every width.
        assert_eq!(d("9223372036854775808", 64), "8000000000000000");
        assert_eq!(d("18446744073709551616", 65), "10000000000000000");

        // Truncation is the mod-2^width wrap §5.7.1 gives an oversized
        // literal, so a value that no integer type can hold is still exact.
        assert_eq!(d("18446744073709551616", 64), "0000000000000000");
        assert_eq!(d("18446744073709551616", 32), "00000000");
        assert_eq!(d("99999999999999999999999999", 64), "dcc80cd2e3ffffff");

        // Past 128 bits the digits are folded straight into limbs, so these
        // exercise the limb accumulator rather than the u128 one.
        assert_eq!(
            d("340282366920938463463374607431768211456", 160),
            "0000000100000000000000000000000000000000"
        );
        assert_eq!(
            d("680564733841876926926749214863536422912", 160),
            "0000000200000000000000000000000000000000"
        );
        assert_eq!(
            d("1234567890123456789012345678901234567890", 160),
            "00000003a0c92075c0dbf3b8acbc5f96ce3f0ad2"
        );

        // Exactly the u128 accumulator's ceiling: reducing mod 2^128 and then
        // to the width is the same as reducing once, so wrapping stays exact.
        assert_eq!(
            d("340282366920938463463374607431768211456", 128),
            "0".repeat(32)
        );
        assert_eq!(
            d("340282366920938463463374607431768211457", 128),
            format!("{}1", "0".repeat(31))
        );

        // Underscores are separators, not digits, and are stripped upstream.
        assert_eq!(d("18_446_744_073_709_551_616", 65), "10000000000000000");

        // Malformed decimal reads all-X at any width, matching what the narrow
        // path already answers — `12ab` must not quietly become `12`.
        let is_all_x = |s: &str, w: u32| {
            let v = Value::from_str_radix(s, 10, w);
            (0..w).all(|b| v.get_bit(b as usize) == LogicBit::X)
        };
        assert!(is_all_x("12ab", 32), "trailing junk is not a number");
        assert!(is_all_x("12ab", 160), "same answer past 64 bits, not 12");
        assert!(is_all_x("-12", 64), "sign is the caller's to apply");
        assert!(is_all_x("-12", 160), "same answer past 64 bits");
        assert!(is_all_x("", 64), "no digits at all");
        assert!(is_all_x("___", 64), "underscores alone are not a number");
        assert!(is_all_x("+", 64), "a bare sign has no magnitude");

        // A leading `+` is a no-op, and `u64::from_str_radix` already tolerates
        // one — the wide path has to agree or `+12` and `+<big>` would answer
        // differently for the same reason.
        assert_eq!(d("+12", 64), "000000000000000c");
        assert_eq!(d("+18446744073709551616", 65), "10000000000000000");

        // Storage must follow the width split — an Inline and a Wide holding
        // the same bits are never `==`, so a wide literal has to compare equal
        // to the same value built any other way.
        assert_eq!(
            Value::from_str_radix("18446744073709551616", 10, 65),
            Value::from_u128(1u128 << 64, 65)
        );
        assert_eq!(
            Value::from_str_radix("18446744073709551616", 10, 64),
            Value::zero(64)
        );
    }

    // §21.2.1.2 unknown-value casing for `%h` and `%d` (matches a reference simulator): an
    // all-x group prints lowercase `x`, all-z prints `z`, and a group MIXING
    // unknown with known bits (or x with z) prints uppercase `X`/`Z`. The old
    // code collapsed every unknown to lowercase `x`, losing z entirely.
    #[test]
    fn test_hex_dec_unknown_casing() {
        let h = |b: &str| Value::from_str_radix(b, 2, 8).to_hex();
        assert_eq!(h("1010xx01"), "aX", "partial-x nibble is uppercase X");
        assert_eq!(h("1010zz01"), "aZ", "partial-z nibble is uppercase Z");
        assert_eq!(h("xxxxxxxx"), "xx", "all-x nibble is lowercase x");
        assert_eq!(h("zzzzzzzz"), "zz", "all-z nibble is lowercase z (not x)");
        assert_eq!(h("1010xz01"), "aX", "x+z in one nibble favours X");
        assert_eq!(h("10101010"), "aa", "fully known nibble is a hex digit");

        let d = |b: &str| Value::from_str_radix(b, 2, 8).to_dec_string();
        assert_eq!(d("1010xx01"), "X", "partially-unknown %d is uppercase X");
        assert_eq!(d("xxxxxxxx"), "x", "all-x %d is lowercase x");
        assert_eq!(d("zzzzzzzz"), "z", "all-z %d is lowercase z (not x)");
    }

    #[test]
    fn test_x_propagation() {
        let x = Value::new(8); // all X
        let one = Value::from_u64(1, 8);
        assert!(x.add(&one).has_xz());
        assert!(x.is_equal(&one).has_xz());
    }

    #[test]
    fn case_eq_inline_preserves_four_state_extension() {
        let mut signed_x = Value::from_str_radix("x001", 2, 4);
        signed_x.is_signed = true;
        let mut extended_x = Value::from_str_radix("xxxxx001", 2, 8);
        extended_x.is_signed = true;
        assert!(signed_x.case_eq(&extended_x).is_true());

        let mut signed_z = Value::from_str_radix("z001", 2, 4);
        signed_z.is_signed = true;
        let mut extended_z = Value::from_str_radix("zzzzz001", 2, 8);
        extended_z.is_signed = true;
        assert!(signed_z.case_eq(&extended_z).is_true());

        let unsigned_x = Value::from_str_radix("x001", 2, 4);
        assert!(!unsigned_x.case_eq(&extended_x).is_true());
        assert!(Value::fill_of('z').case_eq(&Value::all_z(8)).is_true());
    }

    #[test]
    fn case_eq_inline_matches_bitwise_reference() {
        fn four_state_value(mut code: usize, width: u32, signed: bool) -> Value {
            let mut value = Value::zero(width);
            value.is_signed = signed;
            for bit_idx in 0..width as usize {
                let bit = match code & 3 {
                    0 => LogicBit::Zero,
                    1 => LogicBit::One,
                    2 => LogicBit::X,
                    _ => LogicBit::Z,
                };
                value.set_bit(bit_idx, bit);
                code >>= 2;
            }
            value
        }

        for left_width in 1..=4 {
            for right_width in 1..=4 {
                for left_signed in [false, true] {
                    for right_signed in [false, true] {
                        let left_count = 1usize << (2 * left_width);
                        let right_count = 1usize << (2 * right_width);
                        for left_code in 0..left_count {
                            let left = four_state_value(left_code, left_width, left_signed);
                            for right_code in 0..right_count {
                                let right = four_state_value(right_code, right_width, right_signed);
                                assert_eq!(
                                    left.case_eq(&right).to_u64(),
                                    left.case_eq_slow(&right).to_u64()
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    fn bit(b: LogicBit) -> Value {
        let mut v = Value::zero(1);
        v.set_bit(0, b);
        v
    }

    #[test]
    fn test_logic_impl() {
        let z = Value::from_u64(0, 1);
        let o = Value::from_u64(1, 1);
        let x = Value::new(1);
        // truth table
        assert_eq!(z.logic_impl(&z).get_bit(0), LogicBit::One);
        assert_eq!(z.logic_impl(&o).get_bit(0), LogicBit::One);
        assert_eq!(o.logic_impl(&z).get_bit(0), LogicBit::Zero);
        assert_eq!(o.logic_impl(&o).get_bit(0), LogicBit::One);
        // X-propagation: 0 -> x = 1, x -> 1 = 1, 1 -> x = x, x -> 0 = x
        assert_eq!(z.logic_impl(&x).get_bit(0), LogicBit::One);
        assert_eq!(x.logic_impl(&o).get_bit(0), LogicBit::One);
        assert_eq!(o.logic_impl(&x).get_bit(0), LogicBit::X);
        assert_eq!(x.logic_impl(&z).get_bit(0), LogicBit::X);
        assert_eq!(x.logic_impl(&x).get_bit(0), LogicBit::X);
    }

    #[test]
    fn test_logic_equiv() {
        let z = Value::from_u64(0, 1);
        let o = Value::from_u64(1, 1);
        let x = Value::new(1);
        assert_eq!(z.logic_equiv(&z).get_bit(0), LogicBit::One);
        assert_eq!(o.logic_equiv(&o).get_bit(0), LogicBit::One);
        assert_eq!(z.logic_equiv(&o).get_bit(0), LogicBit::Zero);
        assert_eq!(o.logic_equiv(&z).get_bit(0), LogicBit::Zero);
        assert_eq!(x.logic_equiv(&o).get_bit(0), LogicBit::X);
        assert_eq!(z.logic_equiv(&x).get_bit(0), LogicBit::X);
        // non-1-bit reduce-to-bool: 4'b0010 <-> 1 == 1
        assert_eq!(
            Value::from_u64(2, 4).logic_equiv(&o).get_bit(0),
            LogicBit::One
        );
    }

    #[test]
    fn test_wildcard_eq_ne() {
        // 4'b1010 ==? 4'b1010 = 1
        assert_eq!(
            Value::from_u64(0b1010, 4)
                .wildcard_eq(&Value::from_u64(0b1010, 4))
                .get_bit(0),
            LogicBit::One
        );
        // 4'b1010 ==? 4'b1011 = 0
        assert_eq!(
            Value::from_u64(0b1010, 4)
                .wildcard_eq(&Value::from_u64(0b1011, 4))
                .get_bit(0),
            LogicBit::Zero
        );
        // 4'b1011 ==? 4'b1x1x  (x in rhs = wildcard) = 1
        let mut rhs = Value::from_u64(0b1010, 4);
        rhs.set_bit(0, LogicBit::X); // ...1x1x
        rhs.set_bit(2, LogicBit::X);
        assert_eq!(
            Value::from_u64(0b1011, 4).wildcard_eq(&rhs).get_bit(0),
            LogicBit::One
        );
        // 4'b0011 ==? 4'b1x1x = 0  (bit3: 0 vs 1, hard mismatch)
        assert_eq!(
            Value::from_u64(0b0011, 4).wildcard_eq(&rhs).get_bit(0),
            LogicBit::Zero
        );
        // x in lhs (rhs binary) => result x
        let mut lhs = Value::from_u64(0b1010, 4);
        lhs.set_bit(2, LogicBit::X);
        assert_eq!(
            lhs.wildcard_eq(&Value::from_u64(0b1010, 4)).get_bit(0),
            LogicBit::X
        );
        // !=? is the inverse; x stays x
        assert_eq!(
            Value::from_u64(0b1010, 4)
                .wildcard_ne(&Value::from_u64(0b1011, 4))
                .get_bit(0),
            LogicBit::One
        );
        assert_eq!(
            Value::from_u64(0b1011, 4).wildcard_ne(&rhs).get_bit(0),
            LogicBit::Zero
        );
        assert_eq!(
            lhs.wildcard_ne(&Value::from_u64(0b1010, 4)).get_bit(0),
            LogicBit::X
        );
    }

    #[test]
    fn test_is_nonzero_definite_one() {
        // all-X => unknown
        assert_eq!(Value::new(4).is_nonzero(), None);
        // pure zero => false
        assert_eq!(Value::from_u64(0, 4).is_nonzero(), Some(false));
        // pure binary nonzero => true
        assert_eq!(Value::from_u64(2, 4).is_nonzero(), Some(true));
        // a definite 1 with X elsewhere => true (the fix)
        let mut v = Value::new(4); // all X
        v.set_bit(1, LogicBit::One);
        assert_eq!(v.is_nonzero(), Some(true));
        // X bits but no definite 1 => unknown
        let mut v2 = Value::from_u64(0, 4);
        v2.set_bit(0, LogicBit::X);
        assert_eq!(v2.is_nonzero(), None);
        // consequence: `1xxx && 1` is true, not X
        let mut v3 = Value::new(4);
        v3.set_bit(3, LogicBit::One);
        assert_eq!(
            v3.logic_and(&Value::from_u64(1, 1)).get_bit(0),
            LogicBit::One
        );
        // sanity: bit() helper round-trips
        assert_eq!(bit(LogicBit::X).get_bit(0), LogicBit::X);
    }

    #[test]
    fn test_to_dec_string_wide_no_overflow() {
        // Regression: values wider than 128 bits used to overflow the u128
        // accumulator in to_dec_string and panic (UVM prints 4096-bit
        // uvm_bitstream_t fields). Must produce the exact decimal instead.
        assert_eq!(
            Value::ones(128).to_dec_string(),
            "340282366920938463463374607431768211455"
        );
        assert_eq!(
            Value::ones(256).to_dec_string(),
            "115792089237316195423570985008687907853269984665640564039457584007913129639935"
        );
        // Small magnitude carried in a wide storage still prints plainly.
        assert_eq!(Value::from_u64(12345, 200).to_dec_string(), "12345");
        assert_eq!(Value::from_u64(0, 200).to_dec_string(), "0");
        // Signed wide all-ones is -1 (two's complement, no shift overflow).
        let mut neg1 = Value::ones(128);
        neg1.is_signed = true;
        assert_eq!(neg1.to_dec_string(), "-1");
        // Signed wide most-negative: MSB set, rest zero at width 128 => -2^127.
        let mut most_neg = Value::from_u64(0, 128);
        most_neg.set_bit(127, LogicBit::One);
        most_neg.is_signed = true;
        assert_eq!(
            most_neg.to_dec_string(),
            "-170141183460469231731687303715884105728"
        );
    }
}

// Compatibility shims for the simulator
impl Value {
    /// Check if the value represents a nonzero / true condition
    #[inline]
    pub fn is_true(&self) -> bool {
        self.is_nonzero().unwrap_or(false)
    }

    /// Check if the value has any unknown (X/Z) bits
    #[inline]
    pub fn has_unknown(&self) -> bool {
        self.has_xz()
    }

    /// Create a value with all bits set to 1
    #[inline]
    pub fn ones(width: u32) -> Self {
        Self::all_ones(width)
    }

    /// Decimal string representation
    pub fn to_dec_string(&self) -> String {
        if self.is_real {
            return format!("{:?}", self.to_f64());
        }
        if self.has_unknown() {
            // §21.2.1.2 unknown casing for `%d`: a value that is entirely x
            // prints `x`, entirely z prints `z`, and one that mixes unknown with
            // known bits (or x with z) prints uppercase `X`/`Z`. The old code
            // always returned lowercase `x`, losing z and mis-casing partials.
            let (mut n_x, mut n_z) = (0u32, 0u32);
            for i in 0..self.width as usize {
                match self.get_bit(i) {
                    LogicBit::X => n_x += 1,
                    LogicBit::Z => n_z += 1,
                    _ => {}
                }
            }
            let w = self.width;
            let ch = if n_x == w {
                'x'
            } else if n_z == w {
                'z'
            } else if n_x > 0 {
                'X'
            } else {
                'Z'
            };
            return ch.to_string();
        }
        if self.width <= 64 {
            if self.is_signed {
                if let Some(v) = self.to_i64() {
                    return format!("{}", v);
                }
            }
            if let Some(v) = self.to_u64() {
                return format!("{}", v);
            }
        }
        // Wide value (> 64 bits): a fixed-width integer accumulator would
        // overflow for anything wider than 128 bits (UVM prints fields such
        // as the 4096-bit `uvm_bitstream_t`), so build the decimal string
        // with a schoolbook base-10 accumulator that handles any width.
        let width = self.width as usize;
        let neg = self.is_signed && self.get_bit(width - 1) == LogicBit::One;

        // Magnitude bits, LSB at index 0. For a negative signed value take
        // the two's-complement (invert + 1) so we print the magnitude.
        let mut mag: Vec<u8> = (0..width)
            .map(|i| (self.get_bit(i) == LogicBit::One) as u8)
            .collect();
        if neg {
            for b in mag.iter_mut() {
                *b ^= 1;
            }
            let mut carry = 1u8;
            for b in mag.iter_mut() {
                let sum = *b + carry;
                *b = sum & 1;
                carry = sum >> 1;
                if carry == 0 {
                    break;
                }
            }
        }

        // Convert magnitude (MSB→LSB) to little-endian decimal digits:
        // digits = digits * 2 + bit, propagating base-10 carries.
        let mut digits: Vec<u8> = vec![0];
        for i in (0..width).rev() {
            let mut carry = mag[i];
            for d in digits.iter_mut() {
                let v = *d * 2 + carry;
                *d = v % 10;
                carry = v / 10;
            }
            while carry > 0 {
                digits.push(carry % 10);
                carry /= 10;
            }
        }

        let mut s = String::with_capacity(digits.len() + neg as usize);
        if neg {
            s.push('-');
        }
        for d in digits.iter().rev() {
            s.push((b'0' + d) as char);
        }
        s
    }

    #[inline]
    fn sv_byte_at(&self, bi: usize) -> u8 {
        let num_bytes = self.width.div_ceil(8) as usize;
        if bi >= num_bytes {
            return 0;
        }
        let w = core::cmp::min(8, self.width as usize - bi * 8);
        let mask = if w == 8 { 0xffu64 } else { (1u64 << w) - 1 };
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                let lo = bi * 8;
                let v = (val_bits >> lo) & mask;
                let x = (xz_bits >> lo) & mask;
                ((v & !x) & 0xff) as u8
            }
            ValueStorage::Wide2State(val) => {
                let word = bi / 8;
                let shift = (bi % 8) * 8;
                let v = (val[word] >> shift) & mask;
                (v & 0xff) as u8
            }
            ValueStorage::Wide4State(buf) => {
                let (val, xz) = buf.split_at(buf.len() / 2);
                let word = bi / 8;
                let shift = (bi % 8) * 8;
                let v = (val[word] >> shift) & mask;
                let x = (xz[word] >> shift) & mask;
                ((v & !x) & 0xff) as u8
            }
            ValueStorage::Bytes(bytes) => {
                if self.width as usize == bytes.len() * 8 {
                    bytes[bytes.len() - 1 - bi]
                } else {
                    let word = bi / 8;
                    let shift = (bi % 8) * 8;
                    let v = (ValueStorage::bytes_word(bytes, word) >> shift) & mask;
                    (v & 0xff) as u8
                }
            }
        }
    }

    #[inline]
    fn sv_content_byte_range(&self) -> usize {
        if let ValueStorage::Bytes(bytes) = &self.storage
            && self.width as usize == bytes.len() * 8
        {
            let skip = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
            return bytes.len() - skip;
        }
        let num_bytes = self.width.div_ceil(8) as usize;
        for bi in (0..num_bytes).rev() {
            if self.sv_byte_at(bi) != 0 {
                return bi + 1;
            }
        }
        0
    }

    /// Zero-allocation byte length of a SystemVerilog string `Value`
    /// (identical to `self.sv_string_bytes().len()`).
    #[inline]
    pub fn sv_string_len(&self) -> usize {
        self.sv_content_byte_range()
    }

    /// Zero-allocation character read at index `idx` (`0` = leftmost byte);
    /// returns `0` when out of bounds.
    #[inline]
    pub fn sv_string_getc(&self, idx: usize) -> u8 {
        let len = self.sv_content_byte_range();
        if idx >= len {
            0
        } else {
            self.sv_byte_at(len - 1 - idx)
        }
    }

    /// Zero-allocation lexicographic byte comparison matching `Simulator::sv_strcmp`.
    pub fn sv_string_cmp(&self, other: &Self, icase: bool) -> i64 {
        if let (ValueStorage::Bytes(ab), ValueStorage::Bytes(bb)) = (&self.storage, &other.storage)
            && self.width as usize == ab.len() * 8
            && other.width as usize == bb.len() * 8
        {
            if Arc::ptr_eq(ab, bb) {
                return 0;
            }
            let a_skip = ab.iter().position(|&b| b != 0).unwrap_or(ab.len());
            let b_skip = bb.iter().position(|&b| b != 0).unwrap_or(bb.len());
            let a = &ab[a_skip..];
            let b = &bb[b_skip..];
            if !icase {
                for (&ba, &bb) in a.iter().zip(b.iter()) {
                    if ba != bb {
                        return i64::from(ba) - i64::from(bb);
                    }
                }
            } else {
                for (&ba, &bb) in a.iter().zip(b.iter()) {
                    let ca = ba.to_ascii_lowercase();
                    let cb = bb.to_ascii_lowercase();
                    if ca != cb {
                        return i64::from(ca) - i64::from(cb);
                    }
                }
            }
            return match a.len().cmp(&b.len()) {
                std::cmp::Ordering::Less => -1,
                std::cmp::Ordering::Equal => 0,
                std::cmp::Ordering::Greater => 1,
            };
        }
        let la = self.sv_content_byte_range();
        let lb = other.sv_content_byte_range();
        let n = la.min(lb);
        for i in 0..n {
            let mut ba = self.sv_byte_at(la - 1 - i);
            let mut bb = other.sv_byte_at(lb - 1 - i);
            if icase {
                ba = ba.to_ascii_lowercase();
                bb = bb.to_ascii_lowercase();
            }
            if ba != bb {
                return i64::from(ba) - i64::from(bb);
            }
        }
        match la.cmp(&lb) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        }
    }

    /// Inclusive substring `[start..=end]` as a string `Value`, or empty `""`
    /// (`Value::zero(0)`) if `start > end` or `end >= len`.
    pub fn sv_string_slice(&self, start: usize, end: usize) -> Self {
        if let ValueStorage::Bytes(bytes) = &self.storage
            && self.width as usize == bytes.len() * 8
        {
            let skip = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
            let content = &bytes[skip..];
            if content.is_empty() || start > end || end >= content.len() {
                return Self::zero(0);
            }
            if start == 0 && end + 1 == content.len() && skip == 0 {
                let mut r = self.clone();
                r.is_signed = false;
                return r;
            }
            return Self::from_bytes(&content[start..=end]);
        }
        let len = self.sv_content_byte_range();
        if len == 0 || start > end || end >= len {
            return Self::zero(0);
        }
        if !self.has_xz() && self.width as usize == len * 8 {
            let mut r = self.range_select((len - 1 - start) * 8 + 7, (len - 1 - end) * 8);
            r.is_signed = false;
            return r;
        }
        let mut out = Vec::with_capacity(end - start + 1);
        for idx in start..=end {
            out.push(self.sv_byte_at(len - 1 - idx));
        }
        Self::from_bytes(&out)
    }

    /// Convert a literal or integral `Value` to `string` by stripping all
    /// NUL (`\0`) bytes (§6.16). Zero-allocates when clean and NUL-free.
    pub fn sv_string_strip_nul(&self) -> Self {
        if let ValueStorage::Bytes(bytes) = &self.storage
            && self.width as usize == bytes.len() * 8
        {
            if !bytes.contains(&0) {
                let mut r = self.clone();
                r.is_signed = false;
                return r;
            }
            let stripped: Vec<u8> = bytes.iter().copied().filter(|&b| b != 0).collect();
            return Self::from_bytes(&stripped);
        }
        let len = self.sv_content_byte_range();
        if len == 0 {
            return Self::zero(0);
        }
        if !self.has_xz()
            && self.width as usize == len * 8
            && (0..len).all(|bi| self.sv_byte_at(bi) != 0)
        {
            let mut r = self.clone();
            r.is_signed = false;
            return r;
        }
        let mut out = Vec::with_capacity(len);
        for bi in (0..len).rev() {
            let b = self.sv_byte_at(bi);
            if b != 0 {
                out.push(b);
            }
        }
        Self::from_bytes(&out)
    }

    /// Zero-copy borrow of big-endian string content bytes (leading widening
    /// NULs trimmed) when backed by `ValueStorage::Bytes`.
    pub fn sv_string_bytes_cow(&self) -> std::borrow::Cow<'_, [u8]> {
        if let ValueStorage::Bytes(bytes) = &self.storage
            && self.width as usize == bytes.len() * 8
        {
            let start = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
            return std::borrow::Cow::Borrowed(&bytes[start..]);
        }
        std::borrow::Cow::Owned(self.sv_string_bytes())
    }

    /// The value's bytes as string content, big-endian (MSB first), with the
    /// LEADING NUL bytes introduced by widening trimmed. Zero bytes at or
    /// below the first nonzero byte are kept: they are genuine content —
    /// §21.2.1.4 unformatted `%u`/`%z` dumps end in alignment NULs that
    /// `len()`/`getc()` must observe.
    pub fn sv_string_bytes(&self) -> Vec<u8> {
        if let ValueStorage::Bytes(bytes) = &self.storage
            && self.width as usize == bytes.len() * 8
        {
            let start = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
            return bytes[start..].to_vec();
        }
        let num_bytes = self.width.div_ceil(8) as usize;
        let mut out: Vec<u8> = Vec::with_capacity(num_bytes);
        let mut started = false;
        // String values carry no X/Z bits: read each byte straight from its
        // value word. String building (`s = {s, x}`) converts the whole
        // accumulated value on every append, so this runs per character.
        if let Some((val, xz)) = self.storage.wide_planes()
            && xz.iter().all(|&w| w == 0)
        {
            for bi in (0..num_bytes).rev() {
                let mut byte = (val[bi / 8] >> ((bi % 8) * 8)) as u8;
                let w = self.width as usize - bi * 8;
                if w < 8 {
                    byte &= ((1u16 << w) - 1) as u8;
                }
                if byte != 0 {
                    started = true;
                }
                if started {
                    out.push(byte);
                }
            }
            return out;
        }
        // Whole bytes via the SWAR slice reader (word extraction) instead of
        // eight get_bit calls per byte — string values are wide (one byte per
        // char) and this ran per formatted UVM message.
        for bi in (0..num_bytes).rev() {
            let lo = bi * 8;
            let w = core::cmp::min(8, self.width as usize - lo);
            let (v, xz) = self.slice_bits_swar(lo, w);
            // get_bit == One only when val=1 AND xz=0 — an X bit (val=1,
            // xz=1 in this encoding) must keep reading as 0 here.
            let byte = ((v & !xz) & 0xff) as u8;
            if byte != 0 {
                started = true;
            }
            if started {
                out.push(byte);
            }
        }
        out
    }

    /// Convert packed bytes to a SystemVerilog-style string. Each byte maps
    /// to one char (Latin-1, the inverse of `from_string`), so raw bytes
    /// above 0x7F survive a round-trip instead of becoming U+FFFD.
    pub fn to_sv_string(&self) -> String {
        let bytes = self.sv_string_bytes_cow();
        if bytes.is_ascii() {
            // ASCII is already valid UTF-8 with one byte per char.
            return match bytes {
                std::borrow::Cow::Borrowed(sl) => {
                    String::from_utf8_lossy(sl).into_owned()
                }
                std::borrow::Cow::Owned(v) => String::from_utf8(v).unwrap_or_default(),
            };
        }
        bytes.iter().map(|&b| b as char).collect()
    }

    /// §6.16.4/§6.16.5 `toupper`/`tolower` directly over SV string bytes
    /// without building an intermediate `String`. Returns a ref-counted clone
    /// when already normalized as `Bytes`.
    pub fn sv_string_ascii_case(&self, upper: bool) -> Self {
        let bytes = self.sv_string_bytes_cow();
        let convert = |b: u8| if upper { b.to_ascii_uppercase() } else { b.to_ascii_lowercase() };
        if matches!(self.storage, ValueStorage::Bytes(_))
            && bytes.len() * 8 == self.width as usize
            && bytes.iter().all(|&b| convert(b) == b)
        {
            let mut r = self.clone();
            r.is_signed = false;
            return r;
        }
        let mut out = Vec::with_capacity(bytes.len());
        out.extend(bytes.iter().map(|&b| convert(b)));
        Self::from_bytes(&out)
    }

    /// §6.16.4 `s.putc(idx, ch)` returning the updated string `Value`
    /// (`self.clone()` on out-of-range index or NUL `ch`).
    pub fn sv_string_putc(&self, idx: i64, ch: u8) -> Self {
        let bytes = self.sv_string_bytes_cow();
        if idx < 0 || (idx as usize) >= bytes.len() || ch == 0 {
            return self.clone();
        }
        let i = idx as usize;
        if bytes[i] == ch
            && matches!(self.storage, ValueStorage::Bytes(_))
            && bytes.len() * 8 == self.width as usize
        {
            let mut r = self.clone();
            r.is_signed = false;
            return r;
        }
        let mut out = bytes.into_owned();
        out[i] = ch;
        Self::from_bytes(&out)
    }

    /// In-place `putc` optimization: updates the `Arc<[u8]>` buffer directly
    /// without allocating when uniquely owned (`Arc::get_mut`) and free of
    /// leading widening NULs. Returns `true` if modified.
    pub fn sv_string_putc_in_place(&mut self, idx: i64, ch: u8) -> bool {
        if idx < 0 || ch == 0 {
            return false;
        }
        let i = idx as usize;
        if let ValueStorage::Bytes(ref mut arc) = self.storage
            && self.width as usize == arc.len() * 8
            && arc.first().copied() != Some(0)
        {
            if i >= arc.len() {
                return false;
            }
            if arc[i] == ch {
                self.is_signed = false;
                return true;
            }
            if let Some(slice) = Arc::get_mut(arc) {
                slice[i] = ch;
                self.is_signed = false;
                return true;
            }
        }
        let next = self.sv_string_putc(idx, ch);
        let len = self.sv_content_byte_range();
        if i >= len {
            return false;
        }
        *self = next;
        true
    }

    /// Concatenate SV string parts into a single `string` `Value` using one
    /// buffer allocation (`sv_string_bytes_cow` avoids per-operand `Vec<u8>`).
    pub fn sv_string_concat_refs<'a, I>(parts: I) -> Self
    where
        I: IntoIterator<Item = &'a Value>,
    {
        let mut out: Vec<u8> = Vec::new();
        for part in parts {
            out.extend_from_slice(&part.sv_string_bytes_cow());
        }
        Self::from_bytes(&out)
    }

    /// Hex string representation
    pub fn to_hex_string(&self) -> String {
        self.to_hex()
    }

    /// Binary string representation  
    pub fn to_bin_string(&self) -> String {
        self.to_bin()
    }

    /// The value of the digits of an integer literal (`NumberLiteral::Integer`
    /// text) at `width`. §5.7.1: a source literal never carries a sign (`-1`
    /// is unary minus applied to `1`), but the elaborator writes a negative
    /// value it substitutes or folds, such as a genvar (§27.4), as one
    /// decimal token `-2`, which constant evaluation reads as negative. The
    /// literal's cached value is not serialized, so a design loaded from the
    /// design cache or an artifact evaluates that text again: read it as the
    /// two's complement of the magnitude (`from_str_radix` leaves a sign to
    /// the caller and reads it as x).
    pub fn from_literal_text(s: &str, radix: u32, width: u32) -> Self {
        match s.strip_prefix('-') {
            Some(magnitude) if magnitude.bytes().next().is_some_and(|b| b.is_ascii_digit()) => {
                Self::from_str_radix(magnitude, radix, width).negate()
            }
            _ => Self::from_str_radix(s, radix, width),
        }
    }

    /// Parse from a string with given radix (2, 8, 10, 16)
    pub fn from_str_radix(s: &str, radix: u32, width: u32) -> Self {
        let s = s.trim();
        let s: std::borrow::Cow<str> = if s.contains('_') {
            std::borrow::Cow::Owned(s.replace('_', ""))
        } else {
            std::borrow::Cow::Borrowed(s)
        };
        if s.contains('x')
            || s.contains('X')
            || s.contains('z')
            || s.contains('Z')
            || s.contains('?')
        {
            // XEZIM_X_LITERAL_TO_ZERO=1: coerce X/Z literals in source to 0,
            // matching Verilator's 2-state behavior. Useful for designs that
            // use `{N{1'bx}}` as a "don't care" assertion in case-mux defaults
            // (e.g. XuanTie c910's ct_iu_rbus.v) where the don't-care actually
            // gets sampled and poisons downstream registers in 4-state sims.
            // Cached on first call — env lookup is too slow for the hot path.
            use std::sync::OnceLock;
            static X_TO_ZERO: OnceLock<bool> = OnceLock::new();
            let x_to_zero = *X_TO_ZERO.get_or_init(|| {
                std::env::var("XEZIM_X_LITERAL_TO_ZERO")
                    .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
                    .unwrap_or(false)
            });
            if x_to_zero {
                // Coerce X only (not Z or ?) — Z and ? are kept because:
                //  - ? is the wildcard syntax for casez/casex case labels
                //  - Z is high-impedance, semantically distinct from X
                // Coercing them would break wildcard pattern matching in case
                // statements that use `?` as "don't care" bits.
                let cleaned: String = s
                    .chars()
                    .map(|c| match c {
                        'x' | 'X' => '0',
                        _ => c,
                    })
                    .collect();
                if !cleaned.contains('z') && !cleaned.contains('Z') && !cleaned.contains('?') {
                    return Self::from_str_radix(&cleaned, radix, width);
                }
                // Continue with normal parsing — Z/? bits preserved.
            }
            // Parse with unknown bits
            let mut val = Self::zero(width);
            let bits_per_digit = match radix {
                2 => 1,
                8 => 3,
                16 => 4,
                _ => {
                    // IEEE 1800-2017 §5.7.1: a decimal literal's value may be a
                    // SINGLE `x` or a SINGLE `z`/`?` (underscores already
                    // stripped) standing for a whole all-unknown/all-hi-Z value —
                    // never multiple such digits, never mixed with numeric
                    // digits, never a mix of x and z. The parser rejects those
                    // malformed forms (see validate_number_literal); here we only
                    // render the two legal single-digit cases. A lone `z`/`?`
                    // fills all bits with Z (previously mis-rendered as all-X).
                    if s.len() == 1 {
                        match s.as_bytes()[0] {
                            b'x' | b'X' => return Self::new(width),
                            b'z' | b'Z' | b'?' => {
                                let mut v = Self::zero(width);
                                for b in 0..width as usize {
                                    v.set_bit(b, LogicBit::Z);
                                }
                                return v;
                            }
                            _ => {}
                        }
                    }
                    // Malformed decimal (multi/mixed x/z): the parser should have
                    // already reported this. Fall back to all-X defensively.
                    return Self::new(width);
                }
            };
            for (i, ch) in s.chars().rev().enumerate() {
                let bit_pos = i * bits_per_digit;
                match ch {
                    'x' | 'X' => {
                        for b in 0..bits_per_digit {
                            if bit_pos + b < width as usize {
                                val.set_bit(bit_pos + b, LogicBit::X);
                            }
                        }
                    }
                    'z' | 'Z' | '?' => {
                        for b in 0..bits_per_digit {
                            if bit_pos + b < width as usize {
                                val.set_bit(bit_pos + b, LogicBit::Z);
                            }
                        }
                    }
                    _ => {
                        if let Some(digit) = ch.to_digit(radix) {
                            for b in 0..bits_per_digit {
                                if bit_pos + b < width as usize {
                                    val.set_bit(
                                        bit_pos + b,
                                        if (digit >> b) & 1 == 1 {
                                            LogicBit::One
                                        } else {
                                            LogicBit::Zero
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
            // IEEE §5.7.1: If the MSB digit is x, upper bits fill with x.
            // If the MSB digit is z, upper bits fill with z.
            // Otherwise, upper bits fill with 0.
            let specified_bits = s.chars().count() * bits_per_digit;
            if specified_bits < width as usize {
                let msb_char = s.chars().next().unwrap_or('0');
                let fill = match msb_char {
                    'x' | 'X' => LogicBit::X,
                    'z' | 'Z' | '?' => LogicBit::Z,
                    _ => LogicBit::Zero,
                };
                if fill != LogicBit::Zero {
                    for b in specified_bits..width as usize {
                        val.set_bit(b, fill);
                    }
                }
            }
            val
        } else {
            // Pure numeric
            if let Ok(v) = u64::from_str_radix(&s, radix) {
                return Self::from_u64(v, width);
            }
            // Wide value: parse digit-by-digit for radices that are powers of 2.
            let bits_per_digit = match radix {
                2 => 1,
                8 => 3,
                16 => 4,
                _ => 0,
            };
            if bits_per_digit == 0 {
                // Decimal with no power-of-two digit decomposition: accumulate
                // the digits rather than giving up and reading 0.
                return Self::from_decimal_str(&s, width);
            }
            let mut val = Self::zero(width);
            for (i, ch) in s.chars().rev().enumerate() {
                let bit_pos = i * bits_per_digit;
                if let Some(digit) = ch.to_digit(radix) {
                    for b in 0..bits_per_digit {
                        if bit_pos + b < width as usize {
                            val.set_bit(
                                bit_pos + b,
                                if (digit >> b) & 1 == 1 {
                                    LogicBit::One
                                } else {
                                    LogicBit::Zero
                                },
                            );
                        }
                    }
                }
            }
            val
        }
    }

    /// Parse an unsigned decimal magnitude into a `Value` of `width`.
    ///
    /// `from_str_radix` hands this whatever its `u64::from_str_radix` fast
    /// path rejects — a decimal literal too wide for `u64`, or simply wider
    /// than the destination. Radix 2/8/16 read their bits straight out of the
    /// digits; decimal has no such decomposition, so the value is built as
    /// little-endian u64 limbs by multiply-accumulate and truncated to `width`
    /// on the way in. That truncation is the mod-2^`width` wrap §5.7.1
    /// prescribes for an oversized literal, and it is what makes the u128
    /// accumulator case exact rather than merely wrapping: reducing mod 2^128
    /// and then mod 2^`width` is the same as reducing once, because `width`
    /// never exceeds 128 there.
    ///
    /// A string with no digits in it, or with anything besides `[0-9]`, is
    /// malformed and reads all-X — the answer `from_str_radix`'s
    /// malformed-decimal branch already gives. The narrow path rejects those
    /// inputs outright, so answering the same way here keeps `'d12ab` from
    /// quietly reading as `12` into a 160-bit destination while it reads X
    /// into a 32-bit one. A leading `+` is tolerated because
    /// `u64::from_str_radix` tolerates one — the two paths must not disagree
    /// about the same text. A leading `-` is rejected outright: the callers
    /// that accept a sign (`$sscanf`, `$value$plusargs`) peel it off and apply
    /// it at the destination width themselves, so `-5` arriving here is a
    /// caller bug, and answering `5` is the one reply that would hide it.
    fn from_decimal_str(s: &str, width: u32) -> Value {
        let width = Self::cap_width(width);
        let digits = s.strip_prefix('+').unwrap_or(s);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Self::new(width);
        }
        if width <= 128 {
            let mut acc: u128 = 0;
            for b in digits.bytes() {
                acc = acc.wrapping_mul(10).wrapping_add((b - b'0') as u128);
            }
            if width <= 64 {
                return Self::from_u64(acc as u64, width);
            }
            return Self::from_u128(acc, width);
        }
        // Wider than the accumulator: exactly one pass over the digits,
        // limbs = limbs * 10 + digit. The limb vector is sized to `width`, so
        // a carry out of the top word is the truncation and is dropped, and a
        // forty-digit literal costs no more than a short one.
        let mut limbs = vec![0u64; ValueStorage::wide_nwords(width)];
        for b in digits.bytes() {
            let mut carry = 0u64;
            for w in limbs.iter_mut() {
                let prod = (*w as u128) * 10 + carry as u128;
                *w = prod as u64;
                carry = (prod >> 64) as u64;
            }
            let mut carry = (b - b'0') as u64;
            for w in limbs.iter_mut() {
                let sum = (*w as u128) + carry as u128;
                *w = sum as u64;
                carry = (sum >> 64) as u64;
                // Remaining words are unchanged.
                if carry == 0 {
                    break;
                }
            }
        }
        let storage = ValueStorage::wide_from_val_words(&limbs, width);
        Value {
            storage,
            width,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Select a single bit
    ///
    /// Hot path (inline source, index inside the vector) is a shift and two
    /// masks that build the 1-bit result directly. The old body always went
    /// `Value::zero(1)` + `set_bit(0, …)`, i.e. a construct-then-read-modify-
    /// write through a `match` on the storage enum, and was an out-of-line
    /// cross-crate call on top (no `#[inline]`, `lto = false`).
    #[inline]
    pub fn bit_select(&self, index: usize) -> Value {
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                // `index < 64` keeps the shifts in range for the (rare) inline
                // value whose declared width exceeds 64.
                if index < self.width as usize && index < 64 {
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: (*val_bits >> index) & 1,
                            xz_bits: (*xz_bits >> index) & 1,
                        },
                        width: 1,
                        is_signed: false,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
            ValueStorage::Wide2State(val) => {
                if index < self.width as usize {
                    let code = ValueStorage::wide_get(val, &[], index) as u64;
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: code & 1,
                            xz_bits: (code >> 1) & 1,
                        },
                        width: 1,
                        is_signed: false,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
            ValueStorage::Wide4State(buf) => {
                if index < self.width as usize {
                    let (val, xz) = buf.split_at(buf.len() / 2);
                    let code = ValueStorage::wide_get(val, xz, index) as u64;
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: code & 1,
                            xz_bits: (code >> 1) & 1,
                        },
                        width: 1,
                        is_signed: false,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
            ValueStorage::Bytes(bytes) => {
                if index < self.width as usize {
                    let bit = ValueStorage::bytes_get_code(bytes, index) as u64;
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: bit,
                            xz_bits: 0,
                        },
                        width: 1,
                        is_signed: false,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
        }
        self.bit_select_slow(index)
    }

    #[inline(never)]
    fn bit_select_slow(&self, index: usize) -> Value {
        // §11.5.1: a bit-select address outside the vector bounds reads as x
        // (for a 4-state type). A fill value replicates instead (§5.7.1).
        if (index as u32) >= self.width && !self.is_fill {
            return Value::new(1);
        }
        // Same result as `Value::zero(1)` + `set_bit(0, get_bit(index))` —
        // `get_bit_code`'s code is exactly (xz << 1) | val, which is how
        // `set_bit` lays a `LogicBit` into the two inline words — but built in
        // one step instead of a constructor plus a read-modify-write.
        let code = self.get_bit_code(index) as u64;
        Value {
            storage: ValueStorage::Inline {
                val_bits: code & 1,
                xz_bits: (code >> 1) & 1,
            },
            width: 1,
            is_signed: false,
            is_real: false,
            is_fill: false,
        }
    }

    /// Select a range of bits [left:right] (§11.5.1). Source indices outside
    /// the vector bounds read as x; a fill value (§5.7.1) replicates instead.
    ///
    /// The overwhelmingly common shape — an inline (≤64-bit) source, both
    /// bounds inside the vector — is handled here as a single shift+mask pair
    /// and nothing else. It used to reach the same arithmetic only after
    /// `range_select_zext` had re-derived the width, re-checked `MAX_WIDTH`,
    /// re-matched the storage enum and returned a `Value` that this function
    /// then re-inspected for overhang; the combined body was large enough that
    /// LLVM emitted it out of line despite the `#[inline]`.
    #[inline]
    pub fn range_select(&self, left: usize, right: usize) -> Value {
        if let ValueStorage::Inline { val_bits, xz_bits } = self.storage {
            if !self.is_fill {
                let (lo, hi) = if left >= right {
                    (right, left)
                } else {
                    (left, right)
                };
                // `hi < self.width` implies the whole select is in range, so
                // §11.5.1's x-on-overrun rule cannot fire; `hi < 64` keeps the
                // shift in range and bounds `width` at 64 (no overflow in
                // `hi - lo + 1`).
                if hi < 64 && hi < self.width as usize {
                    let width = hi - lo + 1;
                    let mask = if width == 64 {
                        u64::MAX
                    } else {
                        (1u64 << width) - 1
                    };
                    return Value {
                        storage: ValueStorage::Inline {
                            val_bits: (val_bits >> lo) & mask,
                            xz_bits: (xz_bits >> lo) & mask,
                        },
                        width: width as u32,
                        is_signed: false,
                        is_real: false,
                        is_fill: false,
                    };
                }
            }
        }
        self.range_select_slow(left, right)
    }

    #[inline(never)]
    fn range_select_slow(&self, left: usize, right: usize) -> Value {
        let result = self.range_select_zext(left, right);
        if self.is_fill {
            return result;
        }
        let lo = left.min(right);
        let w = self.width as usize;
        let width = result.width as usize;
        if lo >= w {
            // The entire select is beyond the vector — all bits read x.
            return Value::new(width as u32);
        }
        if lo + width <= w {
            // Fully in range — the fast paths already produced the value.
            return result;
        }
        // Partial overhang: the low bits are real, the high bits read x.
        let mut result = result;
        for i in 0..width {
            if lo + i >= w {
                result.set_bit(i, LogicBit::X);
            }
        }
        result
    }

    /// §11.5.1 part-select with SIGNED source bounds — used for `[l -: w]`
    /// when `l < w-1`, where the low index falls below 0. `hi >= lo`; every
    /// output bit whose source index is <0 or >=width reads x. `is_fill`
    /// values replicate their bit 0 into any position instead.
    pub fn range_select_signed(&self, hi: i64, lo: i64) -> Value {
        let span = hi as i128 - lo as i128 + 1;
        if span <= 0 {
            return Value::zero(0);
        }
        // Dynamic indices can underflow before reaching this helper. Keep the
        // result bounded just like the unsigned slow path; otherwise a single
        // malformed select can walk billions of positions even though Value's
        // constructor has already clamped its allocation.
        let width = if span > Self::MAX_WIDTH as i128 {
            self.width.max(1) as usize
        } else {
            span as usize
        };
        if self.is_fill {
            return self.fill_at(width as u32);
        }

        let source_width = self.width as i64;
        if lo >= 0 && hi < source_width {
            return self.range_select(hi as usize, lo as usize);
        }

        let mut result = Value::new(width as u32); // out-of-range bits stay x
        let valid_lo = lo.max(0);
        let valid_hi = hi.min(source_width - 1);
        if valid_lo > valid_hi {
            return result;
        }

        let dst_start = (valid_lo as i128 - lo as i128) as usize;
        let valid_width = (valid_hi - valid_lo + 1) as usize;
        let src_start = valid_lo as usize;
        for offset in (0..valid_width).step_by(64) {
            let count = (valid_width - offset).min(64);
            let (val_bits, xz_bits) = match &self.storage {
                ValueStorage::Inline { val_bits, xz_bits } => (
                    (*val_bits >> (src_start + offset)),
                    (*xz_bits >> (src_start + offset)),
                ),
                ValueStorage::Wide2State(val) => ValueStorage::wide_extract64(
                    val,
                    &[],
                    self.width,
                    src_start + offset,
                    count,
                ),
                ValueStorage::Wide4State(buf) => {
                    let (val, xz) = buf.split_at(buf.len() / 2);
                    ValueStorage::wide_extract64(val, xz, self.width, src_start + offset, count)
                }
                ValueStorage::Bytes(bytes) => {
                    ValueStorage::bytes_slice64(bytes, self.width, src_start + offset, count)
                }
            };
            result.splice_bits64(dst_start + offset, val_bits, xz_bits, count);
        }
        result
    }

    /// Zero-extending range select (internal). Bits beyond the source width
    /// come back as 0; `range_select` overlays the §11.5.1 x-on-overrun rule.
    #[inline]
    fn range_select_zext(&self, left: usize, right: usize) -> Value {
        let width = if left >= right {
            left - right + 1
        } else {
            right - left + 1
        };
        // LRM §11.5.1: out-of-range part-select bits read as X. A runtime index
        // that underflowed (`sig[v-1:0]` with `v` = 0 at time 0 → left ≈ u32::MAX)
        // requests a slice far beyond the source; building it would allocate a
        // multi-GB (cap-clamped) value and stall settling. Return a bounded all-X
        // value instead. Only fires for absurd widths, so in-range selects (which
        // are never wider than MAX_WIDTH) are unaffected.
        if width > Self::MAX_WIDTH as usize {
            return Value::new(width.min((self.width.max(1)) as usize) as u32);
        }
        let lo = left.min(right);
        // Fast path: Inline source whose extraction fits in 64 bits collapses
        // to a single shift+mask per of (val_bits, xz_bits) instead of `width`
        // iterations of get_bit/set_bit. Profile on c906 hello showed this
        // function consuming 53% of CPU due to the per-bit loop.
        if let ValueStorage::Inline { val_bits, xz_bits } = self.storage {
            // Inline storage is a u64, so only `lo < 64` is shift-safe. An
            // out-of-range part-select (`lo >= 64`, which since Inline ⇒
            // width <= 64 means every requested bit is beyond the value) must
            // not enter the fast path — `val_bits >> lo` would overflow.
            // Fall through to the generic get_bit loop, which returns Zero
            // for bits beyond `self.width` (LRM §11.5.1 out-of-range reads).
            if width <= 64 && lo < 64 {
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                return Value {
                    storage: ValueStorage::Inline {
                        val_bits: (val_bits >> lo) & mask,
                        xz_bits: (xz_bits >> lo) & mask,
                    },
                    width: width as u32,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
        }
        // Fast path: Wide source whose extraction fits in 64 bits packs into
        // an Inline result via a single per-bit accumulate-into-u64 loop,
        // skipping the per-iteration set_bit dispatch overhead. Profile on
        // c906 hello showed Wide→Inline range_select dominating after the
        // Inline→Inline fast path landed (set_bit fan-out was ~40% of
        // range_select self-time on its own).
        if let ValueStorage::Bytes(bytes) = &self.storage {
            if width <= 64 {
                let (val_bits, xz_bits) =
                    ValueStorage::bytes_slice64(bytes, self.width, lo, width);
                return Value {
                    storage: ValueStorage::Inline { val_bits, xz_bits },
                    width: width as u32,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
            if lo % 8 == 0
                && width % 8 == 0
                && lo + width <= self.width as usize
                && self.width as usize == bytes.len() * 8
            {
                let end_byte = bytes.len() - lo / 8;
                let start_byte = bytes.len() - (lo + width) / 8;
                return Self::from_bytes(&bytes[start_byte..end_byte]);
            }
            let n = ValueStorage::wide_nwords(width as u32);
            let top = ValueStorage::top_word_mask(width as u32);
            let (wi0, off) = (lo / 64, lo % 64);
            let mut val = vec![0u64; n].into_boxed_slice();
            for (wi, d) in val.iter_mut().enumerate() {
                let lo64 = ValueStorage::bytes_word(bytes, wi0 + wi) >> off;
                let hi64 = if off > 0 {
                    ValueStorage::bytes_word(bytes, wi0 + wi + 1) << (64 - off)
                } else {
                    0
                };
                *d = lo64 | hi64;
            }
            val[n - 1] &= top;
            return Value {
                storage: ValueStorage::Wide2State(val),
                width: width as u32,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }
        if let Some((sv_p, sx_p)) = self.storage.wide_planes() {
            if width > 64 {
                let n = ValueStorage::wide_nwords(width as u32);
                let top = ValueStorage::top_word_mask(width as u32);
                let (wi0, off) = (lo / 64, lo % 64);
                let extract_plane = |plane: &[u64], dst: &mut [u64]| {
                    for (wi, d) in dst.iter_mut().enumerate() {
                        let lo64 = plane.get(wi0 + wi).copied().unwrap_or(0) >> off;
                        let hi64 = if off > 0 {
                            plane.get(wi0 + wi + 1).copied().unwrap_or(0) << (64 - off)
                        } else {
                            0
                        };
                        *d = lo64 | hi64;
                    }
                    dst[n - 1] &= top;
                };
                let any_xz = if sx_p.is_empty() {
                    false
                } else {
                    let mut src_any = false;
                    for wi in 0..n {
                        let lo64 = sx_p.get(wi0 + wi).copied().unwrap_or(0) >> off;
                        let hi64 = if off > 0 {
                            sx_p.get(wi0 + wi + 1).copied().unwrap_or(0) << (64 - off)
                        } else {
                            0
                        };
                        let w = if wi + 1 == n { (lo64 | hi64) & top } else { lo64 | hi64 };
                        if w != 0 {
                            src_any = true;
                            break;
                        }
                    }
                    src_any
                };
                let storage = if !any_xz {
                    let mut val = vec![0u64; n].into_boxed_slice();
                    extract_plane(sv_p, &mut val);
                    ValueStorage::Wide2State(val)
                } else {
                    let mut buf = vec![0u64; 2 * n].into_boxed_slice();
                    let (val, xz) = buf.split_at_mut(n);
                    extract_plane(sv_p, val);
                    extract_plane(sx_p, xz);
                    ValueStorage::Wide4State(buf)
                };
                return Value {
                    storage,
                    width: width as u32,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
            if width <= 64 {
                let (val_bits, xz_bits) =
                    ValueStorage::wide_extract64(sv_p, sx_p, self.width, lo, width);
                return Value {
                    storage: ValueStorage::Inline { val_bits, xz_bits },
                    width: width as u32,
                    is_signed: false,
                    is_real: false,
                    is_fill: false,
                };
            }
        }
        let mut result = Value::zero(width as u32);
        for i in 0..width {
            result.set_bit(i, self.get_bit(lo + i));
        }
        result
    }

    /// Placeholder kept for binary compatibility — counters were removed
    /// after they confirmed the fast paths cover 100% of c906 calls.
    pub fn dump_range_select_stats() {}

    /// Not-equal comparison
    #[inline]
    pub fn neq(&self, other: &Value) -> Value {
        self.is_not_equal(other)
    }

    /// Less-or-equal comparison
    #[inline]
    pub fn leq(&self, other: &Value) -> Value {
        self.less_equal(other)
    }

    /// Greater-or-equal comparison
    #[inline]
    pub fn geq(&self, other: &Value) -> Value {
        self.greater_equal(other)
    }
}

impl Value {
    /// Copy the storage from another value (used in NBA apply).
    /// `#[inline(always)]` so the `match` on (self.storage, other.storage)
    /// collapses at the call site (LoadSignal hot path in the bytecode VM)
    /// — copy_from accounted for 16% of c910 hello CPU and showed a cache-
    /// stall pattern at the function-entry signal_table[s] load.
    #[inline(always)]
    pub fn copy_from(&mut self, other: &Value) {
        // Fast path: Inline→Inline is just a word-level overwrite (no alloc).
        // Wide→Wide with the same length reuses `self`'s existing Vec buffer
        // via `extend_from_slice` after `clear()`, avoiding the per-iter
        // allocation that `storage.clone()` would do. Mixed variants fall
        // back to the generic clone.
        //
        // Copies `width`, `is_signed`, and `is_real` as well — this is the
        // drop-in equivalent of `*self = other.clone()` minus the heap
        // allocation for Wide values. Before: callers that wanted full-value
        // replace had to write `*self = other.clone()`; they can now use
        // `copy_from` and get the no-alloc benefit for free.
        match (&mut self.storage, &other.storage) {
            (
                ValueStorage::Inline {
                    val_bits: sv,
                    xz_bits: sx,
                },
                ValueStorage::Inline {
                    val_bits: ov,
                    xz_bits: ox,
                },
            ) => {
                *sv = *ov;
                *sx = *ox;
            }
            (ValueStorage::Wide2State(sv), ValueStorage::Wide2State(ov)) if sv.len() == ov.len() => {
                sv.copy_from_slice(ov);
            }
            (ValueStorage::Wide4State(sv), ValueStorage::Wide2State(ov))
                if sv.len() == ov.len() * 2 =>
            {
                let (dval, dxz) = sv.split_at_mut(ov.len());
                dval.copy_from_slice(ov);
                dxz.fill(0);
            }
            (ValueStorage::Wide4State(sv), ValueStorage::Wide4State(ov))
                if sv.len() == ov.len() =>
            {
                sv.copy_from_slice(ov);
            }
            (ValueStorage::Wide2State(sv), ValueStorage::Wide4State(ov))
                if ov.len() == sv.len() * 2 =>
            {
                let (oval, oxz) = ov.split_at(sv.len());
                if oxz.iter().all(|&x| x == 0) {
                    sv.copy_from_slice(oval);
                } else {
                    self.storage = other.storage.clone();
                }
            }
            (ValueStorage::Bytes(sa), ValueStorage::Bytes(oa)) if Arc::ptr_eq(sa, oa) => {}
            _ => {
                self.storage = other.storage.clone();
            }
        }
        self.width = other.width;
        self.is_signed = other.is_signed;
        self.is_real = other.is_real;
        self.is_fill = other.is_fill;
    }
}

/// A string key as stored inside a flat element name (`a[KEY]`): `[`, `]`
/// and `\` become `\(`, `\)` and `\\`, so a name never holds a raw bracket
/// inside a key (§7.8.1 allows any characters). Inverse: `decode_name_key`.
pub fn encode_name_key(key: &str) -> std::borrow::Cow<'_, str> {
    if !key.bytes().any(|b| matches!(b, b'[' | b']' | b'\\')) {
        return std::borrow::Cow::Borrowed(key);
    }
    let mut out = String::with_capacity(key.len() + 4);
    for c in key.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '[' => out.push_str("\\("),
            ']' => out.push_str("\\)"),
            _ => out.push(c),
        }
    }
    std::borrow::Cow::Owned(out)
}

/// Inverse of `encode_name_key`.
pub fn decode_name_key(seg: &str) -> std::borrow::Cow<'_, str> {
    if !seg.contains('\\') {
        return std::borrow::Cow::Borrowed(seg);
    }
    let mut out = String::with_capacity(seg.len());
    let mut chars = seg.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('(') => out.push('['),
            Some(')') => out.push(']'),
            Some(other) => out.push(other),
            None => out.push('\\'),
        }
    }
    std::borrow::Cow::Owned(out)
}

impl Value {
    /// Instance method concat: self ++ other (self is MSB side)
    pub fn concat_with(&self, other: &Value) -> Value {
        Value::concat(&[self.clone(), other.clone()])
    }
}

impl Value {
    /// Create a value with all bits set to X (§6.6.4: a never-driven `trireg`
    /// reads x, unlike other nets' z).
    #[inline]
    pub fn all_x(width: u32) -> Self {
        if width <= 64 {
            // Inline encoding: xz_bits marks X/Z, val_bits picks Z (1) vs X (0).
            Self {
                storage: ValueStorage::Inline {
                    val_bits: 0,
                    xz_bits: Self::mask(width),
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_filled(width, LogicBit::X),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Create a value with all bits set to 1.
    #[inline]
    pub fn all_ones(width: u32) -> Self {
        let width = Self::cap_width(width);
        if width <= 64 {
            Self {
                storage: ValueStorage::Inline {
                    val_bits: Self::mask(width),
                    xz_bits: 0,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_filled(width, LogicBit::One),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }

    /// Return the single bit value when every bit of this non-real, non-fill
    /// integral value is identical (`0`, `1`, `X`, or `Z`), enabling compact
    /// zero-allocation storage for wide default-initialized signals (#721).
    pub fn uniform_bit(&self) -> Option<LogicBit> {
        if self.is_real || self.is_fill || self.width == 0 || self.width != Self::cap_width(self.width) {
            return None;
        }
        match &self.storage {
            ValueStorage::Inline { val_bits, xz_bits } => {
                if self.width > 64 {
                    return None;
                }
                let mask = Self::mask(self.width);
                match (*val_bits, *xz_bits) {
                    (0, 0) => Some(LogicBit::Zero),
                    (v, 0) if v == mask => Some(LogicBit::One),
                    (0, x) if x == mask => Some(LogicBit::X),
                    (v, x) if v == mask && x == mask => Some(LogicBit::Z),
                    _ => None,
                }
            }
            ValueStorage::Wide2State(val) => {
                let n = ValueStorage::wide_nwords(self.width);
                if val.len() != n {
                    return None;
                }
                let last = n - 1;
                let top_mask = ValueStorage::top_word_mask(self.width);
                let (bit, v_word) = if last == 0 {
                    match val[0] {
                        0 => (LogicBit::Zero, 0),
                        v if v == top_mask => (LogicBit::One, u64::MAX),
                        _ => return None,
                    }
                } else {
                    match val[0] {
                        0 => (LogicBit::Zero, 0),
                        u64::MAX => (LogicBit::One, u64::MAX),
                        _ => return None,
                    }
                };
                for &w in &val[1..last] {
                    if w != v_word {
                        return None;
                    }
                }
                if val[last] != (v_word & top_mask) {
                    return None;
                }
                Some(bit)
            }
            ValueStorage::Wide4State(buf) => {
                let n = ValueStorage::wide_nwords(self.width);
                if buf.len() != 2 * n {
                    return None;
                }
                let (val, xz) = buf.split_at(n);
                let last = n - 1;
                let top_mask = ValueStorage::top_word_mask(self.width);
                let (bit, v_word, x_word) = if last == 0 {
                    match (val[0], xz[0]) {
                        (0, 0) => (LogicBit::Zero, 0, 0),
                        (v, 0) if v == top_mask => (LogicBit::One, u64::MAX, 0),
                        (0, x) if x == top_mask => (LogicBit::X, 0, u64::MAX),
                        (v, x) if v == top_mask && x == top_mask => {
                            (LogicBit::Z, u64::MAX, u64::MAX)
                        }
                        _ => return None,
                    }
                } else {
                    match (val[0], xz[0]) {
                        (0, 0) => (LogicBit::Zero, 0, 0),
                        (u64::MAX, 0) => (LogicBit::One, u64::MAX, 0),
                        (0, u64::MAX) => (LogicBit::X, 0, u64::MAX),
                        (u64::MAX, u64::MAX) => (LogicBit::Z, u64::MAX, u64::MAX),
                        _ => return None,
                    }
                };
                for i in 1..last {
                    if val[i] != v_word || xz[i] != x_word {
                        return None;
                    }
                }
                if val[last] != (v_word & top_mask) || xz[last] != (x_word & top_mask) {
                    return None;
                }
                Some(bit)
            }
            ValueStorage::Bytes(bytes) => {
                if bytes.is_empty() || self.width as usize != bytes.len() * 8 {
                    return None;
                }
                let b0 = bytes[0];
                let bit = match b0 {
                    0x00 => LogicBit::Zero,
                    0xFF => LogicBit::One,
                    _ => return None,
                };
                bytes.iter().all(|&b| b == b0).then_some(bit)
            }
        }
    }

    /// Create a value with all bits set to Z
    #[inline]
    pub fn all_z(width: u32) -> Self {
        if width <= 64 {
            // For inline: xz_bits = all 1s (marks X/Z), val_bits = all 1s (Z vs X)
            let mask = Self::mask(width);
            Self {
                storage: ValueStorage::Inline {
                    val_bits: mask,
                    xz_bits: mask,
                },
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        } else {
            Self {
                storage: ValueStorage::wide_filled(width, LogicBit::Z),
                width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            }
        }
    }
}

#[cfg(test)]
mod wide_probe_tests {
    use super::*;

    #[test]
    fn from_bits_roundtrip() {
        let mut s = ValueStorage::wide_zeroed(96);
        s.wide_set(0, LogicBit::One);
        s.wide_set(2, LogicBit::One);
        s.wide_set(95, LogicBit::One);
        let (val, xz) = s.wide_planes().unwrap();
        assert_eq!(ValueStorage::wide_get(val, xz, 0), LogicBit::One);
        assert_eq!(ValueStorage::wide_get(val, xz, 1), LogicBit::Zero);
        assert_eq!(ValueStorage::wide_get(val, xz, 2), LogicBit::One);
        assert_eq!(ValueStorage::wide_get(val, xz, 95), LogicBit::One);
        assert_eq!(val[0], 0b101);
        assert_eq!(val[1], 1u64 << 31);
        assert!(xz.is_empty());
    }

    #[test]
    fn concat_wide_probe() {
        let hn = Value::from_u64(0b101, 3);
        let z = Value::zero(93);
        let c = Value::concat(&[z, hn]);
        assert_eq!(c.width, 96);
        assert_eq!(c.get_bit(0), LogicBit::One, "bit0");
        assert_eq!(c.get_bit(1), LogicBit::Zero, "bit1");
        assert_eq!(c.get_bit(2), LogicBit::One, "bit2");
        assert_eq!(c.to_u128() & 0x7, 0b101);
    }
}

#[cfg(test)]
mod scalar_code_tests {
    use super::*;

    #[test]
    fn scalar_code_tracks_all_four_states() {
        let mut value = Value::zero(1);
        for code in [1, 2, 3, 0] {
            assert!(value.set_scalar_code(code));
            assert_eq!(value.get_bit_code(0), code);
            assert!(!value.set_scalar_code(code));
        }
    }
}

#[cfg(test)]
mod packed_string_tests {
    use super::*;

    /// §6.16: strings pack bytes from right to left across storage words.
    #[test]
    fn string_packing_preserves_every_byte_and_width() {
        for len in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65, 257] {
            for latin1 in [false, true] {
                let bytes: Vec<u8> = (0..len)
                    .map(|i| ((i * 73 + 19) % if latin1 { 256 } else { 128 }) as u8)
                    .collect();
                let text: String = bytes.iter().map(|&b| b as char).collect();
                let value = Value::from_string(&text);
                assert_eq!(value.width, (len * 8) as u32);
                assert!(!value.is_signed && !value.is_real && !value.is_fill);
                for (i, byte) in bytes.iter().rev().enumerate() {
                    for bit in 0..8 {
                        let expected = if byte & (1 << bit) == 0 {
                            LogicBit::Zero
                        } else {
                            LogicBit::One
                        };
                        assert_eq!(value.get_bit(i * 8 + bit), expected);
                    }
                }
                assert_eq!(value.to_sv_string(), text);
            }
        }
    }

    #[test]
    fn wide_string_preserves_embedded_and_trailing_nuls() {
        let text = "\0abcdefg\0\u{ff}hijklmn\0";
        let value = Value::from_string(text);
        assert_eq!(value.width, text.chars().count() as u32 * 8);
        assert_eq!(value.to_sv_string(), text.trim_start_matches('\0'));
    }

    #[test]
    fn zero_alloc_string_helpers_and_nul_strip() {
        // Inline and wide values, leading/embedded/trailing NULs, >=0x80 bytes, all-X
        let empty = Value::zero(0);
        assert_eq!(empty.sv_string_len(), 0);
        assert_eq!(empty.sv_string_getc(0), 0);
        assert_eq!(empty.sv_string_slice(0, 0), Value::zero(0));
        assert_eq!(empty.sv_string_strip_nul(), Value::zero(0));

        let placeholder_x = Value::new(1024);
        assert_eq!(placeholder_x.sv_string_len(), 0);
        assert_eq!(placeholder_x.sv_string_getc(0), 0);
        assert_eq!(placeholder_x.sv_string_slice(0, 0), Value::zero(0));
        assert_eq!(placeholder_x.sv_string_strip_nul(), Value::zero(0));

        let short_trailing = Value::from_bytes(&[0x02, 0x42, 0x41, 0x00]);
        assert_eq!(short_trailing.sv_string_len(), 4);
        assert_eq!(short_trailing.sv_string_getc(0), 0x02);
        assert_eq!(short_trailing.sv_string_getc(3), 0x00);
        assert_eq!(short_trailing.sv_string_getc(4), 0);
        assert_eq!(
            short_trailing.sv_string_strip_nul(),
            Value::from_bytes(&[0x02, 0x42, 0x41])
        );

        let wide = Value::from_bytes(b"\0\0hello\0\xffworld\0");
        assert_eq!(wide.sv_string_len(), 13);
        assert_eq!(wide.sv_string_getc(0), b'h');
        assert_eq!(wide.sv_string_getc(5), 0);
        assert_eq!(wide.sv_string_getc(6), 0xff);
        assert_eq!(wide.sv_string_getc(12), 0);
        assert_eq!(wide.sv_string_slice(0, 4), Value::from_bytes(b"hello"));
        assert_eq!(
            wide.sv_string_slice(6, 11),
            Value::from_bytes(b"\xffworld")
        );
        assert_eq!(wide.sv_string_slice(5, 3), Value::zero(0));
        assert_eq!(wide.sv_string_slice(0, 13), Value::zero(0));
        assert_eq!(
            wide.sv_string_strip_nul(),
            Value::from_bytes(b"hello\xffworld")
        );

        let a = Value::from_bytes(b"Abc");
        let b = Value::from_bytes(b"abc");
        let c = Value::from_bytes(b"abcd");
        assert!(a.sv_string_cmp(&b, false) < 0);
        assert_eq!(a.sv_string_cmp(&b, true), 0);
        assert_eq!(b.sv_string_cmp(&c, false), -1);
        assert_eq!(c.sv_string_cmp(&b, false), 1);
    }
}

#[cfg(test)]
mod wide_arith_tests {
    use super::*;

    fn s(v: i64, w: u32) -> Value {
        let mut x = Value::from_u64(v as u64, 64);
        x.is_signed = true;
        x.resize(w)
    }

    /// §11.4.2/§11.4.4: arithmetic and relational operators on operands
    /// wider than 128 bits keep every bit (expectations cross-checked
    /// against the reference simulator).
    #[test]
    fn arithmetic_past_128_bits() {
        let w = 200;
        let one = s(1, w);
        let a = one.shift_left(&Value::from_u64(150, 32));
        let b = s(3, w).shift_left(&Value::from_u64(140, 32));
        assert_eq!(
            a.add(&b).to_hex_string(),
            "00000000000040300000000000000000000000000000000000"
        );
        assert_eq!(
            b.sub(&a).to_dec_string(),
            "-1423066302981235389219248022273373568600375296"
        );
        let m = one
            .shift_left(&Value::from_u64(70, 32))
            .mul(&s(3, w).shift_left(&Value::from_u64(70, 32)));
        assert_eq!(
            m.to_hex_string(),
            "00000000000000300000000000000000000000000000000000"
        );
        let n = s(7, w).shift_left(&Value::from_u64(130, 32)).negate();
        assert_eq!(
            n.div(&s(3, w)).to_dec_string(),
            "-3175968757928758992324829669363169973589"
        );
        assert_eq!(n.modulo(&s(3, w)).to_dec_string(), "-1");
        assert_eq!(s(0, w).sub(&s(1, w)).to_dec_string(), "-1");
        assert_eq!(
            s(-1, 4096).mul(&s(3, 32).resize(4096)).to_dec_string(),
            "-3"
        );
        assert_eq!(
            s(2, w).power(&Value::from_u64(150, 32)).to_hex_string(),
            a.to_hex_string()
        );
        assert_eq!(a.less_than(&b).to_u64(), Some(0));
        assert_eq!(b.less_than(&a).to_u64(), Some(1));
        assert_eq!(a.negate().less_than(&b).to_u64(), Some(1));
        assert_eq!(a.less_equal(&a).to_u64(), Some(1));
        let mut ua = Value::from_u64(1, w).shift_left(&Value::from_u64(199, 32));
        ua = ua.add(&Value::from_u64(12345, w));
        let ub = Value::from_u64(1000, w);
        assert_eq!(
            ua.div(&ub).to_dec_string(),
            "803469022129495137770981046170581301261101496891396417663"
        );
        assert_eq!(ua.modulo(&ub).to_dec_string(), "33");
        assert_eq!(ub.less_than(&ua).to_u64(), Some(1));
        assert!(ua.div(&Value::zero(w)).has_xz());
    }
    /// §11.8.1: unary minus retains signedness at inline and wide widths.
    #[test]
    fn unary_minus_preserves_operand_type() {
        for w in [1, 8, 64, 65, 200] {
            for signed in [false, true] {
                let mut v = Value::from_u64(1, w);
                v.is_signed = signed;
                let result = v.negate();
                assert_eq!(result.width, w);
                assert_eq!(result.is_signed, signed);
                assert_eq!(result, {
                    let mut r = Value::ones(w);
                    r.is_signed = signed;
                    r
                });
                let mut x = Value::new(w);
                x.is_signed = signed;
                assert_eq!(x.negate().is_signed, signed);
                assert!(x.negate().has_xz());
            }
        }
    }
}

#[cfg(test)]
mod ch6_wide_storage_tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    fn hash_of(v: &Value) -> u64 {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    }

    fn reference_reverse_slices(v: &Value, slice: usize) -> Value {
        let total_w = v.width as usize;
        if total_w == 0 || slice == 0 || slice >= total_w {
            return Value {
                storage: v.storage.clone(),
                width: v.width,
                is_signed: false,
                is_real: false,
                is_fill: false,
            };
        }
        let mut out = Value::zero(v.width);
        let full = total_w / slice;
        let rem = total_w % slice;
        for k in 0..full {
            for b in 0..slice {
                out.set_bit((full - 1 - k) * slice + rem + b, v.get_bit(k * slice + b));
            }
        }
        for b in 0..rem {
            out.set_bit(b, v.get_bit(full * slice + b));
        }
        out
    }

    #[test]
    fn wide_storage_eq_hash_and_inline_layout() {
        assert!(Value::inline_layout_ok());
        assert!(matches!(Value::zero(100).storage, ValueStorage::Wide2State(_)));
        assert!(matches!(Value::ones(100).storage, ValueStorage::Wide2State(_)));
        assert!(matches!(Value::from_u64(42, 100).storage, ValueStorage::Wide2State(_)));
        assert!(matches!(Value::from_u128(u128::MAX, 200).storage, ValueStorage::Wide2State(_)));
        assert!(matches!(Value::from_words128([1, 2], 128).storage, ValueStorage::Wide2State(_)));
        assert!(matches!(Value::new(100).storage, ValueStorage::Wide4State(_)));

        let mut cleared = Value::new(128);
        cleared.set_bit(5, LogicBit::One);
        cleared.drop_xz_in_place();
        assert!(matches!(cleared.storage, ValueStorage::Wide4State(_)));
        let two_state = Value::from_u64(1 << 5, 128);
        assert!(matches!(two_state.storage, ValueStorage::Wide2State(_)));
        assert_eq!(cleared, two_state);
        assert_eq!(hash_of(&cleared), hash_of(&two_state));

        let mut zeroed_via_set = Value::all_z(200);
        assert!(zeroed_via_set.set_words(&[0, 0, 0, 0]));
        assert_eq!(zeroed_via_set, Value::zero(200));
        assert_eq!(hash_of(&zeroed_via_set), hash_of(&Value::zero(200)));
    }

    #[test]
    fn bincode_roundtrip_preserves_wire_schema() {
        let cfg = crate::xez_bincode_config();
        let inline = Value::from_inline(0xdead_beef, 0x00ff_00ff, 64);
        let w2 = Value::from_words(&[0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff00, 0x5a], 199);
        let mut w4 = w2.clone();
        w4.set_bit(130, LogicBit::X);
        w4.set_bit(198, LogicBit::Z);
        let mut w4_clean = Value::new(128);
        w4_clean.set_words128([123, 456]);

        for orig in [&inline, &w2, &w4, &w4_clean] {
            let bytes = bincode::serde::encode_to_vec(orig, cfg).unwrap();
            let (dec, used): (Value, usize) = bincode::serde::decode_from_slice(&bytes, cfg).unwrap();
            assert_eq!(used, bytes.len());
            assert_eq!(dec, *orig);
            assert_eq!(hash_of(&dec), hash_of(orig));
        }
        let bytes_clean = bincode::serde::encode_to_vec(&w4_clean, cfg).unwrap();
        let (dec_clean, _): (Value, usize) =
            bincode::serde::decode_from_slice(&bytes_clean, cfg).unwrap();
        assert!(matches!(dec_clean.storage, ValueStorage::Wide2State(_)));
    }

    #[test]
    fn reverse_slices_matches_spec_across_widths_and_xz() {
        for &w in &[0usize, 1, 7, 12, 16, 64, 65, 100, 200] {
            let mut known = Value::zero(w as u32);
            let mut with_xz = Value::zero(w as u32);
            for i in 0..w {
                if (i * 7 + 3) % 3 == 0 {
                    known.set_bit(i, LogicBit::One);
                }
                let bit = match (i * 5 + 1) % 4 {
                    0 => LogicBit::Zero,
                    1 => LogicBit::One,
                    2 => LogicBit::X,
                    _ => LogicBit::Z,
                };
                with_xz.set_bit(i, bit);
            }
            for &slice in &[1usize, 3, 4, 8, 17, 64, 100] {
                assert_eq!(
                    known.reverse_slices(slice),
                    reference_reverse_slices(&known, slice),
                    "known mismatch w={w} slice={slice}"
                );
                assert!(matches!(
                    known.reverse_slices(slice).storage,
                    ValueStorage::Inline { .. } | ValueStorage::Wide2State(_)
                ));
                assert_eq!(
                    with_xz.reverse_slices(slice),
                    reference_reverse_slices(&with_xz, slice),
                    "xz mismatch w={w} slice={slice}"
                );
            }
        }
    }

    #[test]
    fn wide_ops_to_f64_cmp_not_ashr_and_case_eq() {
        // wide_to_f64 exact tie-to-even + sticky + signed negative + X/Z masking
        let p100 = Value::from_u64(1, 128).shift_left(&Value::from_u64(100, 32));
        // 2^100 + 2^(100-53) -> exact midpoint above even mantissa -> wait: LSB of 53-bit mantissa is 0, + half = ties to even (2^100)
        let half = Value::from_u64(1, 128).shift_left(&Value::from_u64(100 - 53, 32));
        let sticky = Value::from_u64(1, 128);
        assert_eq!(p100.add(&half).to_f64(), (2f64).powi(100));
        assert!(p100.add(&half).add(&sticky).to_f64() > (2f64).powi(100));
        let mut neg = p100.negate();
        neg.is_signed = true;
        assert_eq!(neg.to_f64(), -(2f64).powi(100));
        let mut xz_val = p100.clone();
        xz_val.set_bit(100, LogicBit::X);
        assert_eq!(xz_val.to_f64(), 0.0);

        // bitwise_not: ~Z becomes X, clean becomes Wide2State
        let mut mixed = Value::from_words(&[0xAAAA_5555, 0x0F0F_F0F0, 1], 130);
        assert!(matches!(mixed.bitwise_not().storage, ValueStorage::Wide2State(_)));
        mixed.set_bit(10, LogicBit::Z);
        let not_m = mixed.bitwise_not();
        assert_eq!(not_m.get_bit(10), LogicBit::X);
        assert_eq!(not_m.get_bit(0), LogicBit::Zero);
        assert_eq!(not_m.get_bit(1), LogicBit::One);

        // arith_shift_right with 0, 1, X, Z MSBs + overshift
        for msb in [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z] {
            let mut v = Value::from_words(&[0b1010, 0], 100);
            v.is_signed = true;
            v.set_bit(99, msb);
            let shifted = v.arith_shift_right(&Value::from_u64(4, 32));
            for bit in 96..100 {
                assert_eq!(shifted.get_bit(bit), msb);
            }
            assert_eq!(shifted.get_bit(0), LogicBit::Zero);
            let overshift = v.arith_shift_right(&Value::from_u64(120, 32));
            for bit in 0..100 {
                assert_eq!(overshift.get_bit(bit), msb);
            }
        }

        // Signed unequal-width case_eq / casez / casex with X/Z MSB
        let mut small_x = Value::new(8);
        small_x.is_signed = true;
        small_x.set_bit(0, LogicBit::One);
        let mut big_x = Value::new(100);
        big_x.is_signed = true;
        big_x.set_bit(0, LogicBit::One);
        assert_eq!(small_x.case_eq(&big_x), Value::from_u64(1, 1));
        assert_eq!(small_x.casez_eq(&big_x), Value::from_u64(1, 1));
        let mut big_z = Value::all_z(100);
        big_z.is_signed = true;
        big_z.set_bit(0, LogicBit::One);
        assert_eq!(small_x.case_eq(&big_z), Value::from_u64(0, 1));
        assert_eq!(small_x.casez_eq(&big_z), Value::from_u64(1, 1));
        assert_eq!(small_x.casex_eq(&big_z), Value::from_u64(1, 1));

        // clog2_unsigned across Wide2State and Wide4State (including 2^117 +/- 1)
        let p117 = Value::from_u64(1, 128).shift_left(&Value::from_u64(117, 32));
        let p117_plus_1 = p117.add(&Value::from_u64(1, 128));
        let p117_minus_1 = p117.sub(&Value::from_u64(1, 128));
        assert_eq!(p117.clog2_unsigned(), 117);
        assert_eq!(p117_plus_1.clog2_unsigned(), 118);
        assert_eq!(p117_minus_1.clog2_unsigned(), 117);
        let mut p117_4s = p117_plus_1.clone();
        p117_4s.set_bit(127, LogicBit::Zero); // unchanged value bits
        p117_4s.set_bit(126, LogicBit::X);
        assert_eq!(p117_4s.clog2_unsigned(), 118);
    }

    #[test]
    fn wire_resolve_ops_match_all_16_bit_pairs_inline_and_wide() {
        fn ref_wire_resolve(a: LogicBit, b: LogicBit) -> LogicBit {
            match (a, b) {
                (LogicBit::Z, x) | (x, LogicBit::Z) => x,
                (LogicBit::X, _) | (_, LogicBit::X) => LogicBit::X,
                (x, y) if x == y => x,
                _ => LogicBit::X,
            }
        }
        fn ref_wired_logic(a: LogicBit, b: LogicBit, is_and: bool) -> LogicBit {
            let ctrl = if is_and { LogicBit::Zero } else { LogicBit::One };
            if a == ctrl || b == ctrl {
                ctrl
            } else {
                ref_wire_resolve(a, b)
            }
        }
        fn ref_pull(s: LogicBit, w: LogicBit) -> LogicBit {
            if s == LogicBit::Z { w } else { s }
        }
        fn ref_tranif_unc(m: LogicBit, o: LogicBit) -> LogicBit {
            if m == o { m } else { LogicBit::X }
        }

        let bits = [LogicBit::Zero, LogicBit::One, LogicBit::X, LogicBit::Z];
        for (idx, &(a_w, b_w)) in [(16u32, 16u32), (4, 8), (16, 130), (160, 160), (160, 97)]
            .iter()
            .enumerate()
        {
            let mut a = Value::zero(a_w);
            let mut b = Value::zero(b_w);
            let w = a_w.max(b_w);
            for i in 0..a_w as usize {
                a.set_bit(i, bits[(i + idx) % 4]);
            }
            for i in 0..b_w as usize {
                b.set_bit(i, bits[((i / 4) + i + idx * 3) % 4]);
            }
            // Inject an explicit all-16 pair slice starting at bit 0 where both exist
            if a_w >= 16 && b_w >= 16 {
                for p in 0..16 {
                    a.set_bit(p, bits[p / 4]);
                    b.set_bit(p, bits[p % 4]);
                }
            }
            let r_wres = a.wire_resolve(&b);
            let r_wand = a.wired_logic(&b, true);
            let r_wor = a.wired_logic(&b, false);
            let r_pull = a.wire_resolve_pull(&b);
            let r_tran = a.tranif_uncertain(&b);
            assert_eq!(r_wres.width, w);
            for i in 0..w as usize {
                let ab = a.get_bit(i);
                let bb = b.get_bit(i);
                assert_eq!(r_wres.get_bit(i), ref_wire_resolve(ab, bb));
                assert_eq!(r_wand.get_bit(i), ref_wired_logic(ab, bb, true));
                assert_eq!(r_wor.get_bit(i), ref_wired_logic(ab, bb, false));
                assert_eq!(r_pull.get_bit(i), ref_pull(ab, bb));
                assert_eq!(r_tran.get_bit(i), ref_tranif_unc(ab, bb));
            }
        }
        // Wide 2-state wire resolution produces Wide2State without XZ plane
        let w2_a = Value::from_words(&[0xdead_beef, 0xcafe_babe, 0x1234], 150);
        let w2_b = w2_a.clone();
        let resolved_same = w2_a.wire_resolve(&w2_b);
        assert!(matches!(resolved_same.storage, ValueStorage::Wide2State(_)));
        assert_eq!(resolved_same, w2_a);

        // Fill 'z yields to driven wide value
        let z_fill = Value::fill_of('z');
        assert_eq!(w2_a.wire_resolve(&z_fill), w2_a);
        assert_eq!(z_fill.wire_resolve(&w2_a), w2_a);
        assert_eq!(z_fill.wire_resolve_pull(&w2_a), w2_a);
    }

    #[test]
    fn bytes_storage_arc_string_ops_match_words_and_preserve_serde_hash_eq() {
        let s = "Hello_World_0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        let v = Value::from_string(s);
        assert!(matches!(v.storage, ValueStorage::Bytes(_)));
        assert_eq!(v.width as usize, s.len() * 8);
        assert_eq!(v.sv_string_len(), s.len());
        assert_eq!(v.to_sv_string(), s);
        assert_eq!(v.sv_string_bytes(), s.as_bytes());
        assert!(matches!(v.sv_string_bytes_cow(), std::borrow::Cow::Borrowed(_)));
        assert_eq!(v.sv_string_getc(0), b'H');
        assert_eq!(v.sv_string_getc(s.len() - 1), b'Z');
        assert_eq!(v.sv_string_getc(s.len()), 0);

        // Construct an explicit Wide2State equivalent and check Eq + Hash parity.
        let n = ValueStorage::wide_nwords(v.width);
        let mut words = vec![0u64; n];
        assert!(v.words_if_clean(&mut words));
        let w2 = Value::from_words(&words, v.width);
        assert!(matches!(w2.storage, ValueStorage::Wide2State(_)));
        assert_eq!(v, w2);
        let hash_of = |x: &Value| {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            x.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash_of(&v), hash_of(&w2));

        // Bincode round-trip parity (.xez wire format unchanged).
        let cfg = crate::xez_bincode_config();
        let b_bytes = bincode::serde::encode_to_vec(&v, cfg).unwrap();
        let w_bytes = bincode::serde::encode_to_vec(&w2, cfg).unwrap();
        assert_eq!(b_bytes, w_bytes);
        let (back, _): (Value, usize) = bincode::serde::decode_from_slice(&b_bytes, cfg).unwrap();
        assert_eq!(back, v);

        // Zero-alloc ASCII case, concat, putc, slice, strip_nul.
        let lower = v.sv_string_ascii_case(false);
        assert_eq!(lower.to_sv_string(), s.to_ascii_lowercase());
        assert_eq!(v.sv_string_ascii_case(false).sv_string_cmp(&lower, false), 0);
        assert_eq!(v.sv_string_cmp(&lower, true), 0);
        assert_eq!(v.sv_string_slice(6, 10).to_sv_string(), "World");
        assert_eq!(v.sv_string_slice(0, 15).to_sv_string(), &s[..16]);

        let cat = Value::sv_string_concat_refs([&v, &lower]);
        assert!(matches!(cat.storage, ValueStorage::Bytes(_)));
        assert_eq!(cat.to_sv_string(), format!("{s}{}", s.to_ascii_lowercase()));

        let mut owned = Value::from_string(s);
        assert!(owned.sv_string_putc_in_place(0, b'h'));
        assert_eq!(owned.sv_string_getc(0), b'h');
        assert_eq!(v.sv_string_getc(0), b'H');

        // Mutations materialize cleanly without breaking Bytes invariants.
        let mut x_mut = v.clone();
        x_mut.set_bit(0, LogicBit::X);
        assert!(x_mut.has_xz());
        assert!(!v.has_xz());
        assert_eq!(x_mut.get_bit(0), LogicBit::X);
        assert_eq!(x_mut.to_two_state().has_xz(), false);

        // Bitwise / reduction / range_select parity against Wide2State.
        assert_eq!(v.bitwise_not(), w2.bitwise_not());
        assert_eq!(v.reduce_and(), w2.reduce_and());
        assert_eq!(v.reduce_or(), w2.reduce_or());
        assert_eq!(v.reduce_xor(), w2.reduce_xor());
        assert_eq!(v.range_select(79, 8), w2.range_select(79, 8));
        assert_eq!(v.range_select(83, 5), w2.range_select(83, 5));
        assert_eq!(v.bit_select(37), w2.bit_select(37));

        // 8 bytes stay Inline.
        let short = Value::from_string("12345678");
        assert!(matches!(short.storage, ValueStorage::Inline { .. }));
    }

    /// §11.4.3 Table 11-4 and §11.8.1: use the declared bits and both operand signs.
    #[test]
    fn power_negative_integral_exponents() {
        use super::*;

        fn signed(mut v: Value) -> Value {
            v.is_signed = true;
            v
        }

        fn check(base: Value, exp: &Value, expected: Value) {
            let actual = base.power(exp);
            assert_eq!(actual.width, base.width);
            assert_eq!(actual.is_signed, base.is_signed);
            assert_eq!(actual.case_eq(&expected).to_u64(), Some(1));
        }

        let odd = signed(Value::from_u64(13, 4));
        let even = signed(Value::from_u64(14, 4));
        for width in [1, 4, 8, 32, 64, 65, 128, 256, 4097] {
            let zero = Value::zero(width);
            let one = Value::from_u64(1, width);
            let ones = Value::all_ones(width);
            for base in [zero.clone(), signed(zero.clone())] {
                check(base, &odd, Value::new(width));
            }
            check(one.clone(), &odd, one.clone());
            check(signed(ones.clone()), &odd, ones.clone());
            check(signed(ones.clone()), &even, one.clone());
            if width > 1 {
                check(signed(one.clone()), &odd, one);
                check(ones, &odd, zero.clone());
                check(Value::from_u64(2, width), &odd, zero.clone());
                check(signed(Value::from_u64(2, width)), &odd, zero);
            }
        }

        let wide_zero = Value::zero(128);
        let wide_one = Value::from_u64(1, 128);
        let wide_odd = signed(Value::all_ones(128));
        let wide_even = signed(Value::from_u128(u128::MAX << 64, 128));
        check(wide_zero.clone(), &wide_odd, Value::new(128));
        check(Value::zero(32), &wide_even, Value::new(32));
        check(Value::from_u64(5, 128), &wide_odd, wide_zero.clone());
        for low in [0, 1] {
            let base = Value::from_u128((1 << 64) | low, 128);
            check(base, &wide_odd, wide_zero.clone());
        }
        check(signed(Value::all_ones(128)), &wide_even, wide_one.clone());
        check(wide_zero.clone(), &Value::zero(1), wide_one);
        check(wide_zero.clone(), &Value::from_u64(1, 1), wide_zero);
        check(
            Value::from_u64(2, 128),
            &Value::from_u64(100, 8),
            Value::from_u128(1 << 100, 128),
        );
        let mut wide_positive = signed(Value::from_u64(u64::MAX, 128));
        wide_positive.set_bit(64, LogicBit::One);
        check(Value::zero(32), &wide_positive, Value::zero(32));
        check(
            signed(Value::all_ones(32)),
            &wide_positive,
            Value::all_ones(32),
        );
        check(Value::all_ones(64), &wide_positive, Value::all_ones(64));
        let wide_pos_odd = signed(Value::from_u128((1u128 << 63) | 1, 65));
        let wide_pos_even = signed(Value::from_u128(1u128 << 63, 65));
        check(
            signed(Value::all_ones(32)),
            &wide_pos_odd,
            Value::all_ones(32),
        );
        check(
            signed(Value::all_ones(32)),
            &wide_pos_even,
            Value::from_u64(1, 32),
        );
    }

    /// §11.8.1 Table 11-21: the base alone types a power (the exponent is
    /// self-determined); §11.4.3: every bit of the exponent counts.
    #[test]
    fn power_type_and_full_width_exponent() {
        use super::*;

        fn signed(mut v: Value) -> Value {
            v.is_signed = true;
            v
        }

        // (-2) ** 2'd3 is -8, and an unsigned base stays unsigned under a signed
        // exponent (8'd2 ** 4'sd3 is 8).
        let r = signed(Value::from_u64(0xffff_fffe, 32)).power(&Value::from_u64(3, 2));
        assert!(r.is_signed);
        assert_eq!(r.to_u64(), Some(0xffff_fff8));
        let r = Value::from_u64(2, 8).power(&signed(Value::from_u64(3, 4)));
        assert!(!r.is_signed);
        assert_eq!(r.to_u64(), Some(8));
        let r = signed(Value::from_u64(1, 8)).power(&Value::new(4));
        assert!(r.is_signed && r.has_xz());
    }
}

#[cfg(test)]
#[path = "value_real_fill_tests.rs"]
mod real_fill_tests;
