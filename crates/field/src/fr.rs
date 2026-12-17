//! `Fr`, the scalar field of BN254: the integers mod its group order `r`, a
//! 254-bit prime. Its elements are the lanes of the P2BN254 transcript suite
//! (`docs/spec/transcript.md` §6), whose permutation a pairing circuit
//! over BN254 evaluates in its native field. `docs/spec/primitives.md` §1.

use core::ops::{Add, Mul, Neg, Sub};

/// `r`, BN254's group order, as little-endian limbs.
const R: [u64; 4] = parse("0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001")
    .expect("r is 64 hex digits");

/// `2^512 mod r`: a canonical value's Montgomery product with it is its
/// Montgomery form.
const R2: [u64; 4] = parse("0x0216d0b17f4e44a58c49833d53bb808553fe3ab1e35c59e31bb8e645ae216da7")
    .expect("r2 is 64 hex digits");

/// `−r^(−1) mod 2^64`, the multiplier that clears a Montgomery round's low limb.
const INV: u64 = 0xc2e1_f593_efff_ffff;

/// An element of BN254's scalar field, held in Montgomery form, `x·2^256 mod
/// r`, below `r`: so equal values are equal words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fr([u64; 4]);

impl Fr {
    pub const ZERO: Fr = Fr([0; 4]);

    /// `x` from its little-endian limbs, if it is canonical: `None` at or
    /// above `r`, never reduced.
    pub const fn from_canonical(x: [u64; 4]) -> Option<Fr> {
        if sub(&x, &R).1 {
            Some(mont_mul(&x, &R2))
        } else {
            None
        }
    }

    /// A constant as a reference prints it, `0x` and 64 lowercase hex digits:
    /// `None` for any other string or a value at or above `r`.
    pub const fn from_hex(hex: &str) -> Option<Fr> {
        match parse(hex) {
            Some(x) => Fr::from_canonical(x),
            None => None,
        }
    }

    /// The canonical representative's little-endian limbs, below `r`.
    pub const fn to_canonical(self) -> [u64; 4] {
        mont_mul(&self.0, &[1, 0, 0, 0]).0
    }

    /// The wire form: the canonical representative, 32 bytes little-endian.
    pub fn to_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (chunk, limb) in out.chunks_exact_mut(8).zip(self.to_canonical()) {
            chunk.copy_from_slice(&limb.to_le_bytes());
        }
        out
    }

    /// The inverse of [`Fr::to_bytes`]: `None` at or above `r`, never reduced.
    pub fn from_bytes(bytes: &[u8; 32]) -> Option<Fr> {
        Fr::from_canonical(core::array::from_fn(|i| {
            u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"))
        }))
    }
}

/// The 64 hex digits after `hex`'s `0x`, most significant first, as
/// little-endian limbs; `None` for any other string.
const fn parse(hex: &str) -> Option<[u64; 4]> {
    let b = hex.as_bytes();
    if b.len() != 66 || b[0] != b'0' || b[1] != b'x' {
        return None;
    }
    let mut out = [0u64; 4];
    let mut i = 0;
    while i < 64 {
        let digit = match b[65 - i] {
            c @ b'0'..=b'9' => c - b'0',
            c @ b'a'..=b'f' => c - b'a' + 10,
            _ => return None,
        };
        out[i / 16] |= (digit as u64) << (4 * (i % 16));
        i += 1;
    }
    Some(out)
}

/// `a + b mod 2^256`, and the carry out.
const fn add(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let (mut out, mut carry, mut i) = ([0u64; 4], false, 0);
    while i < 4 {
        let (s, c1) = a[i].overflowing_add(b[i]);
        let (s, c2) = s.overflowing_add(carry as u64);
        (out[i], carry) = (s, c1 | c2);
        i += 1;
    }
    (out, carry)
}

/// `a − b mod 2^256`, and the borrow out, which is `a < b`.
const fn sub(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let (mut out, mut borrow, mut i) = ([0u64; 4], false, 0);
    while i < 4 {
        let (d, b1) = a[i].overflowing_sub(b[i]);
        let (d, b2) = d.overflowing_sub(borrow as u64);
        (out[i], borrow) = (d, b1 | b2);
        i += 1;
    }
    (out, borrow)
}

/// `x mod r` for `x < 2r`: `r` subtracted unless that borrows.
const fn reduce_once(x: [u64; 4]) -> Fr {
    let (d, borrow) = sub(&x, &R);
    Fr(if borrow { x } else { d })
}

/// `a·b·2^(−256) mod r` for `a, b < r`, by coarsely integrated operand
/// scanning: each round adds `a·b_i`, then the multiple of `r` that clears
/// the low limb, and shifts it out. A round's sum stays below
/// `2r + 2^65·r < 2^320`, five limbs, and leaves less than `2r < 2^256`,
/// four, which one subtraction makes canonical.
const fn mont_mul(a: &[u64; 4], b: &[u64; 4]) -> Fr {
    let mut t = [0u64; 5];
    let mut i = 0;
    while i < 4 {
        let mut carry = 0u128;
        let mut j = 0;
        while j < 4 {
            let s = t[j] as u128 + a[j] as u128 * b[i] as u128 + carry;
            (t[j], carry) = (s as u64, s >> 64);
            j += 1;
        }
        t[4] += carry as u64;
        let m = t[0].wrapping_mul(INV);
        let mut carry = (t[0] as u128 + m as u128 * R[0] as u128) >> 64;
        let mut j = 1;
        while j < 4 {
            let s = t[j] as u128 + m as u128 * R[j] as u128 + carry;
            (t[j - 1], carry) = (s as u64, s >> 64);
            j += 1;
        }
        let s = t[4] as u128 + carry;
        (t[3], t[4]) = (s as u64, (s >> 64) as u64);
        i += 1;
    }
    reduce_once([t[0], t[1], t[2], t[3]])
}

impl Add for Fr {
    type Output = Fr;

    /// The sum is below `2r < 2^256`, so four limbs hold it before one
    /// subtraction.
    #[inline]
    fn add(self, rhs: Fr) -> Fr {
        reduce_once(add(&self.0, &rhs.0).0)
    }
}

impl Sub for Fr {
    type Output = Fr;

    /// A borrow wraps by `2^256`; adding `r` back, mod `2^256`, lands on
    /// `self − rhs + r`.
    #[inline]
    fn sub(self, rhs: Fr) -> Fr {
        let (d, borrow) = sub(&self.0, &rhs.0);
        Fr(if borrow { add(&d, &R).0 } else { d })
    }
}

impl Neg for Fr {
    type Output = Fr;

    #[inline]
    fn neg(self) -> Fr {
        Fr::ZERO - self
    }
}

impl Mul for Fr {
    type Output = Fr;

    #[inline]
    fn mul(self, rhs: Fr) -> Fr {
        mont_mul(&self.0, &rhs.0)
    }
}
