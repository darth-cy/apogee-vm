//! Lane streams, the public setup and the folding challenges.
//! `docs/spec/pcs.md` §2.
//!
//! A [`Stream`] is Poseidon2-A64-C5 in counter mode: block `j` of a stream
//! keyed by `key` is the rate of one permutation of
//! `[key₀ … key₃, j, domain, 0, …]`, so every lane is a uniform residue mod
//! `q` in the ideal-permutation model. The setup is one stream; each folding
//! challenge coordinate reads its own (paper §10.1, "coordinate streams"):
//! lanes 0–2 of its block 0 are a uniform index into its family's whole
//! shell, which a [`Shell`] unranks (R8, the paper's sampler of p. 86).
//! Under the P2BN254 suite (Akita-G, `docs/spec/pcs.md` §9) the index is one
//! `Fr` of one Poseidon2-BN254 permutation instead.

use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ops::Shr;

use field::{Fp, Fp2, Fr, A64_C5};
use transcript::{poseidon2_bn254_permute, poseidon2_permute, Suite, RATE, WIDTH};

use crate::params::SETUP_LEN;
use crate::ring::Sparse;

/// Domain constants, one per kind of stream. Never reassigned.
pub const SETUP_DOMAIN: u64 = 1;
pub const CHALLENGE_DOMAIN: u64 = 2;

/// The public setup seed, packed seven bytes to a lane, little-endian.
pub const SETUP_SEED: &[u8] = b"apogee-vm/akita/v1";

fn seed_key() -> [Fp; 4] {
    let mut key = [Fp::ZERO; 4];
    for (lane, chunk) in key.iter_mut().zip(SETUP_SEED.chunks(7)) {
        let mut le = [0u8; 8];
        le[..chunk.len()].copy_from_slice(chunk);
        *lane = Fp::from_u64(u64::from_le_bytes(le));
    }
    key
}

/// An endless stream of uniform lanes.
pub struct Stream {
    key: [Fp; 4],
    domain: u64,
    block: u64,
    buf: [Fp; RATE],
    used: usize,
}

impl Stream {
    pub fn new(key: [Fp; 4], domain: u64) -> Stream {
        Stream {
            key,
            domain,
            block: 0,
            buf: [Fp::ZERO; RATE],
            used: RATE,
        }
    }

    /// The `RATE` lanes of block `j`.
    pub fn block(key: [Fp; 4], domain: u64, j: u64) -> [Fp; RATE] {
        let mut s = [Fp::ZERO; WIDTH];
        s[..4].copy_from_slice(&key);
        s[4] = Fp::from_u64(j);
        s[5] = Fp::from_u64(domain);
        poseidon2_permute(&mut s);
        core::array::from_fn(|i| s[i])
    }

    pub fn lane(&mut self) -> Fp {
        if self.used == RATE {
            self.buf = Stream::block(self.key, self.domain, self.block);
            self.block += 1;
            self.used = 0;
        }
        self.used += 1;
        self.buf[self.used - 1]
    }
}

/// The setup's coefficient `i`: lane `i % RATE` of block `i / RATE` of the
/// setup stream. A prefix of any length is a prefix of every longer one.
pub fn setup_prefix(len: usize) -> Vec<Fp> {
    let mut out = Vec::with_capacity(len);
    let mut j = 0;
    while out.len() < len {
        out.extend_from_slice(&setup_block(j)[..(len - out.len()).min(RATE)]);
        j += 1;
    }
    out
}

/// Block `j` of the setup stream: coefficients `RATE·j` to `RATE·j + RATE − 1`.
pub fn setup_block(j: u64) -> [Fp; RATE] {
    Stream::block(seed_key(), SETUP_DOMAIN, j)
}

/// [`setup_prefix`] on every core: the blocks cut into one contiguous run a
/// thread, each block written where [`setup_prefix`] puts it, so the
/// coefficients are the same.
#[cfg(not(target_os = "none"))]
fn expand_on_every_core(len: usize) -> Vec<Fp> {
    let blocks = len.div_ceil(RATE);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let per = blocks.div_ceil(threads).max(1);
    let mut out = vec![Fp::ZERO; blocks * RATE];
    std::thread::scope(|s| {
        for (t, run) in out.chunks_mut(per * RATE).enumerate() {
            s.spawn(move || {
                for (k, lanes) in run.chunks_mut(RATE).enumerate() {
                    lanes.copy_from_slice(&setup_block((t * per + k) as u64));
                }
            });
        }
    });
    out.truncate(len);
    out
}

/// A folding-challenge family, its raw shell `C_0` (paper §3.2,
/// `docs/spec/pcs.md` §2): every element of `R_dim` with `s = ones + twos`
/// nonzero coefficients, `twos` of them `±2` and the rest `±1`. Every member
/// has `‖c‖_1 = ones + 2·twos`, every difference of two members is a unit
/// (norm at most 4, below `√q/√2`), and the shell holds
/// `|C_0| = 2^s·C(dim, s)·C(s, twos)` members, which a [`Shell`] draws
/// uniformly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Family {
    pub dim: usize,
    pub ones: usize,
    pub twos: usize,
}

impl Family {
    /// `s`, a member's positions.
    pub fn s(&self) -> usize {
        self.ones + self.twos
    }

    /// `‖c‖_1`, the `ω` of the response and collision bounds.
    pub fn l1(&self) -> u64 {
        (self.ones + 2 * self.twos) as u64
    }

    /// `Σ c_k²`, the Hoeffding variance factor.
    pub fn l2_sq(&self) -> u64 {
        (self.ones + 4 * self.twos) as u64
    }

    /// `B = C(dim, s)·C(s, twos)`, the ranks: a member's support and the
    /// places of its twos among its positions, `|C_0|/2^s`.
    pub fn ranks(&self) -> u128 {
        binomial(self.dim, self.s())
            .zip(binomial(self.s(), self.twos))
            .and_then(|(a, b)| a.checked_mul(b))
            .expect("a family has fewer than 2^128 ranks")
    }

    /// `|C_0| = 2^s·B`, the whole shell.
    pub fn size(&self) -> U192 {
        U192::from(self.ranks())
            .checked_shl(self.s() as u32)
            .expect("a shell has fewer than 2^192 members")
    }

    /// `K = ⌊p³/|C_0|⌋`: an index `N < p³` is accepted while
    /// `N < K·|C_0|`. Below `2^64` for a shell of at least `2^128` members,
    /// as both of `params`' are.
    pub fn k(&self) -> U192 {
        U192::p_cubed().div_rem(self.size()).0
    }
}

/// `C(n, k)`, by `C(n, j + 1) = C(n, j)·(n − j)/(j + 1)`, exact at each step;
/// `None` if a step passes `2^128`.
pub fn binomial(n: usize, k: usize) -> Option<u128> {
    if k > n {
        return Some(0);
    }
    let mut c: u128 = 1;
    for j in 0..k.min(n - k) {
        c = c.checked_mul((n - j) as u128)? / (j + 1) as u128;
    }
    Some(c)
}

/// A non-negative integer below `2^192`, three 64-bit limbs, least
/// significant first: a shell's index arithmetic (`docs/spec/pcs.md` §2),
/// exact, by hand.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct U192(pub [u64; 3]);

impl From<u64> for U192 {
    fn from(x: u64) -> U192 {
        U192([x, 0, 0])
    }
}

impl From<u128> for U192 {
    fn from(x: u128) -> U192 {
        U192([x as u64, (x >> 64) as u64, 0])
    }
}

impl Ord for U192 {
    fn cmp(&self, other: &U192) -> Ordering {
        self.0.iter().rev().cmp(other.0.iter().rev())
    }
}

impl PartialOrd for U192 {
    fn partial_cmp(&self, other: &U192) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `⌊x/2^n⌋`.
impl Shr<u32> for U192 {
    type Output = U192;

    fn shr(self, n: u32) -> U192 {
        let (w, b) = ((n / 64) as usize, n % 64);
        let mut out = [0u64; 3];
        for (i, o) in out.iter_mut().enumerate().take(3usize.saturating_sub(w)) {
            *o = self.0[i + w] >> b;
            if b > 0 && i + w + 1 < 3 {
                *o |= self.0[i + w + 1] << (64 - b);
            }
        }
        U192(out)
    }
}

impl U192 {
    pub const ZERO: U192 = U192([0; 3]);

    /// `p³`, above every index three lanes give.
    pub fn p_cubed() -> U192 {
        let p = U192::from(A64_C5);
        p.mul_add(A64_C5, 0)
            .and_then(|p2| p2.mul_add(A64_C5, 0))
            .expect("p³ is below 2^192")
    }

    /// `N = L0 + p·L1 + p²·L2` for canonical lanes: an integer below `p³`.
    pub fn from_lanes(lanes: [Fp; 3]) -> U192 {
        let [l0, l1, l2] = lanes.map(Fp::to_u64);
        U192::from(l2)
            .mul_add(A64_C5, l1)
            .and_then(|n| n.mul_add(A64_C5, l0))
            .expect("three canonical lanes are below p³")
    }

    /// The canonical lanes of an `N` below `p³`, the inverse of
    /// [`U192::from_lanes`]; `None` from `p³`.
    pub fn to_lanes(self) -> Option<[Fp; 3]> {
        let (q, l0) = self.div_rem_u64(A64_C5);
        let (q, l1) = q.div_rem_u64(A64_C5);
        let l2 = q.to_u64().filter(|&l2| l2 < A64_C5)?;
        Some([l0, l1, l2].map(Fp::from_u64))
    }

    pub fn to_u64(self) -> Option<u64> {
        (self.0[1] == 0 && self.0[2] == 0).then_some(self.0[0])
    }

    pub fn to_u128(self) -> Option<u128> {
        (self.0[2] == 0).then_some((self.0[0] as u128) | ((self.0[1] as u128) << 64))
    }

    /// The bit length: 0 for zero.
    pub fn bits(self) -> u32 {
        match self.0.iter().rposition(|&l| l != 0) {
            Some(i) => 64 * i as u32 + 64 - self.0[i].leading_zeros(),
            None => 0,
        }
    }

    /// `self·m + a`; `None` from `2^192`.
    pub fn mul_add(self, m: u64, a: u64) -> Option<U192> {
        let mut out = [0u64; 3];
        let mut carry = a as u128;
        for (o, &x) in out.iter_mut().zip(&self.0) {
            let v = x as u128 * m as u128 + carry;
            *o = v as u64;
            carry = v >> 64;
        }
        (carry == 0).then_some(U192(out))
    }

    /// `self + other`; `None` from `2^192`.
    pub fn checked_add(self, other: U192) -> Option<U192> {
        let mut out = [0u64; 3];
        let mut carry = false;
        for ((o, &x), &y) in out.iter_mut().zip(&self.0).zip(&other.0) {
            let (v, c1) = x.overflowing_add(y);
            let (v, c2) = v.overflowing_add(carry as u64);
            *o = v;
            carry = c1 || c2;
        }
        (!carry).then_some(U192(out))
    }

    /// `self − other`; `None` below zero.
    pub fn checked_sub(self, other: U192) -> Option<U192> {
        let mut out = [0u64; 3];
        let mut borrow = false;
        for ((o, &x), &y) in out.iter_mut().zip(&self.0).zip(&other.0) {
            let (v, b1) = x.overflowing_sub(y);
            let (v, b2) = v.overflowing_sub(borrow as u64);
            *o = v;
            borrow = b1 || b2;
        }
        (!borrow).then_some(U192(out))
    }

    /// `self·2^n`; `None` if a set bit would pass bit 191.
    pub fn checked_shl(self, n: u32) -> Option<U192> {
        if self == U192::ZERO {
            return Some(self);
        }
        if self.bits() + n > 192 {
            return None;
        }
        let (w, b) = ((n / 64) as usize, n % 64);
        let mut out = [0u64; 3];
        for (i, o) in out.iter_mut().enumerate().skip(w) {
            *o = self.0[i - w] << b;
            if b > 0 && i > w {
                *o |= self.0[i - w - 1] >> (64 - b);
            }
        }
        Some(U192(out))
    }

    /// `(⌊self/d⌋, self mod d)` for a nonzero `d`: restoring division, one
    /// quotient bit a step, from the highest the quotient can have.
    pub fn div_rem(self, d: U192) -> (U192, U192) {
        assert!(d != U192::ZERO, "a division by zero");
        if self < d {
            return (U192::ZERO, self);
        }
        let shift = self.bits() - d.bits();
        let mut step = d
            .checked_shl(shift)
            .expect("d·2^shift has self's bit length");
        let (mut q, mut r) = (U192::ZERO, self);
        for i in (0..=shift).rev() {
            if r >= step {
                r = r.checked_sub(step).expect("r is at least the step");
                q.0[(i / 64) as usize] |= 1 << (i % 64);
            }
            step = step >> 1;
        }
        (q, r)
    }

    /// `(⌊self/d⌋, self mod d)` for a nonzero `u64` divisor, limb by limb.
    pub fn div_rem_u64(self, d: u64) -> (U192, u64) {
        assert!(d != 0, "a division by zero");
        let mut q = [0u64; 3];
        let mut r = 0u64;
        for (o, &x) in q.iter_mut().zip(&self.0).rev() {
            let v = ((r as u128) << 64) | (x as u128);
            *o = (v / d as u128) as u64;
            r = (v % d as u128) as u64;
        }
        (U192(q), r)
    }
}

/// One member of a shell, by its index's parts (`docs/spec/pcs.md` §2).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Member {
    /// `c_1 < … < c_s < dim`, the member's positions.
    pub support: Vec<u32>,
    /// `e_1 < … < e_twos < s`: position `k`, counted from 1 in the support's
    /// order, has magnitude 2 where `k − 1` is an `e_j`, 1 elsewhere.
    pub twos: Vec<u32>,
    /// Bit `k − 1` is position `k`'s sign, 1 negative.
    pub signs: u64,
}

impl Member {
    /// `Σ_k (−1)^{b_k}·m_k·X^{c_k}`, positions increasing.
    pub fn sparse(&self) -> Sparse {
        let mut twos = self.twos.iter().peekable();
        let coef = (0..self.support.len())
            .map(|k| {
                let m = if twos.next_if_eq(&&(k as u32)).is_some() {
                    2
                } else {
                    1
                };
                if (self.signs >> k) & 1 == 1 {
                    -m
                } else {
                    m
                }
            })
            .collect();
        Sparse {
            pos: self.support.clone(),
            coef,
        }
    }
}

/// A family's whole shell, ready to draw from (`docs/spec/pcs.md` §2, R8):
/// the paper's sampler (p. 86), a uniform index into `C_0` unranked to its
/// member. An index below `|C_0|` is `2^s·rank + signs`, and a rank is
/// `C(s, twos)·r_S + r_T`, `r_T < C(s, twos)`: `r_S` names the support
/// (`Σ_k C(c_k, k) = r_S`) and `r_T` the places of the twos
/// (`Σ_j C(e_j, j) = r_T`), both in the combinatorial number system, so each
/// index names one member and each member one index. `RX_CHAL` holds a
/// node's check of the same unranking to the integers (`docs/spec/rx.md`
/// §2.4).
#[derive(Clone, Debug)]
pub struct Shell {
    family: Family,
    size: U192,
    k: U192,
    /// `K_r = ⌊r/|C_0|⌋`, `r` BN254's group order: P2BN254's `K`.
    k_r: U192,
    /// `C(n, j)` at `n·(s + 1) + j` for `n ≤ dim`, `j ≤ s`: Pascal's
    /// triangle, zero where `j > n`.
    binomials: Vec<u128>,
}

impl Shell {
    /// `family`'s shell: from 1 to 63 positions, the signs being a `u64`, and
    /// at most `dim`, in a ring below `2^16`.
    pub fn new(family: Family) -> Shell {
        let s = family.s();
        assert!(
            (1..64).contains(&s) && s <= family.dim && family.dim < 1 << 16,
            "a family has 1 to 63 positions in a ring below 2^16"
        );
        let cols = s + 1;
        let mut binomials = vec![0u128; (family.dim + 1) * cols];
        for n in 0..=family.dim {
            binomials[n * cols] = 1;
            for j in 1..=s.min(n) {
                binomials[n * cols + j] = binomials[(n - 1) * cols + j - 1]
                    .checked_add(binomials[(n - 1) * cols + j])
                    .expect("a family's binomials are below 2^128");
            }
        }
        let mut shell = Shell {
            family,
            size: family.size(),
            k: family.k(),
            k_r: U192::ZERO,
            binomials,
        };
        // `⌊(r − 1)/|C_0|⌋ = ⌊r/|C_0|⌋`, for the prime `r` is no multiple of
        // `|C_0|`.
        let one = Fr::from_canonical([1, 0, 0, 0]).expect("1 is below r");
        shell.k_r = shell.div_wide((Fr::ZERO - one).to_canonical()).0;
        shell
    }

    pub fn family(&self) -> Family {
        self.family
    }

    /// `|C_0|`.
    pub fn size(&self) -> U192 {
        self.size
    }

    /// `K = ⌊p³/|C_0|⌋` ([`Family::k`]).
    pub fn k(&self) -> U192 {
        self.k
    }

    /// `K_r = ⌊r/|C_0|⌋`, P2BN254's `K`.
    pub fn k_r(&self) -> U192 {
        self.k_r
    }

    /// `C(n, j)` for `n ≤ dim` and `j ≤ s`.
    pub fn binomial(&self, n: usize, j: usize) -> u128 {
        let s = self.family.s();
        assert!(
            n <= self.family.dim && j <= s,
            "C({n}, {j}) is past the table"
        );
        self.binomials[n * (s + 1) + j]
    }

    /// `N = k·|C_0| + index` with `index < |C_0|`: `Some((k, index))` while
    /// `N < K·|C_0|`, that is `k < K`; `None` where the coordinate refuses
    /// its nonce.
    pub fn split(&self, n: U192) -> Option<(U192, U192)> {
        let (k, index) = n.div_rem(self.size);
        (k < self.k).then_some((k, index))
    }

    /// The member `index` names, for an index below `|C_0|`: the signs its
    /// low `s` bits, the rank the rest, `r_S` and `r_T` the rank's quotient
    /// and remainder by `C(s, twos)`.
    pub fn unrank(&self, index: U192) -> Member {
        assert!(index < self.size, "an index is below |C_0|");
        let (s, twos) = (self.family.s(), self.family.twos);
        let rank = (index >> s as u32)
            .to_u128()
            .expect("a rank is below B < 2^128");
        let places = self.binomial(s, twos);
        Member {
            support: self.combination(rank / places, s, self.family.dim),
            twos: self.combination(rank % places, twos, s),
            signs: index.0[0] & ((1u64 << s) - 1),
        }
    }

    /// `c_1 < … < c_k < n` with `Σ_j C(c_j, j) = r`, for `r < C(n, k)`:
    /// greedily from `c_k` down, each `c_j` the largest below `c_{j+1}`
    /// whose `C(c_j, j)` is at most what remains.
    fn combination(&self, mut r: u128, k: usize, n: usize) -> Vec<u32> {
        let mut out = vec![0u32; k];
        let mut c = n;
        for j in (1..=k).rev() {
            c -= 1;
            while self.binomial(c, j) > r {
                c -= 1;
            }
            r -= self.binomial(c, j);
            out[j - 1] = c as u32;
        }
        debug_assert_eq!(r, 0, "r is below C(n, k)");
        out
    }

    /// The index of `member`, the inverse of [`Shell::unrank`]; `None` for a
    /// member not of this shell.
    pub fn index(&self, member: &Member) -> Option<U192> {
        let (s, twos) = (self.family.s(), self.family.twos);
        let increasing = |v: &[u32], below: usize| {
            v.windows(2).all(|w| w[0] < w[1]) && v.last().is_none_or(|&c| (c as usize) < below)
        };
        let fits = member.support.len() == s
            && member.twos.len() == twos
            && member.signs >> s == 0
            && increasing(&member.support, self.family.dim)
            && increasing(&member.twos, s);
        if !fits {
            return None;
        }
        let sum = |v: &[u32]| -> u128 {
            v.iter()
                .enumerate()
                .map(|(j, &c)| self.binomial(c as usize, j + 1))
                .sum()
        };
        let rank = self.binomial(s, twos) * sum(&member.support) + sum(&member.twos);
        U192::from(rank)
            .checked_shl(s as u32)?
            .checked_add(U192::from(member.signs))
    }

    /// The member three canonical lanes name: [`Shell::unrank`] of
    /// `N mod |C_0|`, `N = L0 + p·L1 + p²·L2`; `None` where `N ≥ K·|C_0|`.
    pub fn draw(&self, lanes: [Fp; 3]) -> Option<Member> {
        let (_, index) = self.split(U192::from_lanes(lanes))?;
        Some(self.unrank(index))
    }

    /// The member an `Fr` names (P2BN254): [`Shell::unrank`] of
    /// `N mod |C_0|`, `N < r` its canonical value; `None` where
    /// `N ≥ K_r·|C_0|`, `K_r = ⌊r/|C_0|⌋`. Exactly uniform on the shell for
    /// a uniform `Fr`, refusing with probability below `|C_0|/r`.
    pub fn draw_fr(&self, y: Fr) -> Option<Member> {
        let (q, index) = self.div_wide(y.to_canonical());
        (q < self.k_r).then(|| self.unrank(index))
    }

    /// `(⌊N/|C_0|⌋, N mod |C_0|)` for `N` of four limbs, least significant
    /// first: long division 32 bits a step, each step's dividend below
    /// `|C_0|·2^32 < 2^162`. The quotient, below `2^126` for a family's
    /// shell, saturates for a smaller one.
    pub fn div_wide(&self, n: [u64; 4]) -> (U192, U192) {
        let (mut q, mut rem) = (U192::ZERO, U192::ZERO);
        for j in (0..8).rev() {
            let chunk = (n[j / 2] >> (32 * (j % 2))) & 0xffff_ffff;
            let (d, r) = rem
                .mul_add(1 << 32, chunk)
                .expect("below 2^162")
                .div_rem(self.size);
            q = q.mul_add(1 << 32, d.0[0]).unwrap_or(U192([u64::MAX; 3]));
            rem = r;
        }
        (q, rem)
    }

    /// Coordinate `i`'s challenge at a fold's `root` and `nonce` under the
    /// transcript's `suite`: under A64, [`Shell::draw`] of lanes 0–2 of block
    /// 0 of the domain-2 stream keyed `[root.c0, root.c1, nonce, i]`; under
    /// P2BN254, [`Shell::draw_fr`] of lane 0 of one Poseidon2-BN254
    /// permutation of `[root.c0 + 2^64·root.c1 + 2^128·nonce, i, 2]`. `None`
    /// where it refuses the nonce.
    pub fn coordinate(&self, suite: Suite, root: Fp2, nonce: u32, i: usize) -> Option<Sparse> {
        let member = match suite {
            Suite::A64 => {
                let key = [
                    root.c0,
                    root.c1,
                    Fp::from_u64(nonce as u64),
                    Fp::from_u64(i as u64),
                ];
                let block = Stream::block(key, CHALLENGE_DOMAIN, 0);
                self.draw([block[0], block[1], block[2]])
            }
            Suite::P2BN254 => {
                let fr = |x| Fr::from_canonical(x).expect("below 2^192 < r");
                let mut s = [
                    fr([root.c0.to_u64(), root.c1.to_u64(), nonce as u64, 0]),
                    fr([i as u64, 0, 0, 0]),
                    fr([CHALLENGE_DOMAIN, 0, 0, 0]),
                ];
                poseidon2_bn254_permute(&mut s);
                self.draw_fr(s[0])
            }
        };
        member.map(|m| m.sparse())
    }
}

/// The folding challenges of one round under `suite`, coordinate `i` from its
/// own stream ([`Shell::coordinate`]); `None` if any coordinate refuses the
/// nonce, which the prover then passes over and the verifier refuses
/// (`docs/spec/pcs.md` §7.2).
pub fn fold_challenges(
    suite: Suite,
    root: Fp2,
    nonce: u32,
    family: Family,
    count: usize,
) -> Option<Vec<Sparse>> {
    let shell = Shell::new(family);
    (0..count)
        .map(|i| shell.coordinate(suite, root, nonce, i))
        .collect()
}

/// The expanded public setup a verifier reads: a prefix of the setup stream,
/// shared, so a key's clones and every key of a process hold one expansion.
/// Only [`Setup::expand`] and [`Setup::shared`] make one, and
/// [`Setup::prefix`] reads it. A function of its length alone, so its `Debug`
/// prints that.
#[derive(Clone, PartialEq, Eq)]
pub struct Setup(Arc<[Fp]>);

impl Setup {
    /// The first `len` coefficients, expanded here.
    pub fn expand(len: usize) -> Setup {
        Setup(setup_prefix(len).into())
    }

    /// The setup every key carries: its first [`SETUP_LEN`] coefficients
    /// (`docs/spec/pcs.md` §2), expanded here and nowhere else. A process
    /// expands it once, on every core, and every key shares that expansion.
    #[cfg(not(target_os = "none"))]
    pub fn shared() -> Setup {
        static SHARED: std::sync::OnceLock<Setup> = std::sync::OnceLock::new();
        SHARED
            .get_or_init(|| Setup(expand_on_every_core(SETUP_LEN).into()))
            .clone()
    }

    /// The setup every key carries: its first [`SETUP_LEN`] coefficients
    /// (`docs/spec/pcs.md` §2). Without `std` there is no process to share
    /// it in, so it is expanded each time.
    #[cfg(target_os = "none")]
    pub fn shared() -> Setup {
        Setup(setup_prefix(SETUP_LEN).into())
    }

    /// Its coefficients: the prefix a setup claim is checked over
    /// ([`crate::setup::check_claim`]).
    pub fn prefix(&self) -> &Arc<[Fp]> {
        &self.0
    }
}

impl core::fmt::Debug for Setup {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        write!(f, "Setup({} coefficients)", self.0.len())
    }
}
