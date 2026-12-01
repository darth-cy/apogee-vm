//! The arithmetic the opening's programs share, as builder ops: what
//! `pcs_verify` computes over `Fp2` natively — `eq` and its tables, R9's
//! per-bit products, a sumcheck round's interpolation, the conjugate — each
//! written against the native function it names, the same field values by
//! the same or an equivalent order of operations.

use std::collections::BTreeMap;

use field::{Fp, Fp2, A64_C5};
use pcs_verify::ring::fp;

use crate::builder::Builder;

/// A chunk's bits: its 64 entries are a run's lowest axis.
pub const CH: usize = 6;

/// `x` of the base field, as a constant value.
pub fn konst<B: Builder>(b: &mut B, x: Fp) -> B::V {
    b.constant(Fp2::from(x))
}

/// `ι`, the extension's generator, `ι² = 2`.
pub const IOTA: Fp2 = Fp2 {
    c0: Fp::ZERO,
    c1: Fp::ONE,
};

/// `(p + 1)/2`, the inverse of 2.
pub const HALF: Fp = Fp::from_u64(A64_C5 / 2 + 1);

/// `log₂ n` of a power of two.
pub fn log2(n: usize) -> usize {
    debug_assert!(n.is_power_of_two(), "{n} is not a power of two");
    n.trailing_zeros() as usize
}

/// `−x`.
pub fn neg<B: Builder>(b: &mut B, x: B::V) -> B::V {
    let z = b.zero();
    b.sub(z, x)
}

/// `1 − x`.
pub fn one_minus<B: Builder>(b: &mut B, x: B::V) -> B::V {
    let one = b.one();
    b.sub(one, x)
}

/// The product of `xs`, at least one.
pub fn product<B: Builder>(b: &mut B, xs: &[B::V]) -> B::V {
    let (&first, rest) = xs.split_first().expect("a product of at least one value");
    rest.iter().fold(first, |acc, &x| b.mul(acc, x))
}

/// One bit's factor, `v₀ + r·(v₁ − v₀)` (`local::bit`).
pub fn bit<B: Builder>(b: &mut B, r: B::V, v0: B::V, v1: B::V) -> B::V {
    let d = b.sub(v1, v0);
    b.muladd(r, d, v0)
}

/// `r` at a one, `1 − r` at a zero.
pub fn side<B: Builder>(b: &mut B, r: B::V, one: usize) -> B::V {
    if one == 1 {
        r
    } else {
        one_minus(b, r)
    }
}

/// `eq(x, y) = Π_j (x_j·y_j + (1 − x_j)(1 − y_j))` (`poly::eq_eval`).
pub fn eq_eval<B: Builder>(b: &mut B, x: &[B::V], y: &[B::V]) -> B::V {
    assert_eq!(x.len(), y.len(), "eq of two points of one length");
    let mut acc = b.one();
    for (&xj, &yj) in x.iter().zip(y) {
        let xy = b.mul(xj, yj);
        let (nx, ny) = (one_minus(b, xj), one_minus(b, yj));
        let f = b.muladd(nx, ny, xy);
        acc = b.mul(acc, f);
    }
    acc
}

/// `eq(r, i)` at the integer `i`, bit `t` of `i` against `r_t`; zero past
/// the cube, where an address weighs nothing (`setup::weight`'s `eq_at`).
pub fn eq_at<B: Builder>(b: &mut B, r: &[B::V], i: usize) -> B::V {
    if i.checked_shr(r.len() as u32).unwrap_or(0) != 0 {
        return b.zero();
    }
    let mut acc = b.one();
    for (t, &rt) in r.iter().enumerate() {
        let f = side(b, rt, (i >> t) & 1);
        acc = b.mul(acc, f);
    }
    acc
}

/// `eq(r, ·)` over the cube, variable `j` bit `j` of an index
/// (`poly::eq_table`, op for op).
pub fn eq_table<B: Builder>(b: &mut B, r: &[B::V]) -> Vec<B::V> {
    let mut table = vec![b.one()];
    for &rj in r {
        let half = table.len();
        let mut high = Vec::with_capacity(half);
        for v in table.iter_mut() {
            let with_one = b.mul(*v, rj);
            high.push(with_one);
            *v = b.sub(*v, with_one);
        }
        table.extend(high);
    }
    table
}

/// `x^n` by squaring (`relation::pow`).
pub fn pow<B: Builder>(b: &mut B, x: B::V, mut n: u64) -> B::V {
    let (mut x, mut acc) = (x, None);
    while n > 0 {
        if n & 1 == 1 {
            acc = Some(match acc {
                None => x,
                Some(a) => b.mul(a, x),
            });
        }
        n >>= 1;
        if n > 0 {
            x = b.mul(x, x);
        }
    }
    acc.unwrap_or_else(|| b.one())
}

/// `1, x, …, x^(n−1)` (`ring::powers`).
pub fn powers<B: Builder>(b: &mut B, x: B::V, n: usize) -> Vec<B::V> {
    let mut out = Vec::with_capacity(n);
    let mut acc = b.one();
    for k in 0..n {
        out.push(acc);
        if k + 1 < n {
            acc = b.mul(acc, x);
        }
    }
    out
}

/// The conjugate `x̄ = x^p`, the Frobenius of `Fp2 = Fp[ι]/(ι² − 2)`, which
/// sends `ι` to `−ι` as `p ≡ 5 (mod 8)` makes 2 a non-residue. What a native
/// verifier reads as `(x.c0, −x.c1)`; a program has no op that takes a
/// value's coordinates.
pub fn conj<B: Builder>(b: &mut B, x: B::V) -> B::V {
    pow(b, x, A64_C5)
}

/// `Σ_j a_j·x^j` by Horner: `ring::eval` of the lanes `a` at `x`.
pub fn horner<B: Builder>(b: &mut B, a: &[B::V], x: B::V) -> B::V {
    let mut acc = b.zero();
    for &aj in a.iter().rev() {
        acc = b.muladd(acc, x, aj);
    }
    acc
}

/// `Π_t (1 − r_t + r_t·x^(2^t))`, a geometric axis's per-bit product
/// (`local::geometric`).
pub fn geometric<B: Builder>(b: &mut B, r: &[B::V], x: B::V) -> B::V {
    let one = b.one();
    let (mut acc, mut x) = (one, x);
    for (t, &rt) in r.iter().enumerate() {
        let xm = b.sub(x, one);
        let f = b.muladd(rt, xm, one);
        acc = b.mul(acc, f);
        if t + 1 < r.len() {
            x = b.mul(x, x);
        }
    }
    acc
}

/// [`geometric`] at a constant base.
pub fn geometric_at<B: Builder>(b: &mut B, r: &[B::V], x: Fp2) -> B::V {
    let one = b.one();
    let (mut acc, mut x) = (one, x);
    for &rt in r {
        let xm = b.constant(x - Fp2::ONE);
        let f = b.muladd(rt, xm, one);
        acc = b.mul(acc, f);
        x *= x;
    }
    acc
}

/// `Σ_{u<δ} b^u·eq(r, u)` over a value's `δ` digits in their `2^|r|` places,
/// zero on the padding: one aligned window a set bit of `δ`, from the top
/// (`local::digits`). `bp` holds `b^u` for `u < δ`, and `b^1`.
pub fn digits<B: Builder>(b: &mut B, r: &[B::V], bp: &[Fp], delta: usize) -> B::V {
    let n = r.len();
    debug_assert!(delta <= 1 << n && bp.len() >= delta.max(2));
    let one = b.one();
    let mut whole = Vec::with_capacity(n + 1);
    let (mut acc, mut x) = (one, Fp2::from(bp[1]));
    whole.push(acc);
    for &rt in r {
        let xm = b.constant(x - Fp2::ONE);
        let f = b.muladd(rt, xm, one);
        acc = b.mul(acc, f);
        x *= x;
        whole.push(acc);
    }
    let (mut total, mut a) = (b.zero(), 0usize);
    for i in (0..=n).rev() {
        if (delta >> i) & 1 == 1 {
            let mut at = whole[i];
            for (t, &rt) in r.iter().enumerate().skip(i) {
                let f = side(b, rt, (a >> t) & 1);
                at = b.mul(at, f);
            }
            let ba = konst(b, bp[a]);
            total = b.muladd(at, ba, total);
            a += 1 << i;
        }
    }
    total
}

/// `b^u` for `u < n`, `b = 2^log` (`relation::base_powers`).
pub fn base_powers(log: u32, n: usize) -> Vec<Fp> {
    let b = Fp::from_u64(1 << log);
    let mut out = Vec::with_capacity(n);
    let mut x = Fp::ONE;
    for _ in 0..n {
        out.push(x);
        x *= b;
    }
    out
}

/// `Σ_c λ^c·Π_{g ∈ children(c)} child_g`, children in order, `fan` each
/// (`verify::node_sum`).
pub fn node_sum<B: Builder>(b: &mut B, children: &[B::V], fan: usize, lambda: B::V) -> B::V {
    let mut acc = b.zero();
    let mut w = b.one();
    let groups = children.len().div_ceil(fan);
    for (c, group) in children.chunks(fan).enumerate() {
        let p = product(b, group);
        acc = b.muladd(w, p, acc);
        if c + 1 < groups {
            w = b.mul(w, lambda);
        }
    }
    acc
}

/// A sumcheck round's map from its running claim to the next: at `x`, the
/// polynomial through `(0, g₀), (1, claim − g₀), (2, g₂), …, (d, g_d)`,
/// `msg = [g₀, g₂, …, g_d]`, is `a + b·claim` (`verify::interpolate` over
/// `verify::round_values`): `a = g₀·(L₀ − L₁)(x) + Σ_{i≥2} g_i·L_i(x)` and
/// `b = L₁(x)`, `L_i` the Lagrange basis at the nodes `0 … d`.
pub fn round<B: Builder>(b: &mut B, msg: &[B::V], x: B::V) -> (B::V, B::V) {
    let d = msg.len();
    let diffs: Vec<B::V> = (0..=d)
        .map(|j| {
            let k = konst(b, Fp::from_u64(j as u64));
            b.sub(x, k)
        })
        .collect();
    let lagrange: Vec<B::V> = (0..=d)
        .map(|i| {
            let mut den = Fp::ONE;
            let mut num = None;
            for (j, &dj) in diffs.iter().enumerate().filter(|&(j, _)| j != i) {
                den *= fp(i as i64 - j as i64);
                num = Some(match num {
                    None => dj,
                    Some(n) => b.mul(n, dj),
                });
            }
            let inv = konst(b, den.inverse().expect("distinct nodes"));
            b.mul(num.expect("two nodes at least"), inv)
        })
        .collect();
    let l01 = b.sub(lagrange[0], lagrange[1]);
    let mut a = b.mul(msg[0], l01);
    for (&gi, &li) in msg[1..].iter().zip(&lagrange[2..]) {
        a = b.muladd(gi, li, a);
    }
    (a, lagrange[1])
}

/// The final claim of `rounds` from `claim` at `point` (`verify::replay`).
pub fn replay<B: Builder>(
    b: &mut B,
    rounds: &[Vec<B::V>],
    point: &[B::V],
    mut claim: B::V,
) -> B::V {
    for (msg, &x) in rounds.iter().zip(point) {
        let (a, k) = round(b, msg, x);
        claim = b.muladd(k, claim, a);
    }
    claim
}

/// [`replay`] as a map of its starting claim, `[A, B]` with
/// `replay(claim) = A + B·claim`: what a call that has the rounds but not yet
/// the claim keeps, the claim being another call's to finish.
pub fn affine<B: Builder>(b: &mut B, rounds: &[Vec<B::V>], point: &[B::V]) -> [B::V; 2] {
    let (mut acc_a, mut acc_b) = (b.zero(), b.one());
    for (msg, &x) in rounds.iter().zip(point) {
        let (a, k) = round(b, msg, x);
        acc_a = b.muladd(k, acc_a, a);
        acc_b = b.mul(k, acc_b);
    }
    [acc_a, acc_b]
}

/// `eq(r, ·)` at a run family's indices, `r` the high part of a point
/// (`local::High`): the table of an index's low bits, at most six, times the
/// product of one factor a bit over the rest, formed once a distinct high
/// part. Zero past `2^|r|`, as `setup::weight` weighs an address outside the
/// cube. An index is a constant of the program, as every offset of a fold's
/// layout is.
pub struct High<V> {
    r: Vec<V>,
    low: Vec<V>,
    bits: usize,
    tops: BTreeMap<usize, V>,
    ats: BTreeMap<usize, V>,
}

impl<V: Copy> High<V> {
    pub fn new<B: Builder<V = V>>(b: &mut B, r: &[V]) -> High<V> {
        let bits = r.len().min(CH);
        High {
            r: r.to_vec(),
            low: eq_table(b, &r[..bits]),
            bits,
            tops: BTreeMap::new(),
            ats: BTreeMap::new(),
        }
    }

    /// `eq(r_{≥bits}, h)`.
    fn top<B: Builder<V = V>>(&mut self, b: &mut B, h: usize) -> V {
        if let Some(&t) = self.tops.get(&h) {
            return t;
        }
        let t = eq_at(b, &self.r[self.bits..], h);
        self.tops.insert(h, t);
        t
    }

    /// `eq(r, i)`.
    pub fn at<B: Builder<V = V>>(&mut self, b: &mut B, i: usize) -> V {
        if let Some(&e) = self.ats.get(&i) {
            return e;
        }
        let t = self.top(b, i >> self.bits);
        let e = b.mul(self.low[i & ((1 << self.bits) - 1)], t);
        self.ats.insert(i, e);
        e
    }

    /// `Σ_{k<n} f(k)·eq(r, base + k)`: the scalars of `n` runs from run
    /// `base`, in order, a high part at a time.
    pub fn sum<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        base: usize,
        n: usize,
        mut f: impl FnMut(&mut B, usize) -> V,
    ) -> V {
        let mask = (1 << self.bits) - 1;
        let (mut total, mut i) = (b.zero(), 0);
        while i < n {
            let h = (base + i) >> self.bits;
            let end = n.min(((h + 1) << self.bits) - base);
            let mut part = b.zero();
            for k in i..end {
                let fk = f(b, k);
                part = b.muladd(fk, self.low[(base + k) & mask], part);
            }
            let t = self.top(b, h);
            total = b.muladd(part, t, total);
            i = end;
        }
        total
    }
}
