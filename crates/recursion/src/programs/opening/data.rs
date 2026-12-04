//! The generic opening's data arithmetic (`docs/spec/recursion.md` §5.1
//! items 4 and 6): a place of the root's layout a term reads is a value the
//! program computed — a running offset, a segment's start — never a constant
//! of the program, so its weight `eq(r, X)` is formed from `X`'s six-bit
//! digits, each the index of a `READ` from a 64-entry table of six of `r`'s
//! coordinates; runs laid one after another from a data `X` read a **joined
//! table** whose carries the data decide; and the opening matrix's width and
//! rank are functions of the verified total of root blocks.
//!
//! - [`digits`]: `DIGITS(x, k)`, `x_{i+1} = SPLIT(2^10·x_i)` at 16 and `d_i =
//!   x_i − 64·x_{i+1}`, `3(k − 1)` rows; each digit's `READ` holds it below
//!   64, the last high part among them, so `x = Σ 64^i·d_i < 64^k ≤ 2^48`
//!   holds on the integers and the digits are `x`'s, the only ones.
//! - [`Factors`]: `eq(r, x)` at a data `x`, `r` padded with zeros to `6k`
//!   coordinates: the product of `k` `READ`s, one a digit.
//! - [`Joined`]: `Σ_{u<U} f(u)·eq(r, X + u)` for a data `X = 64H + a`:
//!   `J[i] = T[i mod 64]·E_{⌊i/64⌋}` for `i < U + 63`, `T` the table of the
//!   run's low six coordinates and `E_c = eq(r_high, H + c)`, each from
//!   `DIGITS(H + c, k − 1)`; run `u`'s weight is `J[a + u]`, a `READ` at `a`
//!   of the 64 entries from `J[u]`.
//! - [`ge`]: `[x ≥ t]`, the high part of `SPLIT(x + 2^s − t)` at `s`, held to
//!   `{0, 1}`.
//! - [`open_matrix`]: `q = ⌊B/256⌋` and `r = B mod 256` by `SPLIT(2^8·B)` at
//!   16, `q` held below `2^16`; the slice count `q + [r ≥ 1]`, the width `w =
//!   B + [q ≥ 1]·(256 − B)` and the rank `n_D = n_1 + Σ_t Δ_t·[w ≥ t]` over
//!   the widths `t` at which the ℓ∞ table's rank steps up, constants of the
//!   table: `pcs_verify::Schedule::plan`'s `open_blocks` and `n_d`, the last
//!   slice included, which it views at the batch's one width.

use field::{Fp, Fp2};
use pcs_verify::params::{try_linf_rank, Level, D_C, OPEN_SLICE};

use super::arith::{eq_table, product};
use crate::builder::{Builder, Class};

/// A digit's coordinates: a factor's table is `2^6` entries.
pub const DIGIT_BITS: usize = 6;
/// A digit's table, 64 entries.
pub const RADIX: usize = 1 << DIGIT_BITS;

/// `DIGITS(x, k)`: the `k` six-bit digits of the base value `x`, low first,
/// and its high parts `x_1 … x_{k−1}`, `x_{i+1} = ⌊x_i/64⌋`. `3(k − 1)` rows
/// beside two constants. Nothing here bounds a digit: the caller's `READ` of
/// each, the last high part among them, holds it below 64, without which a
/// digit is not `x`'s.
pub fn digits<B: Builder>(b: &mut B, x: B::V, k: usize, class: Class) -> (Vec<B::V>, Vec<B::V>) {
    assert!((1..=8).contains(&k), "1 to 8 digits, below 2^48, not {k}");
    let up = b.base(1 << (16 - DIGIT_BITS));
    let minus = b.constant(Fp2::from(-Fp::from_u64(RADIX as u64)));
    let (mut ds, mut highs) = (Vec::with_capacity(k), Vec::with_capacity(k - 1));
    let mut xi = x;
    for _ in 1..k {
        let scaled = b.mul(xi, up);
        let next = b.split(scaled, 16, class);
        ds.push(b.muladd(next, minus, xi));
        highs.push(next);
        xi = next;
    }
    ds.push(xi);
    (ds, highs)
}

/// `eq(r, ·)` at data indices of `6k` bits: `k` tables of 64 entries, table
/// `t` over `r`'s coordinates `6t … 6t + 5`, zeros past `r`'s length — so an
/// index with a bit past `r` weighs 0, as one outside the cube does.
pub struct Factors<V, Bl> {
    tables: Vec<Bl>,
    _v: core::marker::PhantomData<V>,
}

impl<V: Copy, Bl> Factors<V, Bl> {
    /// The tables of `r` at `k` digits, built once a call: `k` `eq` tables of
    /// six coordinates.
    pub fn new<B: Builder<V = V, Block = Bl>>(b: &mut B, r: &[V], k: usize) -> Factors<V, Bl> {
        assert!(
            r.len() <= DIGIT_BITS * k,
            "{} coordinates past {k} digits",
            r.len()
        );
        let zero = b.zero();
        let tables = (0..k)
            .map(|t| {
                let coords: Vec<V> = (0..DIGIT_BITS)
                    .map(|j| r.get(DIGIT_BITS * t + j).copied().unwrap_or(zero))
                    .collect();
                let e = eq_table(b, &coords);
                b.block(&e)
            })
            .collect();
        Factors {
            tables,
            _v: core::marker::PhantomData,
        }
    }

    /// The digits these tables take.
    pub fn k(&self) -> usize {
        self.tables.len()
    }

    /// `eq(r, x)` at `x`'s digits `d`, low first: a `READ` a digit, each
    /// holding its digit below 64, and their product.
    pub fn at<B: Builder<V = V, Block = Bl>>(&self, b: &mut B, d: &[V], class: Class) -> V {
        assert_eq!(d.len(), self.tables.len(), "a digit a table");
        let reads: Vec<V> = self
            .tables
            .iter()
            .zip(d)
            .map(|(t, &di)| b.read(t, di, class))
            .collect();
        product(b, &reads)
    }

    /// `eq(r, x)` at the base value `x`: its digits, then [`Factors::at`].
    pub fn of<B: Builder<V = V, Block = Bl>>(&self, b: &mut B, x: V, class: Class) -> V {
        let (d, _) = digits(b, x, self.k(), class);
        self.at(b, &d, class)
    }
}

/// The weights `eq(r, X + u)`, `u < U`, of the runs a part lays one after
/// another from a data `X` (`docs/spec/recursion.md` §5.1 item 4,
/// "Carries"): `X = 64H + a`, `a` its low digit, and the joined table
/// `J[i] = T[i mod 64]·E_{⌊i/64⌋}`, `i < U + 63`, consecutive products, so
/// each window of 64 is a `READ` block.
pub struct Joined<V, Bl> {
    j: Vec<V>,
    a: V,
    _b: core::marker::PhantomData<Bl>,
}

/// The tables a joined run over `r` reads, built once a call and shared by
/// every part whose runs have `r`'s coordinates: `T` of `r[..6]`, and the
/// high factors over `r[6..]` at `k − 1` digits.
pub struct RunTables<V, Bl> {
    t: Vec<V>,
    high: Factors<V, Bl>,
}

impl<V: Copy, Bl> RunTables<V, Bl> {
    /// `r`'s tables, low first, padded with zeros to `6k` coordinates.
    pub fn new<B: Builder<V = V, Block = Bl>>(b: &mut B, r: &[V], k: usize) -> RunTables<V, Bl> {
        assert!(k >= 2, "a high digit");
        let zero = b.zero();
        let low: Vec<V> = (0..DIGIT_BITS)
            .map(|j| r.get(j).copied().unwrap_or(zero))
            .collect();
        let t = eq_table(b, &low);
        let high: Vec<V> = r.iter().skip(DIGIT_BITS).copied().collect();
        RunTables {
            t,
            high: Factors::new(b, &high, k - 1),
        }
    }

    /// The digits an index takes: one low, the high factors' rest.
    pub fn k(&self) -> usize {
        1 + self.high.k()
    }

    /// `eq(r, x)` at one data index `x`: its digits, the low one's `READ` of
    /// `T` and the high factors'.
    pub fn at<B: Builder<V = V, Block = Bl>>(&self, b: &mut B, x: V, class: Class) -> V {
        let (d, _) = digits(b, x, self.k(), class);
        let t = b.block(&self.t);
        let low = b.read(&t, d[0], class);
        let high = self.high.at(b, &d[1..], class);
        b.mul(low, high)
    }
}

impl<V: Copy, Bl> Joined<V, Bl> {
    /// The table of `U` runs from `x` over the run coordinates `r`, low
    /// first, padded with zeros to `6k`: [`RunTables`] of `r`, then
    /// [`Joined::over`] them.
    pub fn new<B: Builder<V = V, Block = Bl>>(
        b: &mut B,
        r: &[V],
        x: V,
        runs: usize,
        k: usize,
        class: Class,
    ) -> Joined<V, Bl> {
        let tables = RunTables::new(b, r, k);
        Joined::over(b, &tables, x, runs, class)
    }

    /// The table of `U` runs from `x` over `tables`' coordinates:
    /// `⌈(U + 63)/64⌉` high factors, `E_0` from `x`'s own digits and each
    /// later `E_c` from `DIGITS(H + c, k − 1)`, then the `U + 63` entries.
    pub fn over<B: Builder<V = V, Block = Bl>>(
        b: &mut B,
        tables: &RunTables<V, Bl>,
        x: V,
        runs: usize,
        class: Class,
    ) -> Joined<V, Bl> {
        assert!(runs >= 1, "a run");
        let (d, highs) = digits(b, x, tables.k(), class);
        let (a, h) = (d[0], highs[0]);
        let n = runs + RADIX - 1;
        let tops = n.div_ceil(RADIX);
        let mut e = Vec::with_capacity(tops);
        e.push(tables.high.at(b, &d[1..], class));
        for c in 1..tops {
            let k_c = b.base(c as u64);
            let hc = b.add(h, k_c);
            e.push(tables.high.of(b, hc, class));
        }
        // The entries last, consecutive: each window of 64 a block.
        let j: Vec<V> = (0..n)
            .map(|i| b.mul(tables.t[i % RADIX], e[i / RADIX]))
            .collect();
        Joined {
            j,
            a,
            _b: core::marker::PhantomData,
        }
    }

    /// Run `u`'s weight, `J[a + u]`: a `READ` at `a` of the 64 entries from
    /// `J[u]`, holding `a` below 64.
    pub fn weight<B: Builder<V = V, Block = Bl>>(&self, b: &mut B, u: usize, class: Class) -> V {
        let block = b.block(&self.j[u..u + RADIX]);
        b.read(&block, self.a, class)
    }

    /// `Σ_{u<U} f(u)·eq(r, X + u)`.
    pub fn sum<B: Builder<V = V, Block = Bl>>(
        &self,
        b: &mut B,
        runs: usize,
        class: Class,
        mut f: impl FnMut(&mut B, usize) -> V,
    ) -> V {
        let mut acc = b.zero();
        for u in 0..runs {
            let w = self.weight(b, u, class);
            let fu = f(b, u);
            acc = b.muladd(fu, w, acc);
        }
        acc
    }
}

/// `[x ≥ t]` for base values `x` and `t` below `2^s`, `16 ≤ s ≤ 32`, `t` the
/// constant `t`: the high part of `SPLIT(x + 2^s − t)` at `s`, held to `{0,
/// 1}` by `o·o = o`. Four rows beside a constant.
pub fn ge<B: Builder>(b: &mut B, x: B::V, t: u64, s: u32, class: Class) -> B::V {
    assert!(
        (16..=32).contains(&s) && t <= 1 << s,
        "a comparison below 2^{s}"
    );
    let c = b.base((1u64 << s) - t);
    let y = b.add(x, c);
    let o = b.split(y, s, class);
    let sq = b.mul(o, o);
    b.assert_eq(sq, o, class);
    o
}

/// [`ge`] of a data `t`: `[x ≥ t]`, one row more.
pub fn ge_data<B: Builder>(b: &mut B, x: B::V, t: B::V, s: u32, class: Class) -> B::V {
    assert!((16..=32).contains(&s), "a comparison below 2^{s}");
    let c = b.base(1u64 << s);
    let y = b.add(x, c);
    let y = b.sub(y, t);
    let o = b.split(y, s, class);
    let sq = b.mul(o, o);
    b.assert_eq(sq, o, class);
    o
}

/// The ℓ∞ table's rank of the opening matrix at `w` root blocks a slice
/// (`pcs_verify::Schedule::plan`'s `n_d`), `root` any root level, which share
/// the fields it reads.
pub fn rank_at(root: &Level, w: usize) -> usize {
    let eta = (1u64 << root.log_b) - 1;
    try_linf_rank(D_C, eta, w * root.d_op() * root.open_digits / D_C)
        .expect("a rank at every width up to an opening slice")
}

/// The opening matrix's rank as constants: its rank at one block, and each
/// width `t ≤ 256` at which it steps up, with the step.
pub fn rank_steps(root: &Level) -> (usize, Vec<(u64, usize)>) {
    let first = rank_at(root, 1);
    let mut steps = Vec::new();
    let mut last = first;
    for w in 2..=OPEN_SLICE {
        let r = rank_at(root, w);
        if r != last {
            steps.push((w as u64, r - last));
            last = r;
        }
    }
    (first, steps)
}

/// The opening matrix of a batch of `B` root blocks, as values
/// (`docs/spec/recursion.md` §5.1 item 6).
#[derive(Clone, Copy, Debug)]
pub struct OpenMatrix<V> {
    /// `⌊B/256⌋` and `B mod 256`.
    pub q: V,
    pub r: V,
    /// The slices, `⌈B/w⌉ = q + [r ≥ 1]`.
    pub slices: V,
    /// The width `w = min(B, 256)`.
    pub width: V,
    /// The rank `n_D` at `w`.
    pub rank: V,
}

/// The opening matrix of `total` root blocks, a base value below `2^24`:
/// its split at eight bits, its slices, width and rank (`rank_steps(root)`'s
/// constants). About 20 rows and four a step of the rank.
pub fn open_matrix<B: Builder>(
    b: &mut B,
    total: B::V,
    root: &Level,
    class: Class,
) -> OpenMatrix<B::V> {
    let k8 = b.base(1 << 8);
    let scaled = b.mul(total, k8);
    let q = b.split(scaled, 16, class);
    b.range(q, 16, class);
    let minus = b.constant(Fp2::from(-Fp::from_u64(OPEN_SLICE as u64)));
    let r = b.muladd(q, minus, total);
    let partial = ge(b, r, 1, 16, class);
    let slices = b.add(q, partial);
    // `w = B + [q ≥ 1]·(256 − B)`.
    let whole = ge(b, q, 1, 16, class);
    let k256 = b.base(OPEN_SLICE as u64);
    let short = b.sub(k256, total);
    let width = b.muladd(whole, short, total);
    let (first, steps) = rank_steps(root);
    let mut rank = b.base(first as u64);
    for (t, step) in steps {
        let at = ge(b, width, t, 16, class);
        let s = b.base(step as u64);
        rank = b.muladd(at, s, rank);
    }
    OpenMatrix {
        q,
        r,
        slices,
        width,
        rank,
    }
}

/// Opening slice `i`'s blocks, `min(w, B − w·i)`, for `i` below the
/// matrix's slices: `w` but in the last, which holds the rest. `B` below
/// `2^17`.
pub fn slice_blocks<B: Builder>(
    b: &mut B,
    m: &OpenMatrix<B::V>,
    total: B::V,
    i: B::V,
    class: Class,
) -> B::V {
    let before = b.mul(m.width, i);
    let left = b.sub(total, before);
    // `[left ≥ w]`: a whole slice; else the rest.
    let whole = ge_data(b, left, m.width, 17, class);
    let short = b.sub(m.width, left);
    let minus = b.constant(Fp2::from(-Fp::ONE));
    let cut = b.mul(whole, minus);
    let one = b.one();
    let part = b.add(one, cut);
    // `w − (1 − whole)·(w − left)`.
    let take = b.mul(part, short);
    b.sub(m.width, take)
}
