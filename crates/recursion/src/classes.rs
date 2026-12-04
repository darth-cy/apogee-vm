//! The leaf's root classes, `docs/spec/recursion.md` §6.4 ("The class set"):
//! the `(μ, ρ)` pairs, `2^μ` the root successor's entries and `ρ = ⌈log₂
//! rows⌉` its relation's rows, that a batch of at most `K` supported shards
//! reaches — any mix of the supported pairs, in any order, of any length from
//! 1 to `K` — or a conservative superset of them, never fewer.
//!
//! A batch's class is the native planner's (`pcs_verify::Schedule::plan`
//! under shard grouping, [`class_of`]). Its layout (`pcs_verify::relation::
//! Layout`) is a sum of each group's parts but for the response region, where
//! each group's response sits at a multiple of its own plane after the one
//! before it: the order moves the alignment, so the same shards in another
//! order may end at another length, and the set is not a function of the
//! batch's multiset alone. Two facts bound it without listing batches:
//!
//! - **Monotone.** Inserting a shard anywhere never shortens a segment or
//!   moves a start back (every part is a nonnegative sum, every alignment a
//!   monotone rounding up), so a batch's `len` and `rows` are at least each of
//!   its shards' alone: `μ` and `ρ` are at least the least single shard's.
//! - **Linear.** Each segment of `K` shards is at most `K` times the most any
//!   one supported kind adds to it, plus its alignment slack, and the
//!   batch-wide parts — the opening slices `⌈B/256⌉` and their rank `n_D` at
//!   `min(B, 256)` blocks — are monotone in the blocks `B ≤ K·n_max`: the
//!   **layout bound** `len ≤ L_K` and `rows ≤ R_K`. `L_K` is the lesser of
//!   that sum of each segment's most and `K` times the most one kind's parts
//!   and plane come to, plus every segment's alignment run and the
//!   batch-wide segments: a shard's parts are all its own kind's.
//!
//! A program of class `μ` — `ROOT(μ)`, `ROOT_END(μ)` and the tail of `μ` —
//! reads the batch's layout from its data and is compiled from `μ` alone:
//! the planner lays out everything after the root from the root successor's
//! class (`pcs_verify::params::tail_of`), and every root level shares the
//! fields the root reads. So any batch that plans at `μ`, of any length,
//! is a template for every batch of class `μ`; [`templates`] finds one for
//! every `μ` of the bound's range, never by sampling.
//!
//! Between them, rows and length grow together. A batch's `len` is its
//! groups' parts, `len_raw`, plus its batch-wide segments and its alignment
//! padding, both at most `X` at the bounds' counts; its rows are its groups'
//! plus at most `R₀` batch-wide ones. With `r⁺` and `r⁻` the largest and
//! least ratio of a kind's rows to its parts, a batch of class `μ` has
//! `len_raw ≤ 2^μ`, so at most `r⁺·2^μ + R₀` rows, and `len_raw >
//! 2^{μ−1} − X`, so at least `r⁻·(2^{μ−1} − X)`: its `ρ` lies in a band of
//! `μ` ([`Bounds::band`]). The **superset** is that band over `μ` from the
//! least single shard's to `⌈log₂ L_K⌉`, clipped to the least single shard's
//! `ρ` and `⌈log₂ R_K⌉`. [`sampled`] finds classes batches do reach — every
//! single-family batch of each length, and random mixes in random orders —
//! a lower bound, which the tests hold inside the superset.

use std::collections::{BTreeMap, BTreeSet};

use constants::family;
use pcs_verify::params::{Level, Schedule, Shape, D_C, D_F1, D_F2, GROUPING, Q_BITS};
use pcs_verify::relation::CHUNK;
use pcs_verify::Refusal;
use verifier_core::Kind;

use crate::programs::opening::Plan;

/// The application families' standard heights (`docs/spec/circuits.md`
/// §1.1, approved 2026-12-03): the execution families, `MUL_DIV` and
/// `ATOMICS` at `2^20`, the window families at `2^18`, the public pair at
/// `2^12` and the delegation families at `2^16`. RX's families have none: a
/// node's heights are its class's.
pub fn standard_pairs() -> Vec<(u32, u32)> {
    use family as x;
    let mut out = Vec::new();
    for f in x::ADD_SUB_LUI_AUIPC..=x::ATOMICS {
        out.push((f, 1 << 20));
    }
    for f in [x::INIT_TEARDOWN, x::ZERO_WINDOWS, x::ADVICE_WINDOWS] {
        out.push((f, 1 << 18));
    }
    for f in [x::PUBLIC_INPUT, x::PUBLIC_OUTPUT] {
        out.push((f, 1 << 12));
    }
    for f in [x::POSEIDON2, x::POSEIDON2_ROUNDS, x::MUL_DIV_U256] {
        out.push((f, 1 << 16));
    }
    for f in x::FALCON..=x::MPT_ROUNDS {
        out.push((f, 1 << 16));
    }
    out.sort_unstable();
    out
}

/// The kind of `(f, h)`'s circuit (`docs/spec/recursion.md` §5.1); `None`
/// where the registry has no circuit there.
pub fn kind_of(f: u32, h: u32) -> Option<Kind> {
    if !h.is_power_of_two() {
        return None;
    }
    constraints::family_circuit(f, h.trailing_zeros()).map(|c| Kind::of(&c.artifact))
}

/// A batch's root class: `μ`, its successor's `log₂` entries, and `ρ =
/// ⌈log₂ rows⌉`, as `pcs_verify::Schedule::plan` lays the batch out under
/// shard grouping; or the planner's refusal.
pub fn class_of(kinds: &[Kind]) -> Result<(u32, u32), Refusal> {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    let schedule = Schedule::plan(&shapes, GROUPING)?;
    Ok(class_of_schedule(schedule))
}

/// [`class_of`] of a planned schedule.
pub fn class_of_schedule(schedule: Schedule) -> (u32, u32) {
    let plan = Plan::new(schedule, 0);
    (plan.mu() as u32, plan.tau1() as u32)
}

/// What one shard of a kind adds to its batch's root layout
/// (`pcs_verify::relation::Layout::new`), segment by segment, under its own
/// root level; and its rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parts {
    /// Its root blocks, `n(κ)`.
    pub blocks: usize,
    /// Its response region: `fold_digits·plane`, at a multiple of `plane`.
    pub z: usize,
    pub plane: usize,
    /// Its partials, images, fold quotient, inner quotients and outer
    /// quotients, entries.
    pub e: usize,
    pub t: usize,
    pub q_fold: usize,
    pub q_inner: usize,
    pub q_outer: usize,
    /// Its outer slices and their rows, `Σ n_B`.
    pub slices: usize,
    pub outer: usize,
    /// Its rows but the batch-wide ones: its fold row, its `n_A` inner rows
    /// and its outer rows.
    pub rows: usize,
}

impl Parts {
    /// The parts of a shard of `kind`; `None` where it has no root level.
    pub fn of(kind: &Kind) -> Option<Parts> {
        let shape = kind.shape();
        let root = shape.root()?;
        let per_column = (1usize << shape.num_vars) / root.block_len();
        let places = root.places();
        let commitments: Vec<usize> = shape.columns.iter().map(|c| c * per_column).collect();
        let blocks: usize = commitments.iter().sum();
        let slices: usize = commitments
            .iter()
            .map(|c| c.div_ceil(root.slice_blocks))
            .sum();
        let plane = root.m * root.src_digits * root.d_a;
        let fold = root.d_op() * places;
        Some(Parts {
            blocks,
            z: root.fold_digits * plane,
            plane,
            e: blocks * fold,
            t: blocks * root.n_a * root.d_a * places,
            q_fold: fold,
            q_inner: root.n_a * root.d_a * places,
            q_outer: slices * root.n_b * D_C * places,
            slices,
            outer: slices * root.n_b,
            rows: 1 + root.n_a + slices * root.n_b,
        })
    }

    /// Its parts' entries before any alignment.
    fn raw(&self) -> usize {
        self.z + self.e + self.t + self.q_fold + self.q_inner + self.q_outer
    }
}

/// The fields every root level shares (`pcs_verify::relation`'s `shared`):
/// the first supported kind's root, at the opening matrix of `blocks`
/// blocks.
fn shared_root(kind: &Kind) -> Level {
    kind.shape()
        .root()
        .expect("a supported kind has a root level")
}

/// The opening slices and their rank at `blocks` root blocks
/// (`pcs_verify::Schedule::plan`): `⌈B/w⌉` slices of `w = min(B, 256)`
/// blocks, ranked at `w`.
pub fn open_matrix(root: &Level, blocks: usize) -> (usize, usize) {
    let w = blocks.min(pcs_verify::params::OPEN_SLICE);
    let eta = (1u64 << root.log_b) - 1;
    let n_d = pcs_verify::params::try_linf_rank(D_C, eta, w * root.d_op() * root.open_digits / D_C)
        .expect("a rank at every width up to an opening slice");
    (blocks.div_ceil(w), n_d)
}

/// The bounds over every legal batch of at most `k` shards of `kinds`.
#[derive(Clone, Debug)]
pub struct Bounds {
    pub k: usize,
    /// The least `μ` and `ρ` a single shard reaches, and the layout bound's
    /// `⌈log₂ L_K⌉` and `⌈log₂ R_K⌉`.
    pub mu: (u32, u32),
    pub rho: (u32, u32),
    /// The layout bound itself, `L_K` entries, and `R_K` rows.
    pub len: usize,
    pub rows: usize,
    /// The most and least rows a part of entries brings, the batch-wide
    /// rows' most, `R₀`, and the most a layout holds beside its groups'
    /// parts, `X`: its batch-wide segments and its alignment padding.
    ratio: (f64, f64),
    shared_rows: usize,
    extra: usize,
}

impl Bounds {
    /// The bounds of batches of at most `k` shards of `kinds`.
    pub fn new(kinds: &[Kind], k: usize) -> Bounds {
        assert!(k >= 1 && !kinds.is_empty(), "a batch has a shard");
        let parts: Vec<Parts> = kinds
            .iter()
            .map(|kd| Parts::of(kd).expect("a supported kind has a root level"))
            .collect();
        let root = shared_root(&kinds[0]);
        let places = root.places();
        let max = |f: fn(&Parts) -> usize| parts.iter().map(f).max().unwrap_or(0);

        // The batch-wide parts at their most: `B ≤ K·n_max`, the opening
        // slices and their rank monotone in it.
        let blocks = k * max(|p| p.blocks);
        let (o, n_d) = open_matrix(&root, blocks);
        let slices = k * max(|p| p.slices);
        let outer = k * max(|p| p.outer);
        let fold = root.d_op() * places;
        let image = root.d_a * places;
        // Each segment at its most, after its alignment slack: `run − 1`
        // entries at most before its start; the responses each `plane − 1`.
        let mut len = 0usize;
        // The alignment padding at most: each segment's run, and each
        // response's plane, below.
        let mut padding = k * max(|p| p.plane);
        let mut add = |seg: usize, run: usize| {
            len = len.next_multiple_of(run) + seg;
            padding += run;
        };
        let z = k * max(|p| p.z + p.plane);
        add(z, CHUNK);
        add(k * max(|p| p.e), fold);
        add(k * max(|p| p.t), image);
        add(k * max(|p| p.q_fold), fold);
        add(k * max(|p| p.q_inner), image);
        add(k * max(|p| p.q_outer), D_C * places);
        let mut wide = o * n_d * D_C * places;
        add(o * n_d * D_C * places, D_C * places);
        if root.compress {
            let segments = [
                ((outer + o * n_d) * D_C * Q_BITS, CHUNK),
                ((slices + o) * D_F1 * places, D_F1 * places),
                ((slices + o) * D_F1 * Q_BITS, D_F1 * Q_BITS),
                ((slices + o) * D_F2 * places, D_F2 * places),
            ];
            for (seg, run) in segments {
                add(seg, run);
                wide += seg;
            }
        }
        let chains = if root.compress { 2 * (slices + o) } else { 0 };
        let rows = k * max(|p| p.rows) + o * n_d + chains + 1;
        // A second bound, tighter where the segments' largest kinds differ:
        // a layout is its groups' parts, each response after at most its
        // plane's slack, every other segment after at most its run's, then
        // its batch-wide segments. A shard's parts and plane are its own
        // kind's, so `K` of them come to at most `K` times the most any one
        // kind brings, rather than the sum of each segment's most.
        let runs = padding - k * max(|p| p.plane);
        let tight = k * max(|p| p.raw() + p.plane) + runs + wide;
        let len = len.min(tight);

        // The least a single shard reaches.
        let single: Vec<(u32, u32)> = kinds
            .iter()
            .map(|kd| class_of(std::slice::from_ref(kd)).expect("a single supported shard plans"))
            .collect();
        let mu_lo = single.iter().map(|c| c.0).min().unwrap();
        let rho_lo = single.iter().map(|c| c.1).min().unwrap();

        // The band: a shard's rows per entry of its parts.
        let ratio = |p: &Parts| p.rows as f64 / p.raw() as f64;
        let hi = parts.iter().map(ratio).fold(0.0, f64::max);
        let lo = parts.iter().map(ratio).fold(f64::INFINITY, f64::min);
        Bounds {
            k,
            mu: (mu_lo, ceil_log2(len)),
            rho: (rho_lo, ceil_log2(rows)),
            len,
            rows,
            ratio: (hi, lo),
            shared_rows: o * n_d + chains + 1,
            extra: wide + padding,
        }
    }

    /// The `ρ` a batch of class `μ` may have: at most `⌈log₂(r⁺·2^μ +
    /// R₀)⌉` and at least `⌈log₂(r⁻·(2^{μ−1} − X))⌉`, clipped to the
    /// bounds' `ρ`. The ratios are rounded outward by one part in `2^20`,
    /// so the floating point never narrows the band.
    pub fn band(&self, mu: u32) -> (u32, u32) {
        let (hi, lo) = self.ratio;
        let (hi, lo) = (hi * (1.0 + 1e-6), lo * (1.0 - 1e-6));
        let top = hi * (1u64 << mu) as f64 + self.shared_rows as f64;
        let floor = (1u64 << mu.saturating_sub(1)) as f64 - self.extra as f64;
        let bottom = (lo * floor).max(1.0);
        let rho_hi = (top.log2().ceil() as u32).min(self.rho.1);
        let rho_lo = (bottom.log2().floor() as u32).max(self.rho.0);
        (rho_lo, rho_hi.max(rho_lo))
    }
}

fn ceil_log2(x: usize) -> u32 {
    x.next_power_of_two().trailing_zeros()
}

/// The class set's superset: for every `μ` of the bounds, every `ρ` of its
/// band.
pub fn superset(bounds: &Bounds) -> BTreeSet<(u32, u32)> {
    let mut out = BTreeSet::new();
    for mu in bounds.mu.0..=bounds.mu.1 {
        let (lo, hi) = bounds.band(mu);
        for rho in lo..=hi {
            out.insert((mu, rho));
        }
    }
    out
}

/// A template batch, as kind indices, for every `μ` of `bounds`' range that
/// a schedule can plan (`pcs_verify::params::tail_of` gives its tail): `n`
/// copies of one kind, the kinds walked from the largest single class down,
/// each repeated until its class passes the range's top or reaches classes
/// all found already. A copy adds a shard's parts and slack, never more
/// than the layout already holds, so a kind's class grows by at most one a
/// copy and its walk passes every `μ` between its single shard's and where
/// it stops. A template may hold more than `K` shards: it fixes the
/// programs of its `μ` (the module's note), not a batch a leaf proves.
/// `Err` names the least `μ` of the range no template reaches, which no
/// leaf may then be built over.
pub fn templates(kinds: &[Kind], bounds: &Bounds) -> Result<BTreeMap<u32, Vec<usize>>, u32> {
    let (lo, hi) = bounds.mu;
    let plans = |mu: u32| pcs_verify::params::tail_of(1usize << mu).is_some();
    let mut out: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    let mut order: Vec<(u32, usize)> = kinds
        .iter()
        .enumerate()
        .filter_map(|(i, kd)| class_of(std::slice::from_ref(kd)).ok().map(|c| (c.0, i)))
        .collect();
    order.sort_unstable_by(|a, b| b.cmp(a));
    // A walk's copies at most: far past any range a supported kind spans.
    let cap = 64 * bounds.k + 64;
    for &(_, i) in &order {
        for n in 1..=cap {
            let Ok((mu, _)) = class_of(&vec![kinds[i]; n]) else {
                break;
            };
            if mu > hi {
                break;
            }
            let found = out.contains_key(&mu);
            out.entry(mu).or_insert_with(|| vec![i; n]);
            if found && (mu..=hi).all(|m| out.contains_key(&m) || !plans(m)) {
                break;
            }
        }
    }
    match (lo..=hi).find(|&mu| plans(mu) && !out.contains_key(&mu)) {
        Some(mu) => Err(mu),
        None => Ok(out),
    }
}

/// What [`sampled`] found: the classes, each with a batch that reaches it,
/// and the batches the planner refused.
#[derive(Clone, Debug, Default)]
pub struct Sampled {
    pub classes: BTreeMap<(u32, u32), Vec<usize>>,
    pub refused: Vec<(Vec<usize>, String)>,
    pub planned: usize,
}

/// Classes batches of at most `k` shards of `kinds` reach: every
/// single-family batch of each length from 1 to `k` (the probe of
/// `docs/spec/recursion.md` §6.4), and `random` mixes of random lengths in
/// random orders from `seed`. A lower bound on the class set.
pub fn sampled(kinds: &[Kind], k: usize, random: usize, seed: u64) -> Sampled {
    let mut out = Sampled::default();
    let try_batch = |batch: Vec<usize>, out: &mut Sampled| {
        let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
        match class_of(&ks) {
            Ok(c) => {
                out.planned += 1;
                // The shortest batch found for each class.
                let e = out.classes.entry(c).or_insert_with(|| batch.clone());
                if batch.len() < e.len() {
                    *e = batch;
                }
            }
            Err(e) => out.refused.push((batch, e.to_string())),
        }
    };
    for i in 0..kinds.len() {
        for n in 1..=k {
            try_batch(vec![i; n], &mut out);
        }
    }
    let mut state = seed | 1;
    let mut next = || {
        // xorshift64*
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    for _ in 0..random {
        let n = 1 + (next() as usize) % k;
        let batch: Vec<usize> = (0..n).map(|_| (next() as usize) % kinds.len()).collect();
        try_batch(batch, &mut out);
    }
    out
}
