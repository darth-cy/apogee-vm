//! The generic root (`docs/spec/recursion.md` §5.1): a batch's root fold for
//! whatever list of kinds its shards have, its layout's every place a value
//! the programs compute, never a constant of a program.
//!
//! - [`KindAt`]: what fixes `GROUP(κ)` and `SHARD`'s advance, a kind's root
//!   level and its commitments laid as `pcs_verify::Layout::new` lays a
//!   group.
//! - [`Running`]: the running offsets, which `SHARD` advances into the
//!   batch's **totals** and `GROUP` into its own **places** ([`Placed`]),
//!   each response at a multiple of its plane after the one before it
//!   (item 1).
//! - [`Starts`]: the segments' starts and the rows' numbering `ROOT`
//!   computes from the totals, and the opening matrix (item 6).
//! - [`Gen`]: the root's terms at data offsets (items 4–6): a group's
//!   ([`Gen::group`], with its outer slices' rows and chains), an opening
//!   slice's ([`Gen::opening_slice`]) and the end's `κ̃(r₂)` ([`Gen::kappa`]),
//!   which together are `pcs_verify`'s `local`, `contract` and `weights`.
//!   `r₂` and `τ₁` are carried padded with zeros, so one program serves every
//!   successor size and every `ρ` (item 2).
//!
//! The root is a packing level with compression for every supported kind
//! (`pcs_verify::Shape::root`): no trace term and no norm binding reaches
//! it.

use std::collections::BTreeMap;

use field::{Fp, Fp2};
use pcs_verify::local::Run;
use pcs_verify::params::{Level, Method, D_C, D_F1, D_F2, OPEN_SLICE, Q_BITS};
use pcs_verify::relation::CHUNK;
use pcs_verify::setup::Use;
use verifier_core::VerifyError;

use super::arith::{
    base_powers, bit, digits as digit_places, eq_at, eq_eval, eq_table, geometric, geometric_at,
    horner, konst, log2, neg, one_minus, pow, product, side, CH, IOTA,
};
use super::data::{
    digits, ge, open_matrix, rank_steps, slice_blocks, Joined, OpenMatrix, RunTables, DIGIT_BITS,
};
use super::terms::{b_row, DigitRuns, Open, Runs, Uses};
use super::Kind;
use crate::builder::{Builder, Class};

/// A data offset outside every layout a legal batch reaches: an honest
/// prover's never is.
pub const OFFSET: Class = VerifyError::Malformed("a root layout's data offset is out of range");

// -- a kind's constants --------------------------------------------------------

/// What fixes `GROUP(κ)` and `SHARD`'s advance by `κ`: the kind, its root
/// level (`open_blocks` and `n_d` the batch's, never read from it), its
/// commitments' blocks, its outer slices as `(first, blocks)` from the
/// group's first block, its claims (a column each) and its response's plane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindAt {
    pub kind: Kind,
    pub level: Level,
    pub commitments: Vec<usize>,
    pub blocks: usize,
    pub slices: Vec<(usize, usize)>,
    pub claims: usize,
    pub plane: usize,
}

impl KindAt {
    /// The kind's root constants; `None` for a kind no root level covers.
    pub fn of(kind: &Kind) -> Option<KindAt> {
        let shape = kind.shape();
        let mut level = shape.root()?;
        let per_column = (1usize << shape.num_vars) / level.block_len();
        let commitments: Vec<usize> = shape.columns.iter().map(|&c| c * per_column).collect();
        let blocks: usize = commitments.iter().sum();
        level.blocks = blocks;
        let mut slices = Vec::new();
        let mut at = 0;
        for &c in &commitments {
            let mut left = c;
            while left > 0 {
                let n = left.min(level.slice_blocks);
                slices.push((at, n));
                at += n;
                left -= n;
            }
        }
        let plane = level.m * level.src_digits * level.d_a;
        Some(KindAt {
            kind: *kind,
            claims: shape.columns.iter().sum(),
            blocks,
            plane,
            commitments,
            slices,
            level,
        })
    }

    /// The response's entries, its digit planes'.
    pub fn z_len(&self) -> usize {
        self.level.fold_digits * self.plane
    }

    /// The outer rows, `n_B` a slice.
    pub fn outer(&self) -> usize {
        self.slices.len() * self.level.n_b
    }
}

// -- the running offsets -------------------------------------------------------

/// The running offsets after some groups (`docs/spec/recursion.md` §5.1
/// items 1 and 4): root blocks, groups, `z`'s entries, `t`'s and
/// `q_inner`'s image runs, fold and inner rows, outer slices, outer rows
/// and claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Running<V> {
    pub first: V,
    pub groups: V,
    pub z: V,
    pub t: V,
    pub q_inner: V,
    pub rows: V,
    pub slices: V,
    pub outer: V,
    pub claims: V,
}

/// A [`Running`]'s lanes.
pub const RUNNING_LANES: usize = 9;

/// Where a group lies, from the running offsets before it: its first block,
/// its index, its response's plane index (its aligned `z` over its plane),
/// and its `t`, `q_inner`, rows, slices, outer rows and claims before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placed<V> {
    pub first: V,
    pub group: V,
    pub z: V,
    pub t: V,
    pub q_inner: V,
    pub rows: V,
    pub slices: V,
    pub outer: V,
    pub claims: V,
}

impl<V: Copy> Running<V> {
    /// The offsets before any group: all zero.
    pub fn zero<B: Builder<V = V>>(b: &mut B) -> Running<V> {
        let z = b.zero();
        Running {
            first: z,
            groups: z,
            z,
            t: z,
            q_inner: z,
            rows: z,
            slices: z,
            outer: z,
            claims: z,
        }
    }

    /// Its lanes, in field order.
    pub fn lanes(&self) -> [V; RUNNING_LANES] {
        [
            self.first,
            self.groups,
            self.z,
            self.t,
            self.q_inner,
            self.rows,
            self.slices,
            self.outer,
            self.claims,
        ]
    }

    /// The offsets of [`Running::lanes`].
    pub fn of_lanes(x: &[V]) -> Running<V> {
        assert_eq!(x.len(), RUNNING_LANES, "the running offsets' lanes");
        Running {
            first: x[0],
            groups: x[1],
            z: x[2],
            t: x[3],
            q_inner: x[4],
            rows: x[5],
            slices: x[6],
            outer: x[7],
            claims: x[8],
        }
    }

    /// The group of kind `k` laid after these offsets: where it lies, and the
    /// offsets past it. `SHARD` advances the totals by it and `GROUP` its
    /// running offsets, so `ROOT_END` can hold the two equal.
    pub fn place<B: Builder<V = V>>(
        &self,
        b: &mut B,
        k: &KindAt,
        class: Class,
    ) -> (Placed<V>, Running<V>) {
        let (z, z_at) = align(b, self.z, k.plane, class);
        let placed = Placed {
            first: self.first,
            group: self.groups,
            z,
            t: self.t,
            q_inner: self.q_inner,
            rows: self.rows,
            slices: self.slices,
            outer: self.outer,
            claims: self.claims,
        };
        let n_a = k.level.n_a;
        let next = Running {
            first: plus(b, self.first, k.blocks),
            groups: plus(b, self.groups, 1),
            z: plus(b, z_at, k.z_len()),
            t: plus(b, self.t, k.blocks * n_a),
            q_inner: plus(b, self.q_inner, n_a),
            rows: plus(b, self.rows, 1 + n_a),
            slices: plus(b, self.slices, k.slices.len()),
            outer: plus(b, self.outer, k.outer()),
            claims: plus(b, self.claims, k.claims),
        };
        (placed, next)
    }
}

fn plus<B: Builder>(b: &mut B, x: B::V, n: usize) -> B::V {
    let c = b.base(n as u64);
    b.add(x, c)
}

fn times<B: Builder>(b: &mut B, x: B::V, n: usize) -> B::V {
    let c = b.base(n as u64);
    b.mul(x, c)
}

/// `x` rounded up to a multiple of `run`, a power of two below `2^33`: the
/// quotient `⌈x/run⌉`, by `SPLIT` (at `log₂ run`, or at 16 of `x` scaled
/// up), held below `2^40`, and the multiple. A run of 1 is `x` itself.
pub fn align<B: Builder>(b: &mut B, x: B::V, run: usize, class: Class) -> (B::V, B::V) {
    assert!(run.is_power_of_two(), "a run is a power of two");
    let s = run.trailing_zeros();
    assert!(s <= 32, "a run of at most 2^32");
    if s == 0 {
        return (x, x);
    }
    let y = plus(b, x, run - 1);
    let q = if s >= 16 {
        b.split(y, s, class)
    } else {
        let scaled = times(b, y, 1 << (16 - s));
        b.split(scaled, 16, class)
    };
    b.bound(q, (63 - s.max(16)).min(40), class);
    let at = times(b, q, run);
    (q, at)
}

// -- the segments' starts --------------------------------------------------------

/// The root's layout from its totals, as `ROOT` computes it
/// (`docs/spec/recursion.md` §5.1 items 2 and 6): the opening matrix, each
/// segment's start as an index among its runs (`e` and `q_fold` in fold
/// runs, `t` and `q_inner` in image runs, `q_outer` and `q_open` in rows'
/// quotients, `c1` in chunks, `q1`, `c2` and `q2` in their own runs), the
/// binary segments in chunks, `len`, and the rows' numbering.
#[derive(Clone, Debug)]
pub struct Starts<V> {
    pub totals: Running<V>,
    pub matrix: OpenMatrix<V>,
    pub e: V,
    pub t: V,
    pub q_fold: V,
    pub q_inner: V,
    pub q_outer: V,
    pub q_open: V,
    pub c1: V,
    pub q1: V,
    pub c2: V,
    pub q2: V,
    /// `c1` and `c2` as `(start, end)` in chunks, for `κ̃`.
    pub binary: [(V, V); 2],
    pub len: V,
    /// The first opening row, the first first-map row, the first second-map
    /// row, the rows and the scalar row.
    pub opening_rows: V,
    pub first_map: V,
    pub second_map: V,
    pub rows: V,
    pub last: V,
}

impl<V: Copy> Starts<V> {
    /// The starts of the root of `totals` under `root`, any supported
    /// kind's root level (they share every field read here).
    pub fn of<B: Builder<V = V>>(
        b: &mut B,
        totals: &Running<V>,
        root: &Level,
        class: Class,
    ) -> Starts<V> {
        assert!(
            root.compress && root.method == Method::Pack,
            "a root packs and compresses"
        );
        let places = root.places();
        let (fold, image, row) = (root.d_op() * places, root.d_a * places, D_C * places);
        let tot = *totals;
        let matrix = open_matrix(b, tot.first, root, class);
        let seg = |b: &mut B, at: V, len: V, run: usize| -> (V, V) {
            let (q, start) = align(b, at, run, class);
            let end = b.add(start, len);
            (q, end)
        };
        let len = times(b, tot.first, fold);
        let (e, at) = seg(b, tot.z, len, fold);
        let len = times(b, tot.t, image);
        let (t, at) = seg(b, at, len, image);
        let len = times(b, tot.groups, fold);
        let (q_fold, at) = seg(b, at, len, fold);
        let len = times(b, tot.q_inner, image);
        let (q_inner, at) = seg(b, at, len, image);
        let len = times(b, tot.outer, row);
        let (q_outer, at) = seg(b, at, len, row);
        let on = b.mul(matrix.slices, matrix.rank);
        let len = times(b, on, row);
        let (q_open, at) = seg(b, at, len, row);
        // Compression: every image row's chain, then every chain's maps.
        let so = b.add(tot.slices, matrix.slices);
        let image_rows = b.add(tot.outer, on);
        let len = times(b, image_rows, D_C * Q_BITS);
        let (c1, at) = seg(b, at, len, CHUNK);
        let len = times(b, so, D_F1 * places);
        let (q1, at) = seg(b, at, len, D_F1 * places);
        let len = times(b, so, D_F1 * Q_BITS);
        let (c2, at) = seg(b, at, len, D_F1 * Q_BITS);
        let len = times(b, so, D_F2 * places);
        let (q2, len) = seg(b, at, len, D_F2 * places);
        let c1_end = {
            let n = times(b, image_rows, D_C * Q_BITS / CHUNK);
            b.add(c1, n)
        };
        let per = D_F1 * Q_BITS / CHUNK;
        let c2_start = times(b, c2, per);
        let c2_end = {
            let n = times(b, so, per);
            b.add(c2_start, n)
        };
        let opening_rows = b.add(tot.rows, tot.outer);
        let first_map = b.add(opening_rows, on);
        let second_map = b.add(first_map, so);
        let maps = times(b, so, 2);
        let last = b.add(first_map, maps);
        let rows = plus(b, last, 1);
        Starts {
            totals: tot,
            matrix,
            e,
            t,
            q_fold,
            q_inner,
            q_outer,
            q_open,
            c1,
            q1,
            c2,
            q2,
            binary: [(c1, c1_end), (c2_start, c2_end)],
            len,
            opening_rows,
            first_map,
            second_map,
            rows,
            last,
        }
    }
}

// -- the terms -------------------------------------------------------------------

/// What a group's terms read beyond its place: its blocks' challenges at
/// `α` and at `α^stride`, its claims at its point, its outer slices'
/// payloads (each a chain's second map, `D_F2` lanes) and the root's `B`
/// profile.
pub struct GroupIn<'a, V> {
    pub chal: &'a [(V, V)],
    pub open: &'a Open<V>,
    pub slices: &'a [Vec<V>],
    pub profile: &'a [V],
}

/// The native tags a group's or a slice's uses carry: its group, its first
/// outer slice and its first chain. Bookkeeping, never an op.
#[derive(Clone, Copy, Debug, Default)]
pub struct Tags {
    pub group: usize,
    pub slice: usize,
    pub chain: usize,
}

/// A root's public inputs at `r₂` and the tables its terms read, built once
/// a call: `α`, `r₂` padded with zeros to `μ_max`, `ρ`, the rows' tables of
/// `τ₁` padded to `ρ_max`, and the tables of `r₂`'s high parts by where they
/// start.
pub struct Gen<V, Bl> {
    pub root: Level,
    alpha: V,
    r2: Vec<V>,
    rho: Vec<V>,
    tau: RunTables<V, Bl>,
    highs: BTreeMap<usize, RunTables<V, Bl>>,
    delta: usize,
    places: usize,
    lp: usize,
    bp: Vec<Fp>,
    g_alpha: V,
    dig: V,
    a64: V,
    class: Class,
}

/// The digits a table of `n` coordinates takes: one spare, at least two.
fn digits_for(n: usize) -> usize {
    (n.div_ceil(DIGIT_BITS) + 1).max(2)
}

impl<V: Copy, Bl> Gen<V, Bl> {
    /// The tables of a root under `root` (any supported kind's root level)
    /// at `α`, `r₂` and `τ₁` padded to `mu_max` and `rho_max`, and `ρ`; its
    /// digit places up to `fold_digits`, the table's longest.
    #[allow(clippy::too_many_arguments)]
    pub fn new<B: Builder<V = V, Block = Bl>>(
        b: &mut B,
        root: &Level,
        mu_max: usize,
        rho_max: usize,
        fold_digits: usize,
        alpha: V,
        r2: &[V],
        tau1: &[V],
        rho: &[V],
    ) -> Gen<V, Bl> {
        assert!(
            r2.len() <= mu_max && tau1.len() <= rho_max,
            "padded to the table's longest"
        );
        let zero = b.zero();
        let mut r2 = r2.to_vec();
        r2.resize(mu_max, zero);
        let mut tau1 = tau1.to_vec();
        tau1.resize(rho_max, zero);
        let tau = RunTables::new(b, &tau1, digits_for(rho_max));
        let (delta, places) = (root.open_digits, root.places());
        let lp = log2(places);
        let bp = base_powers(root.log_b, delta.max(fold_digits).max(2));
        let g_alpha = geometric(b, &r2[..CH], alpha);
        let dig = digit_places(b, &r2[CH..CH + lp], &bp, delta);
        let a64 = pow(b, alpha, CHUNK as u64);
        Gen {
            root: root.clone(),
            alpha,
            r2,
            rho: rho.to_vec(),
            tau,
            highs: BTreeMap::new(),
            delta,
            places,
            lp,
            bp,
            g_alpha,
            dig,
            a64,
            class: OFFSET,
        }
    }

    fn tables<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, j: usize) {
        if !self.highs.contains_key(&j) {
            let r = self.r2[j..].to_vec();
            let t = RunTables::new(b, &r, digits_for(r.len()));
            self.highs.insert(j, t);
        }
    }

    /// `eq(r₂_{≥j}, x + u)` for `u < n`: a joined run from the data `x`.
    fn weights<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        j: usize,
        x: V,
        n: usize,
    ) -> Vec<V> {
        if n == 0 {
            return Vec::new();
        }
        self.tables(b, j);
        let jn = Joined::over(b, &self.highs[&j], x, n, self.class);
        (0..n).map(|u| jn.weight(b, u, self.class)).collect()
    }

    /// `eq(r₂_{≥j}, x)` at one data index.
    fn at<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, j: usize, x: V) -> V {
        self.tables(b, j);
        self.highs[&j].at(b, x, self.class)
    }

    /// Row `i`'s weight `eq(τ₁, i)`, `i` data.
    fn row<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, i: V) -> V {
        self.tau.at(b, i, self.class)
    }

    /// Rows `from … from + n − 1`'s weights, `from` data.
    fn rows<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, from: V, n: usize) -> Vec<V> {
        if n == 0 {
            return Vec::new();
        }
        let jn = Joined::over(b, &self.tau, from, n, self.class);
        (0..n).map(|u| jn.weight(b, u, self.class)).collect()
    }

    /// `α^d + 1`, a quotient's lifting factor.
    fn wrap<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, d: usize) -> V {
        let x = pow(b, self.alpha, d as u64);
        let one = b.one();
        b.add(x, one)
    }

    /// `Σ_ℓ α^ℓ·eq(ρ, ℓ)·Σ_k α^k·eq(r₂, k)` over a chunk.
    fn chunk<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B) -> V {
        let c1 = geometric(b, &self.rho[..CH], self.alpha);
        let c2 = geometric(b, &self.r2[..CH], self.alpha);
        b.mul(c1, c2)
    }

    /// A chain's maps' quotients of `R_d` (`local`'s chain quotients): from
    /// segment start `seg`, chains `chain … chain + n − 1` under `rows`.
    fn chain_quotients<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        d: usize,
        seg: V,
        chain: V,
        rows: &[V],
    ) -> V {
        let (lp, delta) = (self.lp, self.delta);
        let ld = log2(d);
        let g = geometric(b, &self.r2[..ld], self.alpha);
        let bp = self.bp.clone();
        let dg = digit_places(b, &self.r2[ld..ld + lp], &bp, delta);
        let x = b.add(seg, chain);
        let w = self.weights(b, ld + lp, x, rows.len());
        let mut at = b.zero();
        for (&r, &wc) in rows.iter().zip(&w) {
            at = b.muladd(r, wc, at);
        }
        let wrap = self.wrap(b, d);
        product(b, &[g, dg, wrap, at])
    }

    /// `F₁`'s factor and the carry's two buckets of `c1`'s offset, aligned
    /// only at a chunk, and the offset's high part in rows' runs.
    fn f1_parts<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        st: &Starts<V>,
    ) -> (V, [V; 2], V) {
        let (l1, lr) = (log2(D_F1), log2(D_C * Q_BITS));
        let f1a = geometric(b, &self.rho[..l1], self.alpha);
        let f1b = geometric(b, &self.r2[..l1], self.alpha);
        let f1 = b.mul(f1a, f1b);
        // `c1` in chunks is `q`: its offset in `D_F1` units is `2q`, whose
        // low `lr − l1 = 7` bits are `2·(q mod 64)` and high part `⌊q/64⌋`.
        let (d, highs) = digits(b, st.c1, 2, self.class);
        let low = bits6(b, d[0], self.class);
        let mut obits = vec![b.zero()];
        obits.extend(low);
        let carry = shifted_data(b, &self.rho[l1..lr], &self.r2[l1..lr], &obits);
        (f1, carry, highs[0])
    }

    /// `F₂`'s factor.
    fn f2<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B) -> V {
        let (l2, lc) = (log2(D_F2), log2(D_F1 * Q_BITS));
        let a = geometric(b, &self.rho[..l2], self.alpha);
        let c = geometric(b, &self.r2[..l2], self.alpha);
        let e = eq_eval(b, &self.rho[l2..lc], &self.r2[l2..lc]);
        let z = eq_at(b, &self.rho[lc..], 0);
        product(b, &[a, c, e, z])
    }

    /// The fold row's challenge side's fixed factor and its quotient's
    /// lifting factor at a packing level: the carrier's halves under `α^64`
    /// and `β`.
    fn block<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B) -> (V, V) {
        let (lp, l) = (self.lp, self.root.clone());
        let halves = l.family.dim / CHUNK;
        let at = CH + lp + log2(halves);
        let geo = geometric(b, &self.r2[CH + lp..at], self.a64);
        let (b0, b1) = (b.one(), b.constant(IOTA));
        let beta = bit(b, self.r2[at], b0, b1);
        let v = product(b, &[self.g_alpha, self.dig, geo, beta]);
        (v, self.wrap(b, l.family.dim))
    }

    /// `GROUP(κ)`'s terms at its place `at` in the root of `st`: its part of
    /// `m_local(r₂)` run family by run family — its fold and inner rows, its
    /// claims' part of the scalar row, its outer rows' quotients and its
    /// chains' recomposition, gadget sides and quotients — its part of the
    /// fused claim's target, and its uses of `ω̃(ρ)`: `A`, each outer slice's
    /// `B`, each chain's `F₁` and `F₂`.
    pub fn group<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        k: &KindAt,
        st: &Starts<V>,
        at: &Placed<V>,
        inp: &GroupIn<V>,
        tags: Tags,
    ) -> (Runs<V>, V, Uses<V>) {
        let gl = k.level.clone();
        let l = self.root.clone();
        let (lp, places, delta) = (self.lp, self.places, self.delta);
        let Open::Pack {
            r_pack,
            r_tail,
            r_pos,
            r_blk,
            claims,
        } = inp.open
        else {
            panic!("a root group packs");
        };
        let (nb, n_a, n_b, ns) = (k.blocks, gl.n_a, gl.n_b, k.slices.len());
        assert_eq!(inp.chal.len(), nb, "a challenge a block");
        assert_eq!(inp.slices.len(), ns, "a payload an outer slice");
        let mut runs: Runs<V> = Vec::new();
        let mut uses: Uses<V> = Vec::new();

        // The rows: its fold row, its inner rows, its outer slices' rows and
        // its chains' maps' rows.
        let w_fold = self.row(b, at.rows);
        let inner = plus(b, at.rows, 1);
        let w_inner = self.rows(b, inner, n_a);
        let outer = b.add(st.totals.rows, at.outer);
        let w_outer = self.rows(b, outer, k.outer());
        let fm = b.add(st.first_map, at.slices);
        let w_fm = self.rows(b, fm, ns);
        let sm = b.add(st.second_map, at.slices);
        let w_sm = self.rows(b, sm, ns);
        let last = self.row(b, st.last);

        // The fold row's challenge side, a block's partials a run, and its
        // quotient.
        let fold = l.d_op() * places;
        let j_e = log2(fold);
        let e_x = b.add(st.e, at.first);
        let we = self.weights(b, j_e, e_x, nb);
        let (block, wrap_fold) = self.block(b);
        let mut e = b.zero();
        for (c, &w) in inp.chal.iter().zip(&we) {
            e = b.muladd(c.0, w, e);
        }
        let v = product(b, &[block, w_fold, e]);
        runs.push((Run::Partials, v));
        let qf_x = b.add(st.q_fold, at.group);
        let qf = self.at(b, j_e, qf_x);
        let v = product(b, &[block, wrap_fold, w_fold, qf]);
        runs.push((Run::FoldQuotient, neg(b, v)));

        // The fold row's response side: its digit planes, each a run under
        // `b⋆^u`, its vector its own point.
        let j = log2(k.plane);
        let ls = log2(l.stride());
        let e1 = eq_eval(b, r_pack, &self.r2[..ls]);
        let g1 = geometric(b, &self.r2[ls..CH], self.alpha);
        let ring_at = CH + log2(l.d_a / CHUNK);
        let src_at = ring_at + log2(gl.src_digits);
        let x = pow(b, self.alpha, (CHUNK / l.stride()) as u64);
        let ring = geometric(b, &self.r2[CH..ring_at], x);
        let src_base = Fp2::from(Fp::from_u64(1 << gl.src_log));
        let src = geometric_at(b, &self.r2[ring_at..src_at], src_base);
        let pos = eq_eval(b, r_pos, &self.r2[src_at..j]);
        let v = product(b, &[e1, g1, ring, src, pos]);
        let wz = self.weights(b, j, at.z, gl.fold_digits);
        let bp = base_powers(l.log_b, delta.max(gl.fold_digits).max(2));
        let mut planes = b.zero();
        for (u, &w) in wz.iter().enumerate() {
            let c = konst(b, bp[u]);
            planes = b.muladd(c, w, planes);
        }
        let x = product(b, &[w_fold, v, planes]);
        runs.push((Run::Response, neg(b, x)));

        // The inner rows' challenge side, a block's image under one row a
        // run, and their quotients.
        let image = l.d_a * places;
        let j_t = log2(image);
        let geo = geometric(b, &self.r2[CH + lp..j_t], self.a64);
        let inner_f = product(b, &[self.g_alpha, self.dig, geo]);
        let t_x = b.add(st.t, at.t);
        let wt = self.weights(b, j_t, t_x, nb * n_a);
        let mut t = b.zero();
        for (i, &w) in wt.iter().enumerate() {
            let c = b.mul(w_inner[i % n_a], inp.chal[i / n_a].1);
            t = b.muladd(c, w, t);
        }
        let v = b.mul(inner_f, t);
        runs.push((Run::Images, v));
        let qi_x = b.add(st.q_inner, at.q_inner);
        let wq = self.weights(b, j_t, qi_x, n_a);
        let mut q = b.zero();
        for (&r, &w) in w_inner.iter().zip(&wq) {
            q = b.muladd(r, w, q);
        }
        let wrap = self.wrap(b, l.d_a);
        let v = product(b, &[inner_f, wrap, q]);
        runs.push((Run::InnerQuotients, neg(b, v)));

        // The scalar row's part: each claim's blocks' partials at the
        // group's point, under its weight.
        let at_ = CH + lp;
        let top = r_tail[CH];
        let e1 = eq_eval(b, &r_tail[..CH], &self.r2[..CH]);
        let nt = one_minus(b, top);
        let b1 = bit(b, self.r2[at_], nt, top);
        let (beta0, beta1) = (b.one(), b.constant(IOTA));
        let b2 = bit(b, self.r2[at_ + 1], beta0, beta1);
        let v = product(b, &[e1, self.dig, b1, b2]);
        let eq_blk = eq_table(b, r_blk);
        let per = nb / claims.len();
        let mut sum = b.zero();
        for (c, &(weight, _)) in claims.iter().enumerate() {
            let mut s = b.zero();
            for lb in 0..per {
                s = b.muladd(eq_blk[lb], we[c * per + lb], s);
            }
            sum = b.muladd(weight, s, sum);
        }
        let x = product(b, &[last, v, sum]);
        runs.push((Run::Scalar, x));

        // Its outer rows' quotients, a row's `64·δ̂` entries.
        let row_len = D_C * places;
        let qo_x = b.add(st.q_outer, at.outer);
        let wqo = self.weights(b, log2(row_len), qo_x, k.outer());
        let mut q = b.zero();
        for (&r, &w) in w_outer.iter().zip(&wqo) {
            q = b.muladd(r, w, q);
        }
        let wrap_c = self.wrap(b, D_C);
        let v = product(b, &[self.g_alpha, self.dig, wrap_c, q]);
        runs.push((Run::ImageQuotients, neg(b, v)));

        // Its chains: digit `i` of image row `r`'s coefficients is chunk
        // `r + n_B·i` of its chain's, under `−2^i`.
        let c1_x = {
            let k64 = b.base(Q_BITS as u64);
            b.muladd(at.outer, k64, st.c1)
        };
        let wc = self.weights(b, CH, c1_x, k.outer() * Q_BITS);
        let mut s = b.zero();
        for i in 0..ns {
            for x in 0..n_b * Q_BITS {
                let two = konst(b, Fp::from_u64(1 << (x / n_b)));
                let c = b.mul(w_outer[i * n_b + x % n_b], two);
                s = b.muladd(c, wc[i * n_b * Q_BITS + x], s);
            }
        }
        let v = b.mul(self.g_alpha, s);
        runs.push((Run::Recomposed, neg(b, v)));

        // The first maps' gadget sides, and `F₂`'s second binary digits.
        let gadget = D_F1 * Q_BITS;
        let (lf, jg) = (log2(D_F1), log2(gadget));
        let g1 = geometric(b, &self.r2[..lf], self.alpha);
        let g2 = geometric_at(b, &self.r2[lf..jg], Fp2::from(Fp::from_u64(2)));
        let c2_x = b.add(st.c2, at.slices);
        let wg = self.weights(b, jg, c2_x, ns);
        let mut s = b.zero();
        for (&r, &w) in w_fm.iter().zip(&wg) {
            s = b.muladd(r, w, s);
        }
        let v = product(b, &[g1, g2, s]);
        runs.push((Run::Gadgets, neg(b, v)));

        // Its chains' first-map and second-map quotients.
        let q1 = self.chain_quotients(b, D_F1, st.q1, at.slices, &w_fm);
        let q2 = self.chain_quotients(b, D_F2, st.q2, at.slices, &w_sm);
        let q = b.add(q1, q2);
        runs.push((Run::ChainQuotients, neg(b, q)));

        // The fused claim's target: its claims' part of the scalar row's and
        // its chains' payloads under their second maps' rows.
        let mut target = b.zero();
        for &(weight, value) in claims.iter() {
            let x = b.mul(weight, value);
            target = b.muladd(last, x, target);
        }
        for (payload, &w) in inp.slices.iter().zip(&w_sm) {
            let h = horner(b, payload, self.alpha);
            target = b.muladd(w, h, target);
        }

        // `A`: coefficient `(a·m_A + x)·d_A + ℓ` of the view under `α^ℓ`
        // against entry `(u·m_A + x)·d_A + k` of plane `u` under `−b⋆^u·α^k`.
        let la = log2(l.d_a);
        let ga1 = geometric(b, &self.rho[..la], self.alpha);
        let ga2 = geometric(b, &self.r2[..la], self.alpha);
        let mut rws = b.zero();
        for (a, &w) in w_inner.iter().enumerate() {
            let e = eq_at(b, &self.rho[j..], a);
            rws = b.muladd(w, e, rws);
        }
        let elements = eq_eval(b, &self.rho[la..j], &self.r2[la..j]);
        let v = product(b, &[ga1, ga2, elements, rws, planes]);
        uses.push((Use::A(tags.group), neg(b, v)));

        // `B`: an image is `s_A` runs of `δ`, read a block of its slice at a
        // time from the root's profile, each slice its own rows.
        let chunk = self.chunk(b);
        let row_w = b_row(&l, &gl);
        for (i, &(first, blocks)) in k.slices.iter().enumerate() {
            let rws = &w_outer[i * n_b..(i + 1) * n_b];
            let mut s = b.zero();
            for kk in 0..blocks * n_a {
                let mut acc = b.zero();
                for (r, &w) in rws.iter().enumerate() {
                    acc = b.muladd(w, inp.profile[r * row_w + kk], acc);
                }
                s = b.muladd(acc, wt[first * n_a + kk], s);
            }
            let v = b.mul(chunk, s);
            uses.push((Use::B(tags.slice + i), v));
        }

        // `F₁` and `F₂`, a chain each.
        let (f1, carry, c_hi) = self.f1_parts(b, st);
        let lr = log2(D_C * Q_BITS);
        let f_x = b.add(c_hi, at.outer);
        let wf = self.weights(b, lr, f_x, k.outer() + 1);
        let f2 = self.f2(b);
        for i in 0..ns {
            let mut s = b.zero();
            for kk in 0..n_b {
                let u = i * n_b + kk;
                let h0 = b.mul(carry[0], wf[u]);
                let w = b.muladd(carry[1], wf[u + 1], h0);
                let e = eq_at(b, &self.rho[lr..], kk);
                s = b.muladd(e, w, s);
            }
            let v = product(b, &[w_fm[i], f1, s]);
            uses.push((Use::F1(tags.chain + i), v));
            let v = product(b, &[w_sm[i], f2, wg[i]]);
            uses.push((Use::F2(tags.chain + i), v));
        }
        (runs, target, uses)
    }

    /// The opening matrix's rank as masks: `[n_D > r]` for `r` below the
    /// table's largest rank, from the width's steps.
    fn rank_masks<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B, st: &Starts<V>) -> Vec<V> {
        let (first, steps) = rank_steps(&self.root);
        let mut out: Vec<V> = (0..first).map(|_| b.one()).collect();
        for (t, step) in steps {
            let m = ge(b, st.matrix.width, t, 16, self.class);
            out.extend(core::iter::repeat_n(m, step));
        }
        out
    }

    /// The `D` view's run profile `F_D(j)`, `j` below the table's largest
    /// rank times `OPEN_SLICE`: row `r`'s block `k` of a view `w` wide is
    /// `F_D(r·w + k)`. Once a root.
    pub fn profile_d<B: Builder<V = V, Block = Bl>>(&mut self, b: &mut B) -> Vec<V> {
        let l = self.root.clone();
        let (delta, places, lp) = (self.delta, self.places, self.lp);
        let n_max = rank_steps(&l).1.iter().map(|s| s.1).sum::<usize>() + rank_steps(&l).0;
        let fold = l.d_op() * places;
        let mut runs = DigitRuns::new(b, &self.rho, &self.r2, delta, places);
        let ys = eq_table(b, &self.r2[CH + lp..log2(fold)]);
        let c_w = l.d_op() * l.open_digits / D_C;
        runs.profile(b, 1, n_max * OPEN_SLICE * c_w, &ys)
            .pop()
            .expect("a profile of one row")
    }

    /// `OPENSLICE`'s terms for opening slice `i` (data) of the root of
    /// `st`: its opening rows' quotients, its chain's recomposition, gadget
    /// side and quotients, its payload's target, and its `D`, `F₁` and `F₂`
    /// uses; `fd` the root's `D` profile ([`Gen::profile_d`]).
    pub fn opening_slice<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        st: &Starts<V>,
        i: V,
        payload: &[V],
        fd: &[V],
        tags: Tags,
    ) -> (Runs<V>, V, Uses<V>) {
        let l = self.root.clone();
        let (lp, places) = (self.lp, self.places);
        let class = self.class;
        let m = st.matrix;
        let masks = self.rank_masks(b, st);
        let n_max = masks.len();
        let mut runs: Runs<V> = Vec::new();
        let mut uses: Uses<V> = Vec::new();

        // Its rows, `n_D` of them, the rest masked; its chain's maps' rows.
        let ind = b.mul(i, m.rank);
        let from = b.add(st.opening_rows, ind);
        let w_open: Vec<V> = self
            .rows(b, from, n_max)
            .into_iter()
            .zip(&masks)
            .map(|(w, &mk)| b.mul(w, mk))
            .collect();
        let ch = b.add(st.totals.slices, i);
        let fm = b.add(st.first_map, ch);
        let w_fm = self.row(b, fm);
        let sm = b.add(st.second_map, ch);
        let w_sm = self.row(b, sm);

        // Its rows' quotients.
        let row_len = D_C * places;
        let qp_x = b.add(st.q_open, ind);
        let wqp = self.weights(b, log2(row_len), qp_x, n_max);
        let mut q = b.zero();
        for (&r, &w) in w_open.iter().zip(&wqp) {
            q = b.muladd(r, w, q);
        }
        let wrap_c = self.wrap(b, D_C);
        let v = product(b, &[self.g_alpha, self.dig, wrap_c, q]);
        runs.push((Run::ImageQuotients, neg(b, v)));

        // Its chain at rank `n_D`: the recomposition of each rank the table
        // reaches, under `[n_D = ρ′]`.
        let before = b.add(st.totals.outer, ind);
        let c1_x = {
            let k64 = b.base(Q_BITS as u64);
            b.muladd(before, k64, st.c1)
        };
        let wc = self.weights(b, CH, c1_x, n_max * Q_BITS);
        let (first, steps) = rank_steps(&l);
        let mut ranks = vec![first];
        for (_, step) in &steps {
            ranks.push(ranks.last().expect("a rank") + step);
        }
        let mut s = b.zero();
        for &rank in &ranks {
            let lo = masks[rank - 1];
            let is = match masks.get(rank) {
                Some(&hi) => b.sub(lo, hi),
                None => lo,
            };
            let mut part = b.zero();
            for x in 0..rank * Q_BITS {
                let two = konst(b, Fp::from_u64(1 << (x / rank)));
                let c = b.mul(w_open[x % rank], two);
                part = b.muladd(c, wc[x], part);
            }
            s = b.muladd(is, part, s);
        }
        let v = b.mul(self.g_alpha, s);
        runs.push((Run::Recomposed, neg(b, v)));

        // Its gadget side, its maps' quotients.
        let gadget = D_F1 * Q_BITS;
        let (lf, jg) = (log2(D_F1), log2(gadget));
        let g1 = geometric(b, &self.r2[..lf], self.alpha);
        let g2 = geometric_at(b, &self.r2[lf..jg], Fp2::from(Fp::from_u64(2)));
        let c2_x = b.add(st.c2, ch);
        let wg = self.at(b, jg, c2_x);
        let v = product(b, &[g1, g2, w_fm, wg]);
        runs.push((Run::Gadgets, neg(b, v)));
        let q1 = self.chain_quotients(b, D_F1, st.q1, ch, &[w_fm]);
        let q2 = self.chain_quotients(b, D_F2, st.q2, ch, &[w_sm]);
        let q = b.add(q1, q2);
        runs.push((Run::ChainQuotients, neg(b, q)));

        // Its payload's target.
        let h = horner(b, payload, self.alpha);
        let target = b.mul(w_sm, h);

        // `D`: a block's partials are `s_op` runs of `δ`, row `r`'s block
        // `k` the profile's `r·w + k`, the slice's blocks from `w·i`.
        let total = st.totals.first;
        let blocks = slice_blocks(b, &m, total, i, class);
        let fold = l.d_op() * places;
        let wi = b.mul(m.width, i);
        let e_x = b.add(st.e, wi);
        let we = self.weights(b, log2(fold), e_x, OPEN_SLICE);
        let block = b.block(fd);
        let chunk = self.chunk(b);
        let mut s = b.zero();
        for (kk, &w) in we.iter().enumerate() {
            let mut acc = b.zero();
            for (r, &wr) in w_open.iter().enumerate() {
                let kr = b.base(r as u64);
                let kk_ = b.base(kk as u64);
                let idx = b.muladd(m.width, kr, kk_);
                let y = b.read(&block, idx, class);
                acc = b.muladd(wr, y, acc);
            }
            let inside = ge(b, blocks, kk as u64 + 1, 16, class);
            let ww = b.mul(inside, w);
            s = b.muladd(acc, ww, s);
        }
        let v = b.mul(chunk, s);
        uses.push((Use::D(tags.slice), v));

        // `F₁` and `F₂`.
        let (f1, carry, c_hi) = self.f1_parts(b, st);
        let lr = log2(D_C * Q_BITS);
        let f_x = b.add(c_hi, before);
        let wf = self.weights(b, lr, f_x, n_max + 1);
        let mut s = b.zero();
        for (kk, &mk) in masks.iter().enumerate() {
            let h0 = b.mul(carry[0], wf[kk]);
            let w = b.muladd(carry[1], wf[kk + 1], h0);
            let e = eq_at(b, &self.rho[lr..], kk);
            let em = b.mul(e, mk);
            s = b.muladd(em, w, s);
        }
        let v = product(b, &[w_fm, f1, s]);
        uses.push((Use::F1(tags.chain), v));
        let f2 = self.f2(b);
        let v = product(b, &[w_sm, f2, wg]);
        uses.push((Use::F2(tags.chain), v));
        let _ = lp;
        (runs, target, uses)
    }

    /// `κ̃(r₂) = γ·eq(r_virt, r₂) + ζ_bin·eq_Ibin(r_virt, r₂)`
    /// (`contract::kappa`), the binary segments' chunks at data bounds:
    /// `Σ_{c<n}` of a data `n` over `n`'s bits, `r_virt` and `r₂` padded
    /// with zeros past `μ`.
    pub fn kappa<B: Builder<V = V, Block = Bl>>(
        &mut self,
        b: &mut B,
        st: &Starts<V>,
        r_virt: &[V],
        gamma: V,
        zeta: V,
    ) -> V {
        let zero = b.zero();
        let mut rv = r_virt.to_vec();
        rv.resize(self.r2.len(), zero);
        let all = eq_eval(b, &rv, &self.r2);
        let g = b.mul(gamma, all);
        let low = eq_eval(b, &rv[..CH], &self.r2[..CH]);
        // A chunk index's bits: enough digits for every chunk below `2^μ_max`.
        let kd = digits_for(self.r2.len() - CH);
        let nbits = DIGIT_BITS * kd;
        let f: Vec<[V; 2]> = (0..nbits)
            .map(|j| {
                let x = rv.get(CH + j).copied().unwrap_or(zero);
                let y = self.r2.get(CH + j).copied().unwrap_or(zero);
                let (nx, ny) = (one_minus(b, x), one_minus(b, y));
                [b.mul(nx, ny), b.mul(x, y)]
            })
            .collect();
        let mut free = vec![b.one()];
        for fj in &f {
            let last = *free.last().expect("one entry");
            let s = b.add(fj[0], fj[1]);
            free.push(b.mul(last, s));
        }
        let class = self.class;
        let below = |b: &mut B, n: V| -> V {
            let (d, _) = digits(b, n, kd, class);
            let bits: Vec<V> = d.iter().flat_map(|&x| bits6(b, x, class)).collect();
            let (mut sum, mut above) = (b.zero(), b.one());
            for j in (0..nbits).rev() {
                let t = b.mul(above, f[j][0]);
                let tf = b.mul(t, free[j]);
                sum = b.muladd(bits[j], tf, sum);
                let dlt = b.sub(f[j][1], f[j][0]);
                let fac = b.muladd(bits[j], dlt, f[j][0]);
                above = b.mul(above, fac);
            }
            sum
        };
        let mut bin = b.zero();
        for &(start, end) in &st.binary {
            let hi = below(b, end);
            let lo = below(b, start);
            let d = b.sub(hi, lo);
            bin = b.add(bin, d);
        }
        let zb = product(b, &[zeta, bin, low]);
        b.add(g, zb)
    }
}

/// The six bits of `d`, low first, `d` held below 64: each `SPLIT` at 16 of
/// `2^15·x` halves it, the bit the rest, and the last high part is 0.
pub fn bits6<B: Builder>(b: &mut B, d: B::V, class: Class) -> [B::V; 6] {
    let half = b.base(1 << 15);
    let minus2 = b.constant(Fp2::from(-Fp::from_u64(2)));
    let mut xi = d;
    let mut out = [d; 6];
    for o in out.iter_mut() {
        let s = b.mul(xi, half);
        let next = b.split(s, 16, class);
        *o = b.muladd(next, minus2, xi);
        xi = next;
    }
    b.assert_zero(xi, class);
    out
}

/// `Σ_{v<2^n} eq(x, v)·eq(y, (o + v) mod 2^n)` split by the carry, `o`'s
/// bits data (`setup::weight`'s `shifted`): each bit's step taken both ways
/// and the two kept by the bit.
pub fn shifted_data<B: Builder>(b: &mut B, x: &[B::V], y: &[B::V], obits: &[B::V]) -> [B::V; 2] {
    assert!(
        x.len() == y.len() && obits.len() == x.len(),
        "a bit a coordinate"
    );
    let mut state = [b.one(), b.zero()];
    for t in 0..x.len() {
        let z = b.zero();
        let mut nx = [[z, z], [z, z]];
        for (ot, n) in nx.iter_mut().enumerate() {
            for (carry, &w) in state.iter().enumerate() {
                for v in 0..2 {
                    let s = ot + v + carry;
                    let bx = side(b, x[t], v);
                    let by = side(b, y[t], s & 1);
                    let p = b.mul(bx, by);
                    n[s >> 1] = b.muladd(w, p, n[s >> 1]);
                }
            }
        }
        for c in 0..2 {
            let d = b.sub(nx[1][c], nx[0][c]);
            state[c] = b.muladd(obits[t], d, nx[0][c]);
        }
    }
    state
}
