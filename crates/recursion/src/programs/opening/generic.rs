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
        kappa_at(b, &self.r2, st, r_virt, gamma, zeta, self.class)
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

// -- the programs ------------------------------------------------------------------

use constants::recursion::seal;
use constants::transcript_tags as tags;
use pcs_verify::params::SETUP_VARS;
use transcript::RATE;

use super::arith::{affine, replay};
use super::{
    absorb_rounds, challenges, close, payload, range, Claim, Passed, Plan, Read, Successor,
    COMMITMENT_TAGS, NONCE, REFUSES, SCAN, SUCCESSOR_AT,
};
use crate::builder::{Lane, Saved};
use crate::programs::frame::{seal_lanes, Cursor, Digest, ORDER};

/// The root between `ROOT(μ)` and `ROOT_END(μ)` (`docs/spec/recursion.md`
/// §5.1): what `ROOT` drew and read, `r₂` padded to the table's `μ_max` and
/// `τ₁` to its `ρ_max`; the sums the groups and slices add to; the running
/// offsets, `ζ`'s running power and the next opening slice; the starts; and
/// the two payload chains `ROOT_END` holds equal, `OPENINGS`' and the slices'.
#[derive(Clone, Debug)]
pub struct GPending<V> {
    pub alpha: V,
    pub r2: Vec<V>,
    pub tau1: Vec<V>,
    pub zeta: V,
    pub root: V,
    pub nonce: V,
    pub claim: Claim<V>,
    pub scan: V,
    pub fused: [V; 2],
    pub target: V,
    pub kappa: V,
    pub value: V,
    pub sigma: V,
    pub local: V,
    pub omega: V,
    /// The successor in one slot of `2·WIDTH` lanes whatever `μ`: the chain
    /// then zeros, or the terminal's two states; only `ROOT_END(μ)`, of a
    /// successor size, reads it back ([`GPending::successor`]).
    pub succ: [V; 2 * WIDTH],
    pub running: Running<V>,
    pub zeta_pow: V,
    pub slice: V,
    pub starts: Starts<V>,
    pub opens: Digest<V>,
    pub slices: Digest<V>,
}

/// A payload list's next link, `seal(LIST, χ ++ lanes)`: `OPENINGS` extends
/// one with each opening payload it absorbs and `OPENSLICE` another with
/// the payload it reads.
pub fn list_link<B: Builder>(b: &mut B, chi: &Digest<B::V>, lanes: &[B::V]) -> Digest<B::V> {
    let mut all: Vec<Lane<B::V>> = chi.iter().map(|&x| Lane::Base(x)).collect();
    all.extend(lanes.iter().map(|&x| Lane::Base(x)));
    seal_lanes(b, seal::LIST, &all)
}

/// `OPENINGS`: `n` opening payloads of `len` lanes at the cursor, each
/// absorbed into the batch transcript `sp` as `pcs_verify::verify` absorbs
/// it and linked into `chi`.
pub fn openings<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    chi: Digest<B::V>,
    n: usize,
    len: usize,
) -> Digest<B::V> {
    let mut chi = chi;
    for _ in 0..n {
        let lanes = payload(b, sp, cur, len);
        chi = list_link(b, &chi, &lanes);
    }
    chi
}

/// Blocks `first + i`'s challenges, `i < n`, `first` data: `c(α)` and
/// `c(α^stride)` at coordinates the program computes, `RX_CHAL`'s data mode.
pub fn block_challenges_at<B: Builder>(
    b: &mut B,
    l: &Level,
    alpha: B::V,
    root: B::V,
    nonce: B::V,
    first: B::V,
    n: usize,
) -> Vec<(B::V, B::V)> {
    let at_alpha = b.chal_powers(l.family, alpha);
    let x = pow(b, alpha, l.stride() as u64);
    let ladder = b.chal_powers(l.family, x);
    (0..n)
        .map(|i| {
            let ci = plus(b, first, i);
            let c = b.chal_eval_at(root, nonce, ci, &at_alpha, REFUSES);
            let ch = b.chal_eval_at(root, nonce, ci, &ladder, REFUSES);
            (c, ch)
        })
        .collect()
}

/// `τ₁`'s coordinate `j` drawn under the bit `on`: the sponge drawn from
/// and the sponge before it, both at the positions a challenge leaves,
/// kept lane by lane by the bit, and the coordinate times the bit.
fn draw_if<B: Builder>(b: &mut B, sp: &mut B::Sponge, on: B::V) -> B::V {
    let held = b.fresh();
    let before = b.save(core::mem::replace(sp, held));
    assert_eq!(
        (before.absorbed, before.squeezed),
        SUCCESSOR_AT,
        "a conditional draw follows a challenge"
    );
    let mut s = b.restore(&before);
    let c = b.challenge(&mut s, tags::PCS_CHALLENGE);
    let after = b.save(s);
    assert_eq!(
        (after.absorbed, after.squeezed),
        SUCCESSOR_AT,
        "a challenge leaves the sponge where the one before it did"
    );
    let lanes = core::array::from_fn(|i| {
        let d = b.sub(after.lanes[i], before.lanes[i]);
        b.muladd(on, d, before.lanes[i])
    });
    *sp = b.restore(&Saved {
        lanes,
        absorbed: SUCCESSOR_AT.0,
        squeezed: SUCCESSOR_AT.1,
    });
    b.mul(on, c)
}

/// `ROOT(μ)`: the root fold's messages after its opening payloads
/// (`docs/spec/pcs.md` §4 items 2–7) in the batch transcript `sp`, `plan`
/// any batch's root at `μ`: `ζ_batch`, the nonce and the root; the starts
/// from `totals` and `len` held to `μ`; the successor, `α`, `τ₀`, `τ₁` at
/// the rows' `ρ` within `band` (§5.1 item 2), the range tree, `ζ_bin`, `γ`,
/// the fused sumcheck to `r₂`, `σ_S` and the scan; and `κ̃(r₂)` at the
/// binary segments' data bounds.
#[allow(clippy::too_many_arguments)]
pub fn root_mu<B: Builder>(
    b: &mut B,
    plan: &Plan,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    totals: &Running<B::V>,
    band: (usize, usize),
    mu_max: usize,
    rho_max: usize,
) -> GPending<B::V> {
    let l = plan.level().clone();
    let mu = plan.mu();
    assert!(
        l.s_max.is_none() && l.compress,
        "a root packs on the ℓ∞ route and compresses"
    );
    assert!(
        band.0 >= 1 && band.0 <= band.1 && band.1 <= rho_max,
        "a band of ρ"
    );
    // 2, 3. `ζ_batch`, the nonce and the root.
    let zeta = b.challenge(sp, tags::PCS_CHALLENGE);
    let nonce = b.append_load(sp, tags::PCS_MESSAGE, cur.take(1), 1)[0];
    b.bound(nonce, pcs_verify::params::NONCES.ilog2(), NONCE);
    let root = b.challenge(sp, tags::PCS_CHALLENGE);
    // The starts, and `⌈log₂ len⌉ = μ`.
    let st = Starts::of(b, totals, &l, OFFSET);
    let floor = b.base((1u64 << (mu - 1)) + 1);
    let over = b.sub(st.len, floor);
    b.bound(over, (mu - 1) as u32, OFFSET);
    // 4. The successor.
    let (count, each) = plan.successor();
    let successor = match plan.terminal_next() {
        true => {
            let held = b.fresh();
            let before = b.save(core::mem::replace(sp, held));
            assert_eq!((before.absorbed, before.squeezed), SUCCESSOR_AT);
            let mut s = b.restore(&before);
            let at = cur.take(count * each);
            for i in 0..count {
                b.append_ram(&mut s, tags::PCS_MESSAGE, at.lane(i * each), each);
            }
            let after = b.save(s);
            *sp = b.restore(&after);
            Successor::States(before.lanes, after.lanes)
        }
        false => {
            let mut lanes = Vec::with_capacity(count * each);
            for _ in 0..count {
                lanes.extend(payload(b, sp, cur, each));
            }
            Successor::Chain(super::chain(b, &lanes))
        }
    };
    // 5. `α`, `τ₀`, and `τ₁` at `ρ = ⌈log₂ rows⌉`: `rows` in `(2^(lo−1), 2^hi]`.
    let alpha = b.challenge(sp, tags::PCS_CHALLENGE);
    let tau0 = challenges(b, sp, mu);
    let (lo, hi) = band;
    let above = ge(b, st.rows, (1u64 << (lo - 1)) + 1, 32, OFFSET);
    let one = b.one();
    b.assert_eq(above, one, OFFSET);
    let past = ge(b, st.rows, (1u64 << hi) + 1, 32, OFFSET);
    b.assert_zero(past, OFFSET);
    let mut tau1 = challenges(b, sp, lo);
    for j in lo..hi {
        let on = ge(b, st.rows, (1u64 << j) + 1, 32, OFFSET);
        let c = draw_if(b, sp, on);
        tau1.push(c);
    }
    let zero = b.zero();
    tau1.resize(rho_max, zero);
    let range = range(b, plan, sp, cur, &tau0);
    let zeta_bin = b.challenge(sp, tags::PCS_CHALLENGE);
    let gamma = b.challenge(sp, tags::PCS_CHALLENGE);
    // 6. The fused sumcheck and `w̃(r₂)`.
    let (rounds, r2) = absorb_rounds(b, sp, cur, mu, 3);
    let fused = affine(b, &rounds, &r2);
    let value = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    // 7. `σ_S`, the scan, `s`.
    let sigma = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let (rounds, rho) = absorb_rounds(b, sp, cur, SETUP_VARS, 2);
    let s = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let scan = replay(b, &rounds, &rho, sigma);
    let mut r2p = r2.clone();
    r2p.resize(mu_max, zero);
    let kappa = kappa_at(b, &r2p, &st, &range.point, gamma, zeta_bin, OFFSET);
    let target = b.mul(gamma, range.s);
    let none = [zero; RATE];
    GPending {
        alpha,
        r2: r2p,
        tau1,
        zeta,
        root,
        nonce,
        claim: Claim { rho, s },
        scan,
        fused,
        target,
        kappa,
        value,
        sigma,
        local: zero,
        omega: zero,
        succ: slot(&successor, zero),
        running: Running::zero(b),
        zeta_pow: one,
        slice: zero,
        starts: st,
        opens: none,
        slices: none,
    }
}

/// `GROUP(κ)`: the next shard's group, of kind `k` (`docs/spec/recursion.md`
/// §5.1): its point, values and commitments' payloads, digested; its place
/// from the running offsets; its blocks' challenges at their data
/// coordinates; its claims under `ζ`'s running power; and its terms, added
/// to `p`. Returns what the claim chain's link carries.
pub fn group_kappa<B: Builder>(
    b: &mut B,
    k: &KindAt,
    gen: &mut Gen<B::V, B::Block>,
    p: &mut GPending<B::V>,
    profile: &[B::V],
    cur: &mut Cursor,
) -> Read<B::V> {
    let l = k.level.clone();
    let vars = k.kind.num_vars as usize;
    let point = b.load_ext(cur.take(2 * vars), vars);
    let values = b.load_ext(cur.take(2 * k.claims), k.claims);
    let len = D_F2;
    let mut digests = Vec::new();
    let mut slices: Vec<Vec<B::V>> = Vec::new();
    for (&kind, &blocks) in k.kind.present().iter().zip(&k.commitments) {
        let count = blocks.div_ceil(l.slice_blocks);
        let mut sp = b.fresh();
        let lanes = b.append_load(
            &mut sp,
            COMMITMENT_TAGS[kind],
            cur.take(count * len),
            count * len,
        );
        digests.push((kind, b.digest(sp)));
        slices.extend(lanes.chunks(len).map(<[B::V]>::to_vec));
    }
    let (at, next) = p.running.place(b, k, OFFSET);
    let chal = block_challenges_at(b, &l, p.alpha, p.root, p.nonce, at.first, k.blocks);
    // The claims at the point, `ζ^(a + c)` from the running power.
    let log_stride = log2(l.stride());
    let lo = log_stride + log2(l.family.dim);
    let log_m = log2(l.m);
    let mut w = p.zeta_pow;
    let mut claims = Vec::with_capacity(values.len());
    for &v in &values {
        claims.push((w, v));
        w = b.mul(w, p.zeta);
    }
    let open = Open::Pack {
        r_pack: point[..log_stride].to_vec(),
        r_tail: point[log_stride..lo].to_vec(),
        r_pos: point[lo..lo + log_m].to_vec(),
        r_blk: point[lo + log_m..].to_vec(),
        claims,
    };
    let inp = GroupIn {
        chal: &chal,
        open: &open,
        slices: &slices,
        profile,
    };
    let (runs, target, uses) = gen.group(b, k, &p.starts, &at, &inp, Tags::default());
    p.local = runs.iter().fold(p.local, |a, &(_, x)| b.add(a, x));
    p.target = b.add(p.target, target);
    p.omega = uses.iter().fold(p.omega, |a, &(_, x)| b.add(a, x));
    p.running = next;
    p.zeta_pow = w;
    Read {
        point,
        values,
        digests,
    }
}

/// `OPENSLICE`: the next opening slice: its payload of `len` lanes at the
/// cursor, linked into the slices' chain, and its terms, added to `p`.
pub fn open_slice<B: Builder>(
    b: &mut B,
    gen: &mut Gen<B::V, B::Block>,
    p: &mut GPending<B::V>,
    fd: &[B::V],
    len: usize,
    cur: &mut Cursor,
) {
    let lanes = b.load(cur.take(len), len);
    p.slices = list_link(b, &p.slices, &lanes);
    let (runs, target, uses) =
        gen.opening_slice(b, &p.starts, p.slice, &lanes, fd, Tags::default());
    p.local = runs.iter().fold(p.local, |a, &(_, x)| b.add(a, x));
    p.target = b.add(p.target, target);
    p.omega = uses.iter().fold(p.omega, |a, &(_, x)| b.add(a, x));
    p.slice = plus(b, p.slice, 1);
}

/// `ROOT_END(μ)`: the groups cover the totals, every slice ran and read the
/// payloads `OPENINGS` absorbed; the fused sumcheck's last check and the
/// scan's (`pcs_verify::verify`'s order). Passes on `(r₂, w̃(r₂))` at `μ`
/// and the successor, and returns the root's setup claim.
pub fn root_end_mu<B: Builder>(
    b: &mut B,
    p: &GPending<B::V>,
    mu: usize,
    terminal: bool,
) -> (Passed<B::V>, Claim<B::V>) {
    b.assert_all_eq(&p.running.lanes(), &p.starts.totals.lanes(), ORDER);
    b.assert_eq(p.slice, p.starts.matrix.slices, ORDER);
    b.assert_all_eq(&p.opens, &p.slices, super::CARRY);
    close(b, p.fused, p.target, p.value, p.local, p.sigma, p.kappa);
    let expect = b.mul(p.claim.s, p.omega);
    b.assert_eq(p.scan, expect, SCAN);
    (
        Passed {
            point: p.r2[..mu].to_vec(),
            value: p.value,
            successor: p.successor(terminal),
        },
        p.claim.clone(),
    )
}

/// [`Gen::kappa`] over `r₂` padded, without the tables.
pub fn kappa_at<B: Builder>(
    b: &mut B,
    r2: &[B::V],
    st: &Starts<B::V>,
    r_virt: &[B::V],
    gamma: B::V,
    zeta: B::V,
    class: Class,
) -> B::V {
    let zero = b.zero();
    let mut rv = r_virt.to_vec();
    rv.resize(r2.len(), zero);
    let all = eq_eval(b, &rv, r2);
    let g = b.mul(gamma, all);
    let low = eq_eval(b, &rv[..CH], &r2[..CH]);
    let kd = digits_for(r2.len() - CH);
    let nbits = DIGIT_BITS * kd;
    let f: Vec<[B::V; 2]> = (0..nbits)
        .map(|j| {
            let x = rv.get(CH + j).copied().unwrap_or(zero);
            let y = r2.get(CH + j).copied().unwrap_or(zero);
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
    let below = |b: &mut B, n: B::V| -> B::V {
        let (d, _) = digits(b, n, kd, class);
        let bits: Vec<B::V> = d.iter().flat_map(|&x| bits6(b, x, class)).collect();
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

// -- the native run ------------------------------------------------------------------

use field::Fp as Lane64;
use pcs_verify::params::Grouping;
use pcs_verify::proof::Proof;
use pcs_verify::Shard;
use transcript::WIDTH;

use super::run::{call, check, lay_fold, refused, setup_claim, shapes, sponge_lanes, Folded, Lay};
use super::{claim_link, fold};
use crate::native::{Native, Tape};
use crate::programs::open::run::Refusal;

/// What a generic run's tables are fixed at: the table's longest `μ` and
/// `ρ`, the root's `ρ` band, the longest fold digits and `B` profile.
#[derive(Clone, Copy, Debug)]
pub struct Fixed {
    pub mu_max: usize,
    pub rho_max: usize,
    pub band: (usize, usize),
    pub fold_digits: usize,
    pub profile: usize,
}

/// The folds of the opening `proof` of `shards`, of kinds `kinds`, under
/// `Grouping::Shard`, natively through the generic programs: `SHARD`'s
/// totals, `OPENINGS`, `ROOT(μ)`, `PROFILE`, a `GROUP(κ)` a shard, an
/// `OPENSLICE` an opening slice, `ROOT_END(μ)`, then a `FOLD` a later level
/// as [`super::run::run`] runs them. `first` the first shard's position.
pub fn run(
    kinds: &[Kind],
    shards: &[Shard],
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
    fixed: Fixed,
) -> Result<Folded, Refusal> {
    let shapes = shapes(shards)?;
    let ats: Vec<KindAt> = kinds
        .iter()
        .map(|k| KindAt::of(k).ok_or(refused("no table plans the batch")))
        .collect::<Result<_, _>>()?;
    let schedule = pcs_verify::Schedule::new(&shapes, Grouping::Shard)
        .ok_or(refused("no table plans the batch"))?;
    check(
        proof.folds.len() == schedule.folds(),
        "the proof has the wrong folds",
    )?;
    let plan = Plan::new(schedule.clone(), 0);
    let mu = plan.mu();
    let root_level = ats[0].level.clone();
    let mut native = Native::new(Tape::default());
    let mut calls = Vec::new();

    // The totals, as the batch's SHARDs advance them.
    let totals = call(&mut native, "SHARDS".into(), &[], |b, _| {
        let mut r = Running::zero(b);
        for k in &ats {
            r = r.place(b, k, OFFSET).1;
        }
        r
    })?;

    // OPENINGS, in the batch transcript.
    let f0 = &proof.folds[0];
    let mut w = Lay(sponge_lanes(&sponge));
    let mut all = Lay::default();
    lay_fold(&plan, f0, &mut all)?;
    let opened: usize = f0.opening.iter().map(Vec::len).sum();
    w.lanes(&all.0[..opened]);
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let (n, len) = (f0.opening.len(), plan.open_len());
    let (opens, sponge) = call(&mut native, "OPENINGS".into(), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let z = b.zero();
        let chi = openings(b, &mut sp, cur, [z; RATE], n, len);
        (chi, b.save(sp))
    })?;
    calls.push("OPENINGS".to_string());

    // ROOT(μ).
    let mut w = Lay(sponge_lanes(&sponge));
    w.lanes(&all.0[opened..]);
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let (mut p, sponge) = call(&mut native, format!("ROOT({mu})"), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let mut p = root_mu(
            b,
            &plan,
            &mut sp,
            cur,
            &totals,
            fixed.band,
            fixed.mu_max,
            fixed.rho_max,
        );
        p.opens = opens;
        (p, b.save(sp))
    })?;
    calls.push(format!("ROOT({mu})"));

    // PROFILE: the B profile and the D profile, which the groups and the
    // slices read.
    let (prof, fd) = call(&mut native, "PROFILE".into(), &[], |b, _| {
        let prof = super::terms::profile(b, &plan, &p.claim.rho, &p.r2[..mu], fixed.profile);
        let mut gen = Gen::new(
            b,
            &root_level,
            fixed.mu_max,
            fixed.rho_max,
            fixed.fold_digits,
            p.alpha,
            &p.r2,
            &p.tau1,
            &p.claim.rho,
        );
        (prof, gen.profile_d(b))
    })?;
    calls.push("PROFILE".to_string());

    // A GROUP(κ) a shard, each extending the consumer claim chain.
    let mut chain = [Lane64::ZERO; RATE];
    for (i, (k, sh)) in ats.iter().zip(shards).enumerate() {
        let mut w = Lay::default();
        w.exts(sh.point);
        w.exts(sh.values);
        for (c, _) in &sh.commitments {
            w.lanes(&c.0.concat());
        }
        let s = first + u32::try_from(i).expect("a batch's shards are below 2^32");
        let name = format!("GROUP({:?})", k.kind);
        let chi: [Fp2; RATE] = chain.map(Fp2::from);
        let (q, link) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let mut q = p.clone();
            let mut gen = Gen::new(
                b,
                &root_level,
                fixed.mu_max,
                fixed.rho_max,
                fixed.fold_digits,
                q.alpha,
                &q.r2,
                &q.tau1,
                &q.claim.rho,
            );
            let read = group_kappa(b, k, &mut gen, &mut q, &prof, cur);
            let sv = b.base(s.into());
            let next = claim_link(b, &chi, sv, &k.kind, &read);
            (q, next)
        })?;
        p = q;
        chain = link.map(|x| x.c0);
        calls.push(name);
    }

    // An OPENSLICE an opening slice.
    for o in 0..n {
        let w = Lay(f0.opening[o].clone());
        let q = call(&mut native, "OPENSLICE".into(), &w.0, |b, cur| {
            let mut q = p.clone();
            let mut gen = Gen::new(
                b,
                &root_level,
                fixed.mu_max,
                fixed.rho_max,
                fixed.fold_digits,
                q.alpha,
                &q.r2,
                &q.tau1,
                &q.claim.rho,
            );
            open_slice(b, &mut gen, &mut q, &fd, len, cur);
            q
        })?;
        p = q;
        calls.push("OPENSLICE".to_string());
    }

    // ROOT_END(μ).
    let (mut passed, claim) = call(&mut native, format!("ROOT_END({mu})"), &[], |b, _| {
        root_end_mu(b, &p, mu, plan.terminal_next())
    })?;
    calls.push(format!("ROOT_END({mu})"));
    let mut claims = vec![setup_claim(&claim)];

    // A FOLD a later level, as the old run takes them.
    let mut sponge = sponge;
    let mut vars = mu;
    for h in 1..schedule.folds() {
        let plan = Plan::new(schedule.clone(), h);
        let mut w = Lay(sponge_lanes(&sponge));
        w.lanes(&crate::programs::frame::native_lanes(&passed.lanes()));
        for q in &proof.folds[h - 1].successor {
            w.lanes(q);
        }
        lay_fold(&plan, &proof.folds[h], &mut w)?;
        let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
        let name = format!("FOLD({h})");
        let (out, saved) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
            let prev = Passed::load(b, vars, false, cur);
            let out = fold(b, &plan, &mut sp, &prev, cur);
            (out, b.save(sp))
        })?;
        passed = out.0;
        claims.push(setup_claim(&out.1));
        sponge = saved;
        vars = plan.mu();
        calls.push(name);
    }
    Ok(Folded {
        claims,
        last: passed,
        sponge,
        chain,
        calls,
    })
}

// -- the state from lanes, as a program loads it -------------------------------------

impl<V: Copy> Starts<V> {
    /// The starts as base values at the cursor, each lane loaded once: what a
    /// program reads of a carried state.
    pub fn load<B: Builder<V = V>>(b: &mut B, cur: &mut Cursor) -> Starts<V> {
        let x = b.load(cur.take(STARTS_LANES), STARTS_LANES);
        Starts {
            totals: Running::of_lanes(&x[..RUNNING_LANES]),
            matrix: OpenMatrix {
                q: x[9],
                r: x[10],
                slices: x[11],
                width: x[12],
                rank: x[13],
            },
            e: x[14],
            t: x[15],
            q_fold: x[16],
            q_inner: x[17],
            q_outer: x[18],
            q_open: x[19],
            c1: x[20],
            q1: x[21],
            c2: x[22],
            q2: x[23],
            binary: [(x[24], x[25]), (x[26], x[27])],
            len: x[28],
            opening_rows: x[29],
            first_map: x[30],
            second_map: x[31],
            rows: x[32],
            last: x[33],
        }
    }
}

impl<V: Copy> GPending<V> {
    /// The state at the cursor, each lane loaded once: `r₂` at `mu_max`,
    /// `τ₁` at `rho_max`, the successor the terminal's where `terminal`.
    pub fn load<B: Builder<V = V>>(
        b: &mut B,
        cur: &mut Cursor,
        mu_max: usize,
        rho_max: usize,
    ) -> GPending<V> {
        let head = b.load_ext(cur.take(2 * (3 + mu_max + rho_max)), 3 + mu_max + rho_max);
        let nonce = b.load(cur.take(1), 1)[0];
        let rho = b.load_ext(cur.take(2 * SETUP_VARS), SETUP_VARS);
        let tail = b.load_ext(cur.take(2 * 11), 11);
        let succ = b.load(cur.take(2 * WIDTH), 2 * WIDTH);
        let base = b.load(cur.take(RUNNING_LANES + 1), RUNNING_LANES + 1);
        let starts = Starts::load(b, cur);
        let chains = b.load(cur.take(2 * RATE), 2 * RATE);
        GPending {
            alpha: head[0],
            r2: head[1..1 + mu_max].to_vec(),
            tau1: head[1 + mu_max..1 + mu_max + rho_max].to_vec(),
            zeta: head[1 + mu_max + rho_max],
            root: head[2 + mu_max + rho_max],
            nonce,
            claim: Claim { rho, s: tail[0] },
            scan: tail[1],
            fused: [tail[2], tail[3]],
            target: tail[4],
            kappa: tail[5],
            value: tail[6],
            sigma: tail[7],
            local: tail[8],
            omega: tail[9],
            zeta_pow: tail[10],
            succ: core::array::from_fn(|j| succ[j]),
            running: Running::of_lanes(&base[..RUNNING_LANES]),
            slice: base[RUNNING_LANES],
            starts,
            opens: core::array::from_fn(|j| chains[j]),
            slices: core::array::from_fn(|j| chains[RATE + j]),
        }
    }
}

/// A carried state's lane count: what each program of the root loads and
/// its phase wrapper seals.
pub fn state_lanes(mu_max: usize, rho_max: usize) -> usize {
    2 * (3 + mu_max + rho_max)
        + 1
        + 2 * SETUP_VARS
        + 2 * 11
        + 2 * WIDTH
        + RUNNING_LANES
        + 1
        + STARTS_LANES
        + 2 * RATE
}

/// The starts' lanes.
pub const STARTS_LANES: usize = RUNNING_LANES + 5 + 10 + 4 + 1 + 5;

/// A successor in its fixed slot: the chain then zeros, or the two states.
fn slot<V: Copy>(s: &Successor<V>, zero: V) -> [V; 2 * WIDTH] {
    match s {
        Successor::Chain(d) => core::array::from_fn(|j| if j < RATE { d[j] } else { zero }),
        Successor::States(before, after) => core::array::from_fn(|j| {
            if j < WIDTH {
                before[j]
            } else {
                after[j - WIDTH]
            }
        }),
    }
}

impl<V: Copy> Starts<V> {
    /// Its lanes, base lanes, in [`Starts::load`]'s order.
    pub fn lanes(&self) -> Vec<V> {
        let m = &self.matrix;
        let mut out = self.totals.lanes().to_vec();
        out.extend([m.q, m.r, m.slices, m.width, m.rank]);
        out.extend([
            self.e,
            self.t,
            self.q_fold,
            self.q_inner,
            self.q_outer,
            self.q_open,
            self.c1,
            self.q1,
            self.c2,
            self.q2,
        ]);
        for &(x, y) in &self.binary {
            out.extend([x, y]);
        }
        out.push(self.len);
        out.extend([
            self.opening_rows,
            self.first_map,
            self.second_map,
            self.rows,
            self.last,
        ]);
        debug_assert_eq!(out.len(), STARTS_LANES);
        out
    }
}

impl<V: Copy> GPending<V> {
    /// Its lanes, in [`GPending::load`]'s order.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out: Vec<Lane<V>> = [self.alpha]
            .iter()
            .chain(&self.r2)
            .chain(&self.tau1)
            .chain([&self.zeta, &self.root])
            .map(|&x| Lane::Ext(x))
            .collect();
        out.push(Lane::Base(self.nonce));
        out.extend(self.claim.rho.iter().map(|&x| Lane::Ext(x)));
        out.extend(
            [
                self.claim.s,
                self.scan,
                self.fused[0],
                self.fused[1],
                self.target,
                self.kappa,
                self.value,
                self.sigma,
                self.local,
                self.omega,
                self.zeta_pow,
            ]
            .map(Lane::Ext),
        );
        out.extend(self.succ.iter().map(|&x| Lane::Base(x)));
        out.extend(self.running.lanes().map(Lane::Base));
        out.push(Lane::Base(self.slice));
        out.extend(self.starts.lanes().into_iter().map(Lane::Base));
        out.extend(
            self.opens
                .iter()
                .chain(&self.slices)
                .map(|&x| Lane::Base(x)),
        );
        out
    }

    /// The successor of a root whose next is the terminal's where
    /// `terminal`, from its slot.
    pub fn successor(&self, terminal: bool) -> Successor<V> {
        match terminal {
            true => Successor::States(
                core::array::from_fn(|j| self.succ[j]),
                core::array::from_fn(|j| self.succ[WIDTH + j]),
            ),
            false => Successor::Chain(core::array::from_fn(|j| self.succ[j])),
        }
    }
}
