//! A fold's weights at `r₂` as builder ops (`docs/spec/pcs.md` §4.1, §4.2):
//! its local rows' part `m_local(r₂)` run family by run family
//! (`pcs_verify::local::local`, R9), the fused claim's targets, the setup's
//! weight `ω̃(ρ)` use by use (`pcs_verify::setup::weights`) and `κ̃(r₂)`
//! (`pcs_verify::contract::kappa`).
//!
//! Each native function sums over a fold's groups; here a group's terms and
//! the terms no group holds are apart, because at the root each group is a
//! call of its own: [`Weigh::local_group`] and [`Weigh::local_shared`] are
//! `local`'s families split by what they read, [`Weigh::weights_group`]
//! (`A`, `B`) and [`Weigh::weights_shared`] (`D`, `F₁`, `F₂`) `weights`'
//! uses. Every term is the native one, summed in another order in a field;
//! every index is a constant of the program.
//!
//! The `B` view's run profile is a root's, not a group's
//! (`docs/spec/recursion.md` §6.4 item 3): [`profile`] computes it once, and
//! [`Weigh::weights_group_with`] reads a group's rows from it.

use field::{Fp, Fp2};
use pcs_verify::local::Run;
use pcs_verify::params::{Level, Method, D_C, D_F1, D_F2, Q_BITS};
use pcs_verify::relation::{open_width, slice_width, Layout, Seg, CHUNK};
use pcs_verify::setup::Use;

use super::arith::{
    base_powers, bit, digits, eq_at, eq_eval, eq_table, geometric, geometric_at, horner, konst,
    log2, neg, one_minus, pow, product, side, High, CH, HALF, IOTA,
};
use super::Plan;
use crate::builder::Builder;

/// A fold's local run families' parts, each its family's (`local::Local`'s
/// `runs`, as parts that sum to them).
pub type Runs<V> = Vec<(Run, V)>;

/// `ω̃(ρ)`'s parts, use by use (`setup::weights`' sink).
pub type Uses<V> = Vec<(Use, V)>;

/// How a group's claims reach its partials (`relation::Opening`): a packing
/// group's point segments and its claims' weights and values, or an
/// evaluation-trace fold's tensor reduction.
#[derive(Clone, Debug)]
pub enum Open<V> {
    Pack {
        r_pack: Vec<V>,
        r_tail: Vec<V>,
        r_pos: Vec<V>,
        r_blk: Vec<V>,
        /// Per column, its weight and value.
        claims: Vec<(V, V)>,
    },
    Trace {
        rho_pack: Vec<V>,
        rho_pos: Vec<V>,
        rho_blk: Vec<V>,
        theta: V,
        value: V,
    },
}

/// `s`, the runs of `δ` digits a `B` or `D` view's chunk of witness weights
/// reads together: the `eq` table over the image's place coordinates past a
/// chunk's.
pub(crate) fn chunk_runs(l: &Level) -> usize {
    let places = l.places();
    1 << (log2(l.d_a * places) - CH - log2(places))
}

/// `W`, the runs a row of group `gl`'s `B` view sums to, read `s` runs of
/// `δ` at a time, `l` the fold's shared level.
pub(crate) fn b_row(l: &Level, gl: &Level) -> usize {
    slice_width(gl) / (chunk_runs(l) * l.open_digits)
}

/// The `B` profile's length at fold `plan`, a root: the longest of its
/// groups' views, `n_B·W` runs' sums (`docs/spec/recursion.md` §6.4 item 3).
pub fn profile_len(plan: &Plan) -> usize {
    let l = plan.level();
    plan.parts()
        .iter()
        .map(|(gl, _)| gl.n_b * b_row(l, gl))
        .max()
        .expect("a fold has a group")
}

/// The `B` view's run profile at `(ρ, r₂)` of fold `plan`, its first `n`
/// runs' sums: `F(j) = Σ_{y<s} ys[y]·G((j·s + y)·δ)`, `G` a run's sum over
/// the setup's elements and `ys` the chunks' witness weights. Group `g`'s
/// row `i`, run `k`, is `F(i·W_g + k)`: every group of a root shares the
/// level's `δ`, places and `ys`, and a row of `W_g` runs starts where the
/// row before it ends, so a group reads a prefix (`DigitRuns::profile`).
pub fn profile<B: Builder>(
    b: &mut B,
    plan: &Plan,
    rho: &[B::V],
    r2: &[B::V],
    n: usize,
) -> Vec<B::V> {
    let l = plan.level();
    let (delta, places) = (l.open_digits, l.places());
    let lp = log2(places);
    let j_t = log2(l.d_a * places);
    let mut runs = DigitRuns::new(b, rho, r2, delta, places);
    let ys = eq_table(b, &r2[CH + lp..j_t]);
    let width = n * ys.len() * delta;
    runs.profile(b, 1, width, &ys)
        .pop()
        .expect("a profile of one row")
}

/// The index of the run of `len` entries that starts `s`.
fn index(s: Seg, len: usize) -> usize {
    debug_assert!(s.start.is_multiple_of(len), "a run at a multiple of {len}");
    s.start / len
}

/// A fold's public inputs at `r₂` in one call, and the factors every family
/// shares: its plan, `α`, `r₂`, `ρ`, the rows' weights `eq(τ₁, ·)`, a value's
/// digit places, `b⋆^u`, `G_α = Σ_k α^k·eq(r₂, k)` over a chunk and `dig`,
/// the digit places' sum.
pub struct Weigh<'p, V> {
    plan: &'p Plan,
    l: Level,
    alpha: V,
    r2: Vec<V>,
    rho: Vec<V>,
    rows: High<V>,
    delta: usize,
    places: usize,
    lp: usize,
    bp: Vec<Fp>,
    g_alpha: V,
    dig: V,
    a64: V,
}

impl<'p, V: Copy> Weigh<'p, V> {
    pub fn new<B: Builder<V = V>>(
        b: &mut B,
        plan: &'p Plan,
        alpha: V,
        r2: &[V],
        tau1: &[V],
        rho: &[V],
    ) -> Weigh<'p, V> {
        let l = plan.level().clone();
        let fold_digits = plan.parts().iter().map(|(g, _)| g.fold_digits).max();
        let (delta, places) = (l.open_digits, l.places());
        let lp = log2(places);
        let bp = base_powers(l.log_b, delta.max(fold_digits.unwrap_or(0)).max(2));
        let g_alpha = geometric(b, &r2[..CH], alpha);
        let dig = digits(b, &r2[CH..CH + lp], &bp, delta);
        let a64 = pow(b, alpha, CHUNK as u64);
        let rows = High::new(b, tau1);
        Weigh {
            plan,
            l,
            alpha,
            r2: r2.to_vec(),
            rho: rho.to_vec(),
            rows,
            delta,
            places,
            lp,
            bp,
            g_alpha,
            dig,
            a64,
        }
    }

    /// Row `i`'s weight, `eq(τ₁, i)`.
    fn row<B: Builder<V = V>>(&mut self, b: &mut B, i: usize) -> V {
        self.rows.at(b, i)
    }

    /// Rows `from … from + n − 1`'s weights.
    fn row_run<B: Builder<V = V>>(&mut self, b: &mut B, from: usize, n: usize) -> Vec<V> {
        (from..from + n).map(|i| self.row(b, i)).collect()
    }

    /// `α^d + 1`, a quotient's lifting factor.
    fn wrap<B: Builder<V = V>>(&mut self, b: &mut B, d: usize) -> V {
        let x = pow(b, self.alpha, d as u64);
        let one = b.one();
        b.add(x, one)
    }

    /// The fold rows' challenge side's fixed factor and its quotient's
    /// lifting factor (`local`'s `block` and `wrap_fold`): at a packing
    /// level the carrier's halves under `α^64` and `β`, at a trace level a
    /// partial's one chunk.
    fn block<B: Builder<V = V>>(&mut self, b: &mut B) -> (V, V) {
        let (lp, l) = (self.lp, self.l.clone());
        match l.method {
            Method::Pack => {
                let halves = l.family.dim / CHUNK;
                let at = CH + lp + log2(halves);
                let geo = geometric(b, &self.r2[CH + lp..at], self.a64);
                let (b0, b1) = (b.one(), b.constant(IOTA));
                let beta = bit(b, self.r2[at], b0, b1);
                let v = product(b, &[self.g_alpha, self.dig, geo, beta]);
                (v, self.wrap(b, l.family.dim))
            }
            Method::Trace => {
                let v = b.mul(self.g_alpha, self.dig);
                (v, self.wrap(b, l.d_a))
            }
        }
    }

    /// Group `g`'s terms of `m_local(r₂)` (`local::local`): its fold row's
    /// challenge side on its blocks' partials and its quotient; its fold
    /// row's response side, its digit planes under its own point; its inner
    /// rows on its blocks' images and their quotients; and at a packing
    /// level its claims' part of the scalar row. `chal` holds its blocks'
    /// challenges, `(c_λ(α), c_λ(α^stride))`, from its first.
    pub fn local_group<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        g: usize,
        chal: &[(V, V)],
        open: &Open<V>,
    ) -> Runs<V> {
        let plan = self.plan;
        let parts = plan.parts();
        let gl = parts[g].0.clone();
        let ga = plan.layout.groups[g].clone();
        let (lp, places, l) = (self.lp, self.places, self.l.clone());
        debug_assert_eq!(chal.len(), ga.blocks);
        let mut out = Vec::new();
        let w = self.row(b, plan.rows.fold[g]);

        // The fold row's challenge side, a block's partials a run, and its
        // quotient.
        let fold = l.d_op() * places;
        let j_e = log2(fold);
        let mut he = High::new(b, &self.r2[j_e..]);
        let e_at = index(plan.layout.e, fold);
        let (block, wrap_fold) = self.block(b);
        let e = he.sum(b, e_at + ga.first, ga.blocks, |_, i| chal[i].0);
        let v = product(b, &[block, w, e]);
        out.push((Run::Partials, v));
        let q = he.at(b, index(ga.q_fold, fold));
        let v = product(b, &[block, wrap_fold, w, q]);
        out.push((Run::FoldQuotient, neg(b, v)));

        // The fold row's response side: the group's digit planes, each a run
        // under `b⋆^u`, its vector the group's own point.
        let plane = gl.m * gl.src_digits * gl.d_a;
        let j = log2(plane);
        let v = match open {
            Open::Pack { r_pack, r_pos, .. } => {
                let ls = log2(l.stride());
                debug_assert!(ls <= CH);
                let e1 = eq_eval(b, r_pack, &self.r2[..ls]);
                let g1 = geometric(b, &self.r2[ls..CH], self.alpha);
                let ring_at = CH + log2(l.d_a / CHUNK);
                let src_at = ring_at + log2(gl.src_digits);
                let x = pow(b, self.alpha, (CHUNK / l.stride()) as u64);
                let ring = geometric(b, &self.r2[CH..ring_at], x);
                let src_base = Fp2::from(Fp::from_u64(1 << gl.src_log));
                let src = geometric_at(b, &self.r2[ring_at..src_at], src_base);
                let pos = eq_eval(b, r_pos, &self.r2[src_at..j]);
                product(b, &[e1, g1, ring, src, pos])
            }
            Open::Trace { rho_pos, .. } => {
                let q1 = pow(b, self.alpha, (l.d_a / 4) as u64);
                let q3 = pow(b, self.alpha, (3 * l.d_a / 4) as u64);
                let em = embedded(b, rho_pos, &self.r2[CH..j], q1, q3);
                b.mul(self.g_alpha, em)
            }
        };
        let bp = self.bp.clone();
        let planes =
            High::new(b, &self.r2[j..]).sum(b, index(ga.z, plane), gl.fold_digits, |b, u| {
                konst(b, bp[u])
            });
        let x = product(b, &[w, v, planes]);
        out.push((Run::Response, neg(b, x)));

        // The inner rows' challenge side, a block's image under one row a
        // run, and their quotients.
        let image = l.d_a * places;
        let j_t = log2(image);
        let geo = geometric(b, &self.r2[CH + lp..j_t], self.a64);
        let inner = product(b, &[self.g_alpha, self.dig, geo]);
        let mut ht = High::new(b, &self.r2[j_t..]);
        let n_a = gl.n_a;
        let weights = self.row_run(b, plan.rows.fold[g] + 1, n_a);
        let t = ht.sum(b, index(ga.t, image), ga.blocks * n_a, |b, i| {
            b.mul(weights[i % n_a], chal[i / n_a].1)
        });
        let v = b.mul(inner, t);
        out.push((Run::Images, v));
        let q = ht.sum(b, index(ga.q_inner, image), n_a, |_, a| weights[a]);
        let wrap = self.wrap(b, l.d_a);
        let v = product(b, &[inner, wrap, q]);
        out.push((Run::InnerQuotients, neg(b, v)));

        // The scalar row's part of a packing group: each claim's blocks'
        // partials at the group's point, under its weight.
        if let Open::Pack {
            r_tail,
            r_blk,
            claims,
            ..
        } = open
        {
            let at = CH + lp;
            let top = r_tail[CH];
            let e1 = eq_eval(b, &r_tail[..CH], &self.r2[..CH]);
            let nt = one_minus(b, top);
            let b1 = bit(b, self.r2[at], nt, top);
            let (beta0, beta1) = (b.one(), b.constant(IOTA));
            let b2 = bit(b, self.r2[at + 1], beta0, beta1);
            let v = product(b, &[e1, self.dig, b1, b2]);
            let eq_blk = eq_table(b, r_blk);
            let per = ga.blocks / claims.len();
            let mut sum = b.zero();
            for (c, &(weight, _)) in claims.iter().enumerate() {
                let s = he.sum(b, e_at + ga.first + c * per, per, |_, lb| eq_blk[lb]);
                sum = b.muladd(weight, s, sum);
            }
            let last = self.row(b, plan.rows.last);
            let x = product(b, &[last, v, sum]);
            out.push((Run::Scalar, x));
        }
        out
    }

    /// The terms of `m_local(r₂)` no group holds (`local::local`): the outer
    /// and opening rows' quotients; with compression the images recomposed
    /// from the chains' first binary digits, the first maps' gadget sides
    /// and the chains' quotients; at a trace level the scalar row
    /// (`trace`, the fold's opening); on the Euclidean route the norm
    /// binding (`norm = (η_norm, r_virt)`).
    pub fn local_shared<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        trace: Option<&Open<V>>,
        norm: Option<(V, &[V])>,
    ) -> Runs<V> {
        let plan = self.plan;
        let lay = &plan.layout;
        let rows = &plan.rows;
        let (places, l) = (self.places, self.l.clone());
        let mut out = Vec::new();

        // The outer and opening rows' quotients, a row's `64·δ̂` entries.
        let row_len = D_C * places;
        let mut hq = High::new(b, &self.r2[log2(row_len)..]);
        let opening = lay.opens.len() * l.n_d;
        let outer_w = self.row_run(b, rows.images, rows.outer);
        let open_w = self.row_run(b, rows.images + rows.outer, opening);
        let q1 = hq.sum(b, index(lay.q_outer, row_len), rows.outer, |_, k| {
            outer_w[k]
        });
        let q2 = hq.sum(b, index(lay.q_open, row_len), opening, |_, k| open_w[k]);
        let q = b.add(q1, q2);
        let wrap = self.wrap(b, D_C);
        let v = product(b, &[self.g_alpha, self.dig, wrap, q]);
        out.push((Run::ImageQuotients, neg(b, v)));

        if l.compress {
            // Digit `i` of image row `r`'s coefficients is chunk `r + rank·i`
            // of its chain's, under `−2^i`.
            let mut hc = High::new(b, &self.r2[CH..]);
            let mut s = b.zero();
            for ch in 0..rows.chains {
                let (first, rank) = lay.chain(ch);
                let before = first / (D_C * Q_BITS);
                let weights = self.row_run(b, rows.images + before, rank);
                let t = hc.sum(b, (lay.c1.start + first) / CHUNK, rank * Q_BITS, |b, x| {
                    let two = konst(b, Fp::from_u64(1 << (x / rank)));
                    b.mul(weights[x % rank], two)
                });
                s = b.add(s, t);
            }
            let v = b.mul(self.g_alpha, s);
            out.push((Run::Recomposed, neg(b, v)));

            // The first maps' gadget sides, a chain's `D_F1·64` second binary
            // digits: `i·32 + k ↦ −2^i·α^k`.
            let gadget = D_F1 * Q_BITS;
            let (lf, j_c) = (log2(D_F1), log2(gadget));
            let g1 = geometric(b, &self.r2[..lf], self.alpha);
            let g2 = geometric_at(b, &self.r2[lf..j_c], Fp2::from(Fp::from_u64(2)));
            let first_w = self.row_run(b, rows.first_map, rows.chains);
            let s = High::new(b, &self.r2[j_c..]).sum(
                b,
                index(lay.c2, gadget),
                rows.chains,
                |_, ch| first_w[ch],
            );
            let v = product(b, &[g1, g2, s]);
            out.push((Run::Gadgets, neg(b, v)));

            // A chain's first-map and second-map quotients, `d·δ̂` entries.
            let q1 = self.chain_quotients(b, D_F1, lay.q1, rows.first_map);
            let q2 = self.chain_quotients(b, D_F2, lay.q2, rows.second_map);
            let q = b.add(q1, q2);
            out.push((Run::ChainQuotients, neg(b, q)));
        }

        // The scalar row at a trace level: `u·64 + k ↦ b^u·T(X^k)` on every
        // block's partials, under `eq(ρ_blk, λ)`.
        if let Some(Open::Trace {
            rho_pack,
            rho_blk,
            theta,
            ..
        }) = trace
        {
            let low = eq_table(b, &self.r2[..CH]);
            let chi = eq_table(b, rho_pack);
            let weights = trace_weights(b, &chi);
            let mut tr = b.zero();
            for (&w, &x) in weights.iter().zip(&low) {
                tr = b.muladd(w, x, tr);
            }
            let eq_blk = eq_table(b, rho_blk);
            let fold = l.d_op() * places;
            let s = High::new(b, &self.r2[log2(fold)..]).sum(
                b,
                index(lay.e, fold),
                lay.blocks,
                |_, lam| eq_blk[lam],
            );
            let last = self.row(b, rows.last);
            let v = product(b, &[last, *theta, tr, self.dig, s]);
            out.push((Run::Scalar, v));
        }

        // The norm binding (paper (91)): the response's digit planes against
        // `eq(r_virt, ·)` on their low bits, the rest of `r_virt` at zero.
        if let Some((eta, r_virt)) = norm {
            debug_assert_eq!((l.d_a, lay.groups.len()), (CHUNK, 1));
            let plane = l.m * CHUNK;
            let j = log2(plane);
            let rest: Vec<V> = r_virt[j..].iter().map(|&r| one_minus(b, r)).collect();
            let mut v = vec![eta];
            v.extend(rest);
            let e = eq_eval(b, &r_virt[..j], &self.r2[..j]);
            v.push(e);
            let bp = self.bp.clone();
            let planes = High::new(b, &self.r2[j..]).sum(
                b,
                index(lay.groups[0].z, plane),
                l.fold_digits,
                |b, a| konst(b, bp[a]),
            );
            v.push(planes);
            let x = product(b, &v);
            out.push((Run::Norm, x));
        }
        out
    }

    /// `geometric(α)·digits·(α^d + 1)·Σ_ch eq(r₂, run)·eq(τ₁, rows + ch)`
    /// over a chain's quotients of `R_d`.
    fn chain_quotients<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        d: usize,
        s: Seg,
        from: usize,
    ) -> V {
        let (lp, places, delta) = (self.lp, self.places, self.delta);
        let chains = self.plan.rows.chains;
        let ld = log2(d);
        let g = geometric(b, &self.r2[..ld], self.alpha);
        let bp = self.bp.clone();
        let dg = digits(b, &self.r2[ld..ld + lp], &bp, delta);
        let weights = self.row_run(b, from, chains);
        let at = High::new(b, &self.r2[ld + lp..])
            .sum(b, index(s, d * places), chains, |_, ch| weights[ch]);
        let wrap = self.wrap(b, d);
        product(b, &[g, dg, wrap, at])
    }

    /// Chains `chains`' payloads' part of the fused claim: each payload's
    /// target times its row's weight (`local`'s `targets`) — with
    /// compression its second map's row, else each image row its raw row of
    /// 64.
    fn chain_targets<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        chains: impl Iterator<Item = usize>,
        payloads: &[Vec<V>],
    ) -> V {
        let rows = self.plan.rows.clone();
        let mut acc = b.zero();
        for (ch, payload) in chains.zip(payloads) {
            if self.l.compress {
                let w = self.row(b, rows.second_map + ch);
                let t = horner(b, payload, self.alpha);
                acc = b.muladd(w, t, acc);
            } else {
                let (first, rank) = self.plan.layout.chain(ch);
                let before = first / (D_C * Q_BITS);
                for r in 0..rank {
                    let w = self.row(b, rows.images + before + r);
                    let t = horner(b, &payload[r * D_C..(r + 1) * D_C], self.alpha);
                    acc = b.muladd(w, t, acc);
                }
            }
        }
        acc
    }

    /// Group `g`'s part of the fused claim: its slices' payloads' targets
    /// (`slices`, its commitments' payloads in order) and its claims' part of
    /// the scalar row's, `Σ_a ζ^a·v_a` (98), or a trace level's value.
    pub fn targets_group<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        g: usize,
        slices: &[Vec<V>],
        open: &Open<V>,
    ) -> V {
        let range = self.plan.layout.groups[g].slices.clone();
        debug_assert_eq!(range.len(), slices.len());
        let mut acc = self.chain_targets(b, range, slices);
        let last = self.plan.rows.last;
        let w = self.row(b, last);
        match open {
            Open::Pack { claims, .. } => {
                for &(weight, value) in claims {
                    let x = b.mul(weight, value);
                    acc = b.muladd(w, x, acc);
                }
            }
            Open::Trace { value, .. } => acc = b.muladd(w, *value, acc),
        }
        acc
    }

    /// The opening slices' payloads' part of the fused claim.
    pub fn targets_opening<B: Builder<V = V>>(&mut self, b: &mut B, openings: &[Vec<V>]) -> V {
        let first = self.plan.layout.slices.len();
        self.chain_targets(b, first..first + openings.len(), openings)
    }

    /// Group `g`'s uses of `ω̃(ρ)` (`setup::weights`): its `A` on its
    /// response, and each of its outer slices' `B` on its blocks' images,
    /// the `B` view's run profile its own.
    pub fn weights_group<B: Builder<V = V>>(&mut self, b: &mut B, g: usize) -> Uses<V> {
        self.weights_group_with(b, g, None)
    }

    /// [`Weigh::weights_group`], the `B` view's run profile read from
    /// `profile`, the root's ([`profile`]), where given: group `g`'s row
    /// `i`, run `k` at `i·W_g + k`.
    pub fn weights_group_with<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        g: usize,
        profile: Option<&[V]>,
    ) -> Uses<V> {
        let plan = self.plan;
        let parts = plan.parts();
        let gl = parts[g].0.clone();
        let ga = plan.layout.groups[g].clone();
        let (lp, places, l) = (self.lp, self.places, self.l.clone());
        let (rho, r2) = (self.rho.clone(), self.r2.clone());
        let mut out = Vec::new();

        // A: coefficient `(a·m_A + x)·d_A + ℓ` of the view under `α^ℓ`
        // against entry `(u·m_A + x)·d_A + k` of plane `u` under
        // `−b⋆^u·α^k`.
        let la = log2(l.d_a);
        let ga1 = geometric(b, &rho[..la], self.alpha);
        let ga2 = geometric(b, &r2[..la], self.alpha);
        let plane = gl.m * gl.src_digits * gl.d_a;
        let lq = log2(plane);
        let weights = self.row_run(b, plan.rows.fold[g] + 1, gl.n_a);
        let mut rows = b.zero();
        for (a, &w) in weights.iter().enumerate() {
            let e = eq_at(b, &rho[lq..], a);
            rows = b.muladd(w, e, rows);
        }
        let bp = self.bp.clone();
        let planes = High::new(b, &r2[lq..]).sum(b, index(ga.z, plane), gl.fold_digits, |b, u| {
            konst(b, bp[u])
        });
        let elements = eq_eval(b, &rho[la..lq], &r2[la..lq]);
        let v = product(b, &[ga1, ga2, elements, rows, planes]);
        out.push((Use::A(g), neg(b, v)));

        // B: an image is `s_A` runs of `δ`, read a block of its slice at a
        // time, each slice adding its witness side from its offset.
        let chunk = self.chunk(b);
        let image = l.d_a * places;
        let j_t = log2(image);
        let mut ht = High::new(b, &r2[j_t..]);
        let x: Vec<Vec<V>> = match profile {
            Some(f) => {
                let row = b_row(&l, &gl);
                (0..gl.n_b)
                    .map(|i| f[i * row..(i + 1) * row].to_vec())
                    .collect()
            }
            None => {
                let mut runs = DigitRuns::new(b, &rho, &r2, self.delta, places);
                let ys = eq_table(b, &r2[CH + lp..j_t]);
                runs.profile(b, gl.n_b, slice_width(&gl), &ys)
            }
        };
        let at = index(ga.t, image);
        for sl in ga.slices.clone() {
            let (first, blocks) = plan.layout.slices[sl];
            let outer_row = plan.layout.chain(sl).0 / (D_C * Q_BITS);
            let rws = self.row_run(b, plan.rows.images + outer_row, gl.n_b);
            let s = ht.sum(
                b,
                at + (first - ga.first) * gl.n_a,
                blocks * gl.n_a,
                |b, k| {
                    let mut acc = b.zero();
                    for (&w, xr) in rws.iter().zip(&x) {
                        acc = b.muladd(w, xr[k], acc);
                    }
                    acc
                },
            );
            let v = b.mul(chunk, s);
            out.push((Use::B(sl), v));
        }
        out
    }

    /// `Σ_ℓ α^ℓ·eq(ρ, ℓ)·Σ_k α^k·eq(r₂, k)` over a chunk: a `B` or `D` view's
    /// coefficients against a chunk's entries.
    fn chunk<B: Builder<V = V>>(&mut self, b: &mut B) -> V {
        let c1 = geometric(b, &self.rho[..CH], self.alpha);
        let c2 = geometric(b, &self.r2[..CH], self.alpha);
        b.mul(c1, c2)
    }

    /// The uses of `ω̃(ρ)` no group holds (`setup::weights`): each opening
    /// slice's `D` on its blocks' partials, then with compression every
    /// chain's `F₁` and every chain's `F₂`.
    pub fn weights_shared<B: Builder<V = V>>(&mut self, b: &mut B) -> Uses<V> {
        let plan = self.plan;
        let lay = &plan.layout;
        let rows = plan.rows.clone();
        let (lp, places, l) = (self.lp, self.places, self.l.clone());
        let (rho, r2) = (self.rho.clone(), self.r2.clone());
        let mut out = Vec::new();

        // D: a block's partials are `s_op` runs of `δ`, read a block at a
        // time of the one view every opening slice reads.
        let mut runs = DigitRuns::new(b, &rho, &r2, self.delta, places);
        let chunk = self.chunk(b);
        let fold = l.d_op() * places;
        let j_e = log2(fold);
        let mut he = High::new(b, &r2[j_e..]);
        let ys = eq_table(b, &r2[CH + lp..j_e]);
        let y = runs.profile(b, l.n_d, open_width(&l), &ys);
        let e_at = index(lay.e, fold);
        let opening = rows.images + rows.outer;
        for (o, &(first, blocks)) in lay.opens.iter().enumerate() {
            let rws = self.row_run(b, opening + o * l.n_d, l.n_d);
            let s = he.sum(b, e_at + first, blocks, |b, k| {
                let mut acc = b.zero();
                for (&w, yr) in rws.iter().zip(&y) {
                    acc = b.muladd(w, yr[k], acc);
                }
                acc
            });
            let v = b.mul(chunk, s);
            out.push((Use::D(o), v));
        }
        if !l.compress {
            return out;
        }

        // F₁: an image row's 128 elements of 32 coefficients against the
        // first binary digits from an offset of `c1` aligned only at a
        // chunk: the carry's two buckets, then a factor a row.
        let (l1, lr) = (log2(D_F1), log2(D_C * Q_BITS));
        let f1a = geometric(b, &rho[..l1], self.alpha);
        let f1b = geometric(b, &r2[..l1], self.alpha);
        let f1 = b.mul(f1a, f1b);
        let c = lay.c1.start >> l1;
        let (c_hi, c_lo) = (c >> (lr - l1), c & ((1 << (lr - l1)) - 1));
        let carry = shifted(b, &rho[l1..lr], &r2[l1..lr], c_lo);
        let mut hr = High::new(b, &r2[lr..]);
        for ch in 0..rows.chains {
            let (first, rank) = lay.chain(ch);
            let at = c_hi + first / (D_C * Q_BITS);
            let mut s = b.zero();
            for k in 0..rank {
                let h0 = hr.at(b, at + k);
                let mut w = b.mul(carry[0], h0);
                if c_lo > 0 {
                    let h1 = hr.at(b, at + k + 1);
                    w = b.muladd(carry[1], h1, w);
                }
                let e = eq_at(b, &rho[lr..], k);
                s = b.muladd(e, w, s);
            }
            let wr = self.row(b, rows.first_map + ch);
            let v = product(b, &[wr, f1, s]);
            out.push((Use::F1(ch), v));
        }

        // F₂: a chain's 128 elements of 16 coefficients against its second
        // binary digits, every axis aligned.
        let (l2, lc) = (log2(D_F2), log2(D_F1 * Q_BITS));
        let f2a = geometric(b, &rho[..l2], self.alpha);
        let f2b = geometric(b, &r2[..l2], self.alpha);
        let f2c = eq_eval(b, &rho[l2..lc], &r2[l2..lc]);
        let f2d = eq_at(b, &rho[lc..], 0);
        let f2 = product(b, &[f2a, f2b, f2c, f2d]);
        let mut hc = High::new(b, &r2[lc..]);
        let c2 = index(lay.c2, D_F1 * Q_BITS);
        for ch in 0..rows.chains {
            let wr = self.row(b, rows.second_map + ch);
            let h = hc.at(b, c2 + ch);
            let v = product(b, &[wr, f2, h]);
            out.push((Use::F2(ch), v));
        }
        out
    }
}

/// A `B` or `D` view read as runs of `δ` digits (`setup::weight`'s `Runs`):
/// its row `i`'s column `p·δ + u` is the setup's element `i·width + p·δ + u`
/// and the witness's place `p·δ̂ + u`; a run's sum at `a = δ̂·h + s` is
/// `L₀[s]·eq(ρ_{≥6+lp}, h) + L₁[s]·eq(ρ_{≥6+lp}, h + 1)`, the buckets `L_c`
/// formed once.
pub(crate) struct DigitRuns<V> {
    delta: usize,
    lp: usize,
    buckets: Vec<[V; 2]>,
    high: High<V>,
}

impl<V: Copy> DigitRuns<V> {
    pub(crate) fn new<B: Builder<V = V>>(
        b: &mut B,
        rho: &[V],
        r2: &[V],
        delta: usize,
        places: usize,
    ) -> DigitRuns<V> {
        let lp = log2(places);
        let s = eq_table(b, &rho[CH..CH + lp]);
        let w = eq_table(b, &r2[CH..CH + lp]);
        let buckets = (0..places)
            .map(|at| {
                let z = b.zero();
                let mut l = [z, z];
                for (u, &wu) in w[..delta].iter().enumerate() {
                    let x = at + u;
                    l[x >> lp] = b.muladd(s[x & (places - 1)], wu, l[x >> lp]);
                }
                l
            })
            .collect();
        let high = High::new(b, &rho[CH + lp..]);
        DigitRuns {
            delta,
            lp,
            buckets,
            high,
        }
    }

    /// Per row `i < rows` of a view `width` wide, per group of `ys.len()`
    /// consecutive runs, the runs' sums under the chunks' witness weights:
    /// `Σ_y ys[y]·G(i·width + (k·ys.len() + y)·δ)`.
    pub(crate) fn profile<B: Builder<V = V>>(
        &mut self,
        b: &mut B,
        rows: usize,
        width: usize,
        ys: &[V],
    ) -> Vec<Vec<V>> {
        let (s, delta, places) = (ys.len(), self.delta, 1 << self.lp);
        debug_assert!(width.is_multiple_of(s * delta));
        (0..rows)
            .map(|i| {
                let mut out = Vec::with_capacity(width / (s * delta));
                let mut acc = b.zero();
                for p in 0..width / delta {
                    let a = i * width + p * delta;
                    let (h, at) = (a >> self.lp, a & (places - 1));
                    let [l0, l1] = self.buckets[at];
                    let e0 = self.high.at(b, h);
                    let mut g = b.mul(l0, e0);
                    if at + delta > places {
                        let e1 = self.high.at(b, h + 1);
                        g = b.muladd(l1, e1, g);
                    }
                    acc = b.muladd(ys[p % s], g, acc);
                    if p % s == s - 1 {
                        out.push(acc);
                        acc = b.zero();
                    }
                }
                out
            })
            .collect()
    }
}

/// `Σ_{v<2^n} eq(x, v)·eq(y, (o + v) mod 2^n)`, split by the carry
/// `⌊(o + v)/2^n⌋` (`setup::weight`'s `shifted`).
pub(crate) fn shifted<B: Builder>(b: &mut B, x: &[B::V], y: &[B::V], o: usize) -> [B::V; 2] {
    debug_assert!(x.len() == y.len() && o >> x.len() == 0);
    let mut state = [b.one(), b.zero()];
    for (t, (&xt, &yt)) in x.iter().zip(y).enumerate() {
        let ot = (o >> t) & 1;
        let z = b.zero();
        let mut next = [z, z];
        for (carry, &w) in state.iter().enumerate() {
            for v in 0..2 {
                let s = ot + v + carry;
                let bx = side(b, xt, v);
                let by = side(b, yt, s & 1);
                let p = b.mul(bx, by);
                next[s >> 1] = b.muladd(w, p, next[s >> 1]);
            }
        }
        state = next;
    }
    state
}

/// `T(X^ν)` for every `ν < 4m` at `χ`, `|χ| = 2m` (`ring::trace_weights`).
fn trace_weights<B: Builder>(b: &mut B, chi: &[B::V]) -> Vec<B::V> {
    let m = chi.len() / 2;
    let half_iota = b.constant(IOTA * Fp2::from(HALF));
    let z = b.zero();
    let mut out = vec![z; 4 * m];
    for t in 0..m {
        let (a, c) = (chi[t], chi[m + t]);
        out[t] = a;
        let s = b.add(a, c);
        out[t + m] = b.mul(half_iota, s);
        out[t + 2 * m] = c;
        let d = b.sub(c, a);
        out[t + 3 * m] = b.mul(half_iota, d);
    }
    out
}

/// `Σ_x a_x·eq(r, x)` for `a_x = embed_eval(eq(ρ, x), q1, q3)`
/// (`local`'s `embedded`): `(P + P̄)/2 + (q1 − q3)·(P − P̄)·ι/4`,
/// `P = eq(ρ, r)` and `P̄ = eq(ρ̄, r)`, the conjugate by Frobenius.
fn embedded<B: Builder>(b: &mut B, rho: &[B::V], r: &[B::V], q1: B::V, q3: B::V) -> B::V {
    let p = eq_eval(b, rho, r);
    let bars: Vec<B::V> = rho.iter().map(|&x| super::arith::conj(b, x)).collect();
    let pb = eq_eval(b, &bars, r);
    let iota = b.constant(IOTA);
    let d = b.sub(p, pb);
    let di = b.mul(d, iota);
    let half = konst(b, HALF);
    let quarter = konst(b, HALF * HALF);
    let s = b.add(p, pb);
    let first = b.mul(s, half);
    let q = b.sub(q1, q3);
    let qd = b.mul(q, di);
    b.muladd(qd, quarter, first)
}

/// `κ̃(r₂) = γ·eq(r_virt, r₂) + ζ_bin·eq_Ibin(r_virt, r₂)`, the binary
/// segments' chunks summed in closed form (`contract::kappa`).
pub fn kappa<B: Builder>(
    b: &mut B,
    lay: &Layout,
    r_virt: &[B::V],
    r2: &[B::V],
    gamma: B::V,
    zeta: B::V,
) -> B::V {
    let all = eq_eval(b, r_virt, r2);
    let g = b.mul(gamma, all);
    if lay.binary().iter().all(|s| s.len == 0) {
        return g;
    }
    let low = eq_eval(b, &r_virt[..CH], &r2[..CH]);
    let f: Vec<[B::V; 2]> = r_virt[CH..]
        .iter()
        .zip(&r2[CH..])
        .map(|(&x, &y)| {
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
    // `Σ_{c<n} Π_j f_j(c_j)`: per set bit `j` of `n`, the chunks that agree
    // with `n` above `j` and have bit `j` clear.
    let below = |b: &mut B, n: usize| -> B::V {
        if n >> f.len() != 0 {
            return free[f.len()];
        }
        let (mut sum, mut above) = (b.zero(), b.one());
        for j in (0..f.len()).rev() {
            if (n >> j) & 1 == 1 {
                let t = b.mul(above, f[j][0]);
                sum = b.muladd(t, free[j], sum);
                above = b.mul(above, f[j][1]);
            } else {
                above = b.mul(above, f[j][0]);
            }
        }
        sum
    };
    let mut bin = b.zero();
    for s in lay.binary() {
        let hi = below(b, (s.start + s.len) / CHUNK);
        let lo = below(b, s.start / CHUNK);
        let d = b.sub(hi, lo);
        bin = b.add(bin, d);
    }
    let zb = product(b, &[zeta, bin, low]);
    b.add(g, zb)
}
