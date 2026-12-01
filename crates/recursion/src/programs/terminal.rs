//! An opening's terminal and the merges, `docs/spec/recursion.md` §4.3 item
//! 3 and §4.5: `pcs_verify::verify::terminal` (`docs/spec/pcs.md` §7.2,
//! R5–R7) and `pcs_verify::setup::merge` (§7.3) as fixed programs over the
//! builder.
//!
//! ```text
//! TERMINAL   from the last fold's claim, in the batch transcript: its images held to the
//!            successor's chain; the tensor reduction, every partial, the nonce, the
//!            response's lanes, the quotients, α_T, τ_T, σ_T; (159)–(161) at α_T; σ_T's
//!            scan to (ρ_T, s_T); then the merge of the proof's claims, each fold's and
//!            the terminal's, to (ρ*, s*)
//! MERGE      a setup claim (ρ_b, s_b) into the node's running claim (ρ_a, s_a): a fresh
//!            sponge, CLAIM_MERGE [ρ_a, s_a, ρ_b, s_b], then the same merge of the two
//! ```
//!
//! Each is a body, as `opening`'s are: it takes the state as values and
//! reads the proof's messages at the call's data (a [`Cursor`]); the phase
//! programs around it (D6) hold the state in the batch and node blobs.
//! [`run`] runs them natively.
//!
//! **What fixes a program.** `TERMINAL` is a function of its [`Term`]: the
//! schedule's terminal, the last fold's successor class and the number of
//! folds, each a function of the root's class (R10), whatever fixes the
//! root's programs. Its blocks' challenges are coordinates `0..B_term`,
//! drawn at the terminal's own root and nonce. `MERGE` is one program.
//!
//! **The response.** The node reads the lanes encoding (R7) and absorbs the
//! lanes it reads. A lane's `k` fields of `w` bits are hints, each held to
//! `[0, 2Z]`, or to 0 past the last coefficient, and the lane to their
//! recomposition `Σ_i f_i·2^{w·i}`: fields below `2^w` recompose below
//! `2^{k·w} ≤ 2^63 < p`, so the fields that pass are the lane's one
//! decomposition, the `z` weighed is the one the lanes encode, and each lane
//! `unpack_lanes` refuses is refused with its message. `‖z‖²` is summed in
//! the field, where the terminal's parameters keep it below `2^62`.

pub mod run;

use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use pcs_verify::params::{lanes, Method, Schedule, Terminal, NONCES, SETUP_VARS};
use pcs_verify::relation::Layout;
use pcs_verify::verify::{isqrt, log2_ceil};
use verifier_core::VerifyError;

use super::frame::Cursor;
use super::opening::arith::{
    conj, eq_at, eq_eval, eq_table, geometric, horner, konst, log2, pow, replay, HALF, IOTA,
};
use super::opening::{
    absorb_rounds, at_most, block_challenges, chain, challenges, payload, tensor, Claim, Passed,
    CARRY,
};
use crate::builder::{Builder, Class};

// -- classes ------------------------------------------------------------------

/// `pcs_verify::verify::terminal`'s refusals of the terminal's values, by its
/// messages.
const NONCE: Class = VerifyError::Opening("the nonce is out of range");
const LANE: Class = VerifyError::Opening("a response lane has a bit past its fields");
const FIELD: Class = VerifyError::Opening("a response field is above 2Z");
const TAIL: Class = VerifyError::Opening("the last response lane's tail is not zero");
const BOUND: Class = VerifyError::Opening("the terminal response exceeds its bound");
const IMAGES: Class = VerifyError::Opening("the terminal's inner images do not hold at α_T");
const PARTIALS: Class = VerifyError::Opening("the terminal's partials do not hold at α_T");
const EVALUATION: Class = VerifyError::Opening("the terminal evaluation does not match");
const SCAN: Class = VerifyError::Opening("the setup sumcheck does not close");

/// `pcs_verify::setup::merge`'s refusal of its close, a proof's merge's or a
/// node's `MERGE`'s: it runs the same merge (`docs/spec/recursion.md` §4.5).
pub const MERGE: Class = VerifyError::Opening("the merge does not close");

// -- what fixes a program -----------------------------------------------------

/// The terminal class (`docs/spec/recursion.md` §5): the schedule's terminal
/// `tm`, the last fold's successor class `len`, whose `B_term = ⌈len/(d·m)⌉`
/// blocks each have an inner image, a partial and a challenge, and the folds
/// whose setup claims the merge takes before the terminal's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub tm: Terminal,
    pub len: usize,
    pub folds: usize,
}

impl Term {
    /// The terminal of `schedule`, after its last fold.
    pub fn new(schedule: &Schedule) -> Term {
        let last = schedule.folds() - 1;
        Term {
            tm: schedule.terminal.clone(),
            len: Layout::new(&schedule.parts(last)).class(),
            folds: schedule.folds(),
        }
    }

    /// The claim's variables, `log₂ len`: the last fold's `μ`.
    pub fn vars(&self) -> usize {
        log2(self.len)
    }

    /// `B_term`.
    pub fn blocks(&self) -> usize {
        self.len.div_ceil(self.tm.d_a * self.tm.m)
    }

    /// The response's coefficients, `N_z = m·d`.
    pub fn coefficients(&self) -> usize {
        self.tm.m * self.tm.d_a
    }

    /// The response's lanes: `(w, k)`, `params::lanes`' bits a field and
    /// fields a lane, and their count `⌈N_z/k⌉`.
    pub fn lanes(&self) -> (u32, usize, usize) {
        let (w, k) = lanes(self.tm.s_max);
        (w, k, self.coefficients().div_ceil(k))
    }
}

// -- TERMINAL -----------------------------------------------------------------

/// `TERMINAL`'s terminal (`docs/spec/pcs.md` §7.2 items 1–7; paper §8.2):
/// the claim `w̃(point) = value` that `last` passes on, in the batch
/// transcript `sp` after the last fold. It reads the inner images again,
/// held to `last`'s chain of the successor the final fold absorbed and not
/// absorbed twice; then the tensor reduction, every partial, the nonce and
/// the root, the response's lanes, the quotients, `α_T`, `τ_T` and `σ_T`;
/// holds (159) and (160) at `α_T`, then (161), with every block's challenge
/// evaluated at `α_T` once it is drawn (a coordinate that refuses the nonce
/// refuses the call there, after the response, where natively it refuses
/// before); and runs `σ_T`'s scan, its last value held to
/// `s_T·ω̃_T(ρ_T)`. Returns the scan's setup claim `(ρ_T, s_T)`.
///
/// Its data: the images, `B_term` of `n_A·d` lanes; the tensor reduction's
/// four lanes and its rounds; every partial, `d` lanes; the nonce; the
/// response's lanes, then their fields ([`response`]); the `n_A + 1`
/// quotients of `d − 1` lanes; `σ_T`, the scan's rounds and `s_T`.
pub fn terminal<B: Builder>(
    b: &mut B,
    term: &Term,
    sp: &mut B::Sponge,
    last: &Passed<B::V>,
    cur: &mut Cursor,
) -> Claim<B::V> {
    let tm = &term.tm;
    let (d, n_a, blocks) = (tm.d_a, tm.n_a, term.blocks());
    assert_eq!(last.point.len(), term.vars(), "a claim on the successor");
    // The inner images (R6), the final fold's successor, held to its chain.
    let width = n_a * d;
    let images = b.load(cur.take(blocks * width), blocks * width);
    let carried = chain(b, &images);
    b.assert_all_eq(&carried, &last.successor, CARRY);
    // 1. The tensor reduction, to `θ·f̄(ρ)` at `ρ = (ρ_pack, ρ_pos, ρ_blk)`.
    let tr = tensor(b, (d, tm.m), sp, cur, &last.point, last.value);
    // 2. Every block's partial (R6), before the nonce.
    let partials: Vec<Vec<B::V>> = (0..blocks).map(|_| payload(b, sp, cur, d)).collect();
    // 3. The nonce, below `NONCES`, then the root of every block's challenge.
    let nonce = b.append_load(sp, tags::PCS_MESSAGE, cur.take(1), 1)[0];
    b.bound(nonce, NONCES.ilog2(), NONCE);
    let root = b.challenge(sp, tags::PCS_CHALLENGE);
    // 4. The response within its bound, absorbed as its lanes (R7).
    let z = response(b, term, sp, cur);
    // 5. The quotients, `r_k` for each row of (159) then `r_e`, every one
    // absorbed before `α_T`.
    let quotients: Vec<Vec<B::V>> = (0..=n_a).map(|_| payload(b, sp, cur, d - 1)).collect();
    // 6. `α_T`, then the row weights `w_k = eq(τ_T, k)` (R5).
    let alpha = b.challenge(sp, tags::PCS_CHALLENGE);
    let tau = challenges(b, sp, log2_ceil(n_a));
    let w: Vec<B::V> = (0..n_a).map(|k| eq_at(b, &tau, k)).collect();
    // 7. `σ_T`, absorbed before (159) reads it and before its scan's first
    // challenge.
    let sigma = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    // The rows' inputs at `α_T`: `c̃_i(α_T)`, each `z̃_j(α_T)` and
    // `α_T^d + 1`.
    let c: Vec<B::V> = block_challenges(
        b,
        (tm.family, Method::Trace, 1),
        alpha,
        root,
        nonce,
        0,
        blocks,
    )
    .into_iter()
    .map(|(c, _)| c)
    .collect();
    let za: Vec<B::V> = z.chunks(d).map(|zj| horner(b, zj, alpha)).collect();
    let one = b.one();
    let ad = pow(b, alpha, d as u64);
    let wrap = b.add(ad, one);
    // (159): `σ_T = Σ_k w_k·(Σ_i c̃_i·t̃_{i,k} + (α_T^d + 1)·r̃_k)`.
    let mut rows = b.zero();
    for (k, &wk) in w.iter().enumerate() {
        let mut row = b.zero();
        for (i, &ci) in c.iter().enumerate() {
            let at = i * width + k * d;
            let t = horner(b, &images[at..at + d], alpha);
            row = b.muladd(ci, t, row);
        }
        let r = horner(b, &quotients[k], alpha);
        let row = b.muladd(wrap, r, row);
        rows = b.muladd(wk, row, rows);
    }
    b.assert_eq(sigma, rows, IMAGES);
    // (160): `Σ_i c̃_i·ẽ_i = Σ_x ψ̃(a_x)·z̃_x + (α_T^d + 1)·r̃_e`.
    let mut sum = b.zero();
    for (e, &ci) in partials.iter().zip(&c) {
        let t = horner(b, e, alpha);
        sum = b.muladd(ci, t, sum);
    }
    let psi = embedded(b, &tr.rho_pos, &za, alpha, d);
    let re = horner(b, &quotients[n_a], alpha);
    let rhs = b.muladd(wrap, re, psi);
    b.assert_eq(sum, rhs, PARTIALS);
    // (161): `θ·Σ_i eq(ρ_blk, i)·T(e_i)` is the tensor reduction's value.
    let chi = eq_table(b, &tr.rho_pack);
    let weights = trace_weights(b, &chi);
    let eq_blk = eq_table(b, &tr.rho_blk);
    let mut sum = b.zero();
    for (e, &eb) in partials.iter().zip(&eq_blk) {
        let mut te = b.zero();
        for (&x, &wt) in e.iter().zip(&weights) {
            te = b.muladd(wt, x, te);
        }
        sum = b.muladd(eb, te, sum);
    }
    let lhs = b.mul(tr.theta, sum);
    b.assert_eq(lhs, tr.value, EVALUATION);
    // 8. The scan: `σ_T = Σ_p S[p]·ω_T(p)` to the setup claim
    // `S̃(ρ_T) = s_T`, `ω̃_T(ρ_T)` from its three axes.
    let (rounds, rho) = absorb_rounds(b, sp, cur, SETUP_VARS, 2);
    let s = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let fin = replay(b, &rounds, &rho, sigma);
    let weight = weight_at(b, tm, alpha, &w, &za, &rho);
    let expect = b.mul(s, weight);
    b.assert_eq(fin, expect, SCAN);
    Claim { rho, s }
}

/// The response (R7), its lanes absorbed as one message: `z`, coefficient
/// `j` the field `f_j − Z` of its lane, `Z = ⌊√S_max⌋`, held to
/// `‖z‖² ≤ S_max` on the integers. Each lane's `k` fields are hints, after
/// every lane, held as `unpack_lanes` holds them, lane by lane: the lane
/// their recomposition, then each field at most `2Z`, or 0 past the last
/// coefficient; and after every lane, the norm (`verify::response`).
///
/// Its data: the `⌈N_z/k⌉` lanes, then their `k` fields each.
pub fn response<B: Builder>(
    b: &mut B,
    term: &Term,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
) -> Vec<B::V> {
    let n = term.coefficients();
    let (w, k, count) = term.lanes();
    let top = isqrt(term.tm.s_max);
    assert!(
        w as usize * k <= 63 && (n as u128) * top * top < 1 << 62,
        "a lane below 2^63 and a norm below 2^62, which the field sums exactly"
    );
    let packed = b.append_load(sp, tags::PCS_MESSAGE, cur.take(count), count);
    let fields = b.hint(cur.take(count * k), count * k);
    let places: Vec<B::V> = (0..k)
        .map(|i| konst(b, Fp::from_u64(1 << (w as usize * i))))
        .collect();
    let centre = konst(b, Fp::from_u64(top as u64));
    let mut z = Vec::with_capacity(n);
    for (&lane, f) in packed.iter().zip(fields.chunks(k)) {
        let mut acc = f[0];
        for (&fi, &place) in f.iter().zip(&places).skip(1) {
            acc = b.muladd(fi, place, acc);
        }
        b.assert_eq(acc, lane, LANE);
        for &fi in f {
            if z.len() < n {
                at_most(b, fi, 2 * top, FIELD);
                z.push(b.sub(fi, centre));
            } else {
                b.assert_zero(fi, TAIL);
            }
        }
    }
    let mut norm = b.zero();
    for &x in &z {
        norm = b.muladd(x, x, norm);
    }
    at_most(b, norm, term.tm.s_max, BOUND);
    z
}

/// `Σ_x ψ̃(a_x)(α)·z_x`, `a_x = eq(ρ_pos, x)` entering (160) as the ring
/// element `ψ(a_x)`, never the scalar: `ψ̃(a)(α) = a₀ + a₁·(α^{d/4} −
/// α^{3d/4})` for `a = a₀ + a₁·ι` (`ring::embed_eval`). A program has no op
/// that takes a value's coordinates; the conjugate gives them,
/// `a₀ = (a + ā)/2` and `a₁ = (a − ā)·ι/4`, so
/// `ψ̃(a)(α) = (1/2 + K)·a + (1/2 − K)·ā`, `K = ι·(α^{d/4} − α^{3d/4})/4`,
/// and the sum is `(1/2 + K)·Σ_x a_x·z_x + (1/2 − K)·Σ_x ā_x·z_x` with
/// `ā_x = eq(ρ̄_pos, x)`, the Frobenius fixing every bit: one conjugate a
/// coordinate of `ρ_pos`, none an entry.
pub fn embedded<B: Builder>(
    b: &mut B,
    rho_pos: &[B::V],
    z: &[B::V],
    alpha: B::V,
    d: usize,
) -> B::V {
    let quarter = pow(b, alpha, (d / 4) as u64);
    let half = b.mul(quarter, quarter);
    let three = b.mul(half, quarter);
    let e = b.sub(quarter, three);
    let iota_4 = b.constant(IOTA * Fp2::from(HALF * HALF));
    let k = b.mul(iota_4, e);
    let h = konst(b, HALF);
    let plus = b.add(h, k);
    let minus = b.sub(h, k);
    let a = eq_table(b, rho_pos);
    let bars: Vec<B::V> = rho_pos.iter().map(|&r| conj(b, r)).collect();
    let abar = eq_table(b, &bars);
    let (mut sa, mut sb) = (b.zero(), b.zero());
    for ((&x, &y), &zx) in a.iter().zip(&abar).zip(z) {
        sa = b.muladd(x, zx, sa);
        sb = b.muladd(y, zx, sb);
    }
    let t = b.mul(plus, sa);
    b.muladd(minus, sb, t)
}

/// `T(X^ν)` for every `ν < d` at `χ = eq(ρ_pack, ·)`, `ring::trace_weights`:
/// `χ_t`, `ι·(χ_t + χ_{m+t})/2`, `χ_{m+t}` and `ι·(χ_{m+t} − χ_t)/2` at
/// `t`, `t + m`, `t + 2m` and `t + 3m`, `m = |χ|/2`.
pub fn trace_weights<B: Builder>(b: &mut B, chi: &[B::V]) -> Vec<B::V> {
    let m = chi.len() / 2;
    let half_iota = b.constant(IOTA * Fp2::from(HALF));
    let (lo, hi) = chi.split_at(m);
    let mut sums = Vec::with_capacity(m);
    let mut diffs = Vec::with_capacity(m);
    for (&a, &c) in lo.iter().zip(hi) {
        let s = b.add(a, c);
        sums.push(b.mul(half_iota, s));
        let t = b.sub(c, a);
        diffs.push(b.mul(half_iota, t));
    }
    let mut out = Vec::with_capacity(4 * m);
    out.extend_from_slice(lo);
    out.extend(sums);
    out.extend_from_slice(hi);
    out.extend(diffs);
    out
}

/// `ω̃_T(ρ)`, `verify::terminal_weight_at`: the product of its three axes'
/// sums — `Π_b (1 − ρ_b + ρ_b·α^{2^b})` over the low `log₂ d` bits,
/// `Σ_j z̃_j(α)·eq(ρ, j)` over the next `log₂ m` and `Σ_k w_k·eq(ρ, k)` over
/// the rest.
pub fn weight_at<B: Builder>(
    b: &mut B,
    tm: &Terminal,
    alpha: B::V,
    w: &[B::V],
    za: &[B::V],
    rho: &[B::V],
) -> B::V {
    let lo = log2(tm.d_a);
    let mid = lo + log2(tm.m);
    let coef = geometric(b, &rho[..lo], alpha);
    let eq_cols = eq_table(b, &rho[lo..mid]);
    let mut cols = b.zero();
    for (&e, &zj) in eq_cols.iter().zip(za) {
        cols = b.muladd(e, zj, cols);
    }
    let mut rows = b.zero();
    for (k, &wk) in w.iter().enumerate() {
        let e = eq_at(b, &rho[mid..], k);
        rows = b.muladd(wk, e, rows);
    }
    let t = b.mul(coef, cols);
    b.mul(t, rows)
}

// -- the merges ---------------------------------------------------------------

/// The merge of `claims`, each `s` already absorbed in `sp`
/// (`docs/spec/pcs.md` §7.3, `setup::merge`): `ζ`, drawn after every claim;
/// `N` rounds of degree 2, `N` the claims' variable count; `s*`; and the
/// last round's value, from `T* = Σ_j ζ^j·s_j`, held to `s*·W̃_ζ(ρ*)`,
/// `W̃_ζ(ρ*) = Σ_j ζ^j·eq(ρ_j, ρ*)`, both by Horner from the last claim as
/// `setup::merge_target` and `setup::merged_weight` sum them. Returns the
/// merged claim `(ρ*, s*)`. `TERMINAL` ends with it over the proof's claims,
/// each fold's then the terminal's; `MERGE` runs it over two.
///
/// Its data: the rounds, then `s*`.
pub fn merge<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    claims: &[Claim<B::V>],
    cur: &mut Cursor,
) -> Claim<B::V> {
    let n = claims.first().expect("a merge takes a claim").rho.len();
    assert!(
        claims.iter().all(|c| c.rho.len() == n),
        "claims of one variable count"
    );
    let zeta = b.challenge(sp, tags::PCS_CHALLENGE);
    let (rounds, rho) = absorb_rounds(b, sp, cur, n, 2);
    let s = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let (mut target, mut weight) = (b.zero(), b.zero());
    for c in claims.iter().rev() {
        target = b.muladd(target, zeta, c.s);
        let e = eq_eval(b, &c.rho, &rho);
        weight = b.muladd(weight, zeta, e);
    }
    let fin = replay(b, &rounds, &rho, target);
    let expect = b.mul(s, weight);
    b.assert_eq(fin, expect, MERGE);
    Claim { rho, s }
}

/// `MERGE` (`docs/spec/recursion.md` §4.5): the claim `next` merged into the
/// running claim `running`. A fresh sponge absorbs `CLAIM_MERGE`
/// `[ρ_a, s_a, ρ_b, s_b]`, `a` the running claim, then runs [`merge`] of
/// `[running, next]`; the merged claim replaces the running one. The first
/// claim a node takes becomes its running claim with no `MERGE`.
///
/// Its data: the merge's rounds, then `s*`.
pub fn merge_pair<B: Builder>(
    b: &mut B,
    running: &Claim<B::V>,
    next: &Claim<B::V>,
    cur: &mut Cursor,
) -> Claim<B::V> {
    let mut sp = b.fresh();
    let mut xs = Vec::with_capacity(2 * (running.rho.len() + 1));
    for c in [running, next] {
        xs.extend_from_slice(&c.rho);
        xs.push(c.s);
    }
    b.append_ext(&mut sp, tags::CLAIM_MERGE, &xs);
    merge(b, &mut sp, &[running.clone(), next.clone()], cur)
}
