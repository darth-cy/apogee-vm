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
//! **The response shared** (`docs/spec/recursion.md` §6.4 item 2). The
//! node's `TERMINAL` is [`split`]: it absorbs the response's lanes and reads
//! none, hands the transcript's state before and after them to the walk
//! that checks them (`programs::response`), and computes every check after
//! the response, and with [`merge_split`] the proof's merge's, to a value
//! the walk's end holds, in `verify`'s order. [`terminal`] is the whole
//! terminal in one body, the reference the walk is held to.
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
use transcript::RATE;
use verifier_core::VerifyError;

use super::frame::Cursor;
use super::opening::arith::{
    conj, eq_at, eq_eval, eq_table, geometric, horner, konst, log2, pow, replay, HALF, IOTA,
};
use super::opening::{
    absorb_rounds, at_most, block_challenges, challenges, payload, tensor, Claim, Passed,
    Successor, Traced, CARRY, SUCCESSOR_AT,
};
use super::response::{self, Deferred, Walk};
use crate::builder::{Builder, Class, Lane, Saved};

// -- classes ------------------------------------------------------------------

/// `pcs_verify::verify::terminal`'s refusals of the terminal's values, by its
/// messages.
const NONCE: Class = VerifyError::Opening("the nonce is out of range");
pub const LANE: Class = VerifyError::Opening("a response lane has a bit past its fields");
pub const FIELD: Class = VerifyError::Opening("a response field is above 2Z");
pub const TAIL: Class = VerifyError::Opening("the last response lane's tail is not zero");
pub const BOUND: Class = VerifyError::Opening("the terminal response exceeds its bound");
pub const IMAGES: Class = VerifyError::Opening("the terminal's inner images do not hold at α_T");
pub const PARTIALS: Class = VerifyError::Opening("the terminal's partials do not hold at α_T");
pub const EVALUATION: Class = VerifyError::Opening("the terminal evaluation does not match");
pub const SCAN: Class = VerifyError::Opening("the setup sumcheck does not close");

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

/// What the terminal reads before its response (`docs/spec/pcs.md` §7.2
/// items 1–3): the inner images, held to the successor's chain; the tensor
/// reduction; every block's partial; the nonce and the root.
struct Before<V> {
    images: Vec<V>,
    traced: Traced<V>,
    partials: Vec<Vec<V>>,
    nonce: V,
    root: V,
}

/// Items 1–3, in the batch transcript `sp` after the last fold, on the claim
/// `last` passes on.
fn before<B: Builder>(
    b: &mut B,
    term: &Term,
    sp: &mut B::Sponge,
    last: &Passed<B::V>,
    cur: &mut Cursor,
) -> Before<B::V> {
    let tm = &term.tm;
    let (d, n_a, blocks) = (tm.d_a, tm.n_a, term.blocks());
    assert_eq!(last.point.len(), term.vars(), "a claim on the successor");
    // The inner images (R6), the final fold's successor: absorbed from the
    // transcript's state before its messages, as the fold absorbed them, and
    // held to its state after them.
    let width = n_a * d;
    let Successor::States(before, after) = &last.successor else {
        panic!("the terminal reads the final fold's successor as its states")
    };
    let mut s = b.restore(&Saved {
        lanes: *before,
        absorbed: SUCCESSOR_AT.0,
        squeezed: SUCCESSOR_AT.1,
    });
    let at = cur.take(blocks * width);
    let mut images = Vec::with_capacity(blocks * width);
    for i in 0..blocks {
        images.extend(b.append_load(&mut s, tags::PCS_MESSAGE, at.lane(i * width), width));
    }
    let state = b.save(s);
    b.assert_all_eq(&state.lanes, after, CARRY);
    // 1. The tensor reduction, to `θ·f̄(ρ)` at `ρ = (ρ_pack, ρ_pos, ρ_blk)`.
    let traced = tensor(b, (d, tm.m), sp, cur, &last.point, last.value);
    // 2. Every block's partial (R6), before the nonce.
    let partials: Vec<Vec<B::V>> = (0..blocks).map(|_| payload(b, sp, cur, d)).collect();
    // 3. The nonce, below `NONCES`, then the root of every block's challenge.
    let nonce = b.append_load(sp, tags::PCS_MESSAGE, cur.take(1), 1)[0];
    b.bound(nonce, NONCES.ilog2(), NONCE);
    let root = b.challenge(sp, tags::PCS_CHALLENGE);
    Before {
        images,
        traced,
        partials,
        nonce,
        root,
    }
}

/// What the terminal reads after its response (items 5–7): the quotients,
/// `α_T`, the row weights, `σ_T`; and the blocks' challenges at `α_T` and
/// `α_T^d + 1`.
struct After<V> {
    quotients: Vec<Vec<V>>,
    alpha: V,
    w: Vec<V>,
    sigma: V,
    c: Vec<V>,
    wrap: V,
}

/// Items 5–7, then every block's challenge evaluated at `α_T`, a coordinate
/// that refuses the nonce refusing the call.
fn after<B: Builder>(
    b: &mut B,
    term: &Term,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
    root: B::V,
    nonce: B::V,
) -> After<B::V> {
    let tm = &term.tm;
    let (d, n_a) = (tm.d_a, tm.n_a);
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
    // The rows' inputs at `α_T`: `c̃_i(α_T)` and `α_T^d + 1`.
    let c: Vec<B::V> = block_challenges(
        b,
        (tm.family, Method::Trace, 1),
        alpha,
        root,
        nonce,
        0,
        term.blocks(),
    )
    .into_iter()
    .map(|(c, _)| c)
    .collect();
    let one = b.one();
    let ad = pow(b, alpha, d as u64);
    let wrap = b.add(ad, one);
    After {
        quotients,
        alpha,
        w,
        sigma,
        c,
        wrap,
    }
}

/// (159)'s right side: `Σ_k w_k·(Σ_i c̃_i·t̃_{i,k} + (α_T^d + 1)·r̃_k)`.
fn rows<B: Builder>(b: &mut B, term: &Term, images: &[B::V], a: &After<B::V>) -> B::V {
    let (d, n_a) = (term.tm.d_a, term.tm.n_a);
    let width = n_a * d;
    let mut rows = b.zero();
    for (k, &wk) in a.w.iter().enumerate() {
        let mut row = b.zero();
        for (i, &ci) in a.c.iter().enumerate() {
            let at = i * width + k * d;
            let t = horner(b, &images[at..at + d], a.alpha);
            row = b.muladd(ci, t, row);
        }
        let r = horner(b, &a.quotients[k], a.alpha);
        let row = b.muladd(a.wrap, r, row);
        rows = b.muladd(wk, row, rows);
    }
    rows
}

/// (160)'s left side, `Σ_i c̃_i·ẽ_i(α_T)`, and `r̃_e(α_T)`.
fn partial_sums<B: Builder>(b: &mut B, pre: &Before<B::V>, a: &After<B::V>) -> (B::V, B::V) {
    let mut sum = b.zero();
    for (e, &ci) in pre.partials.iter().zip(&a.c) {
        let t = horner(b, e, a.alpha);
        sum = b.muladd(ci, t, sum);
    }
    let re = horner(b, a.quotients.last().expect("r_e"), a.alpha);
    (sum, re)
}

/// (161)'s left side, `θ·Σ_i eq(ρ_blk, i)·T(e_i)`.
fn evaluation<B: Builder>(b: &mut B, pre: &Before<B::V>) -> B::V {
    let tr = &pre.traced;
    let chi = eq_table(b, &tr.rho_pack);
    let weights = trace_weights(b, &chi);
    let eq_blk = eq_table(b, &tr.rho_blk);
    let mut sum = b.zero();
    for (e, &eb) in pre.partials.iter().zip(&eq_blk) {
        let mut te = b.zero();
        for (&x, &wt) in e.iter().zip(&weights) {
            te = b.muladd(wt, x, te);
        }
        sum = b.muladd(eb, te, sum);
    }
    b.mul(tr.theta, sum)
}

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
/// The whole terminal in one body, the response with it: the node's
/// `TERMINAL` is [`split`], its response a walk of its own.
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
    let d = tm.d_a;
    let pre = before(b, term, sp, last, cur);
    // 4. The response within its bound, absorbed as its lanes (R7).
    let z = response(b, term, sp, cur);
    let a = after(b, term, sp, cur, pre.root, pre.nonce);
    let za: Vec<B::V> = z.chunks(d).map(|zj| horner(b, zj, a.alpha)).collect();
    // (159): `σ_T = Σ_k w_k·(Σ_i c̃_i·t̃_{i,k} + (α_T^d + 1)·r̃_k)`.
    let rows = rows(b, term, &pre.images, &a);
    b.assert_eq(a.sigma, rows, IMAGES);
    // (160): `Σ_i c̃_i·ẽ_i = Σ_x ψ̃(a_x)·z̃_x + (α_T^d + 1)·r̃_e`.
    let (sum, re) = partial_sums(b, &pre, &a);
    let psi = embedded(b, &pre.traced.rho_pos, &za, a.alpha, d);
    let rhs = b.muladd(a.wrap, re, psi);
    b.assert_eq(sum, rhs, PARTIALS);
    // (161): `θ·Σ_i eq(ρ_blk, i)·T(e_i)` is the tensor reduction's value.
    let lhs = evaluation(b, &pre);
    b.assert_eq(lhs, pre.traced.value, EVALUATION);
    // 8. The scan: `σ_T = Σ_p S[p]·ω_T(p)` to the setup claim
    // `S̃(ρ_T) = s_T`, `ω̃_T(ρ_T)` from its three axes.
    let (rounds, rho) = absorb_rounds(b, sp, cur, SETUP_VARS, 2);
    let s = b.append_load_ext(sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let fin = replay(b, &rounds, &rho, a.sigma);
    let weight = weight_at(b, tm, a.alpha, &a.w, &za, &rho);
    let expect = b.mul(s, weight);
    b.assert_eq(fin, expect, SCAN);
    Claim { rho, s }
}

/// What the node's `TERMINAL` hands the response's walk
/// (`docs/spec/recursion.md` §6.4 item 2): the terminal's setup claim, the
/// walk's state at its start, and the checks it defers to the walk's end,
/// the proof's merge's among them once the phase program has run it
/// ([`merge_split`]; until then 0, and the claim the terminal's).
#[derive(Clone, Debug)]
pub struct Split<V> {
    pub claim: Claim<V>,
    pub walk: Walk<V>,
    pub deferred: Deferred<V>,
}

/// The node's `TERMINAL` (`docs/spec/recursion.md` §6.4 item 2): the
/// terminal's messages as [`terminal`] reads them, its response's lanes
/// absorbed where they lie and none read, so that a walk of fixed programs
/// that every tail of `k` fields a lane shares checks them
/// (`programs::response`). The transcript's state before the lanes, after
/// their message's frame, starts the walk, and its state after them is the
/// one the walk's end holds its own to.
///
/// Every check `verify::terminal` makes after the response — (159), (160),
/// (161), the scan — is computed to a value and deferred to the walk's end,
/// so the node refuses in `verify`'s order: the response's fields and its
/// norm, then these. A coordinate that refuses the nonce is refused here,
/// before the response, as natively. `sp` is taken and the transcript after
/// the scan returned, for the proof's merge.
///
/// Its data: [`terminal`]'s, but the response's fields.
pub fn split<B: Builder>(
    b: &mut B,
    term: &Term,
    mut sp: B::Sponge,
    last: &Passed<B::V>,
    cur: &mut Cursor,
) -> (Split<B::V>, B::Sponge) {
    let tm = &term.tm;
    let d = tm.d_a;
    let (w_bits, k, count) = term.lanes();
    let top = isqrt(tm.s_max);
    assert!(
        d == response::CHUNK && tm.m <= 1 << response::BITS,
        "a terminal's ring is a chunk, its chunks at most 2^12"
    );
    assert!(
        w_bits as usize * k <= 63
            && 2 * top < 1 << 32
            && (term.coefficients() as u128) * top * top < 1 << 62,
        "a lane below 2^63, a field below 2^32 and a norm below 2^62, which the field sums exactly"
    );
    let pre = before(b, term, &mut sp, last, cur);
    // 4. The response's lanes, absorbed where they lie: the transcript
    // before them, after their frame, is the walk's to start from, and
    // after them the walk's to end at.
    b.begin(
        &mut sp,
        tags::PCS_MESSAGE,
        Lane::Const(Fp::from_u64(count as u64)),
    );
    let start = b.save(sp);
    let mut sp = b.restore(&start);
    b.absorb_ram(&mut sp, cur.take(count), count);
    let end = b.save(sp);
    let mut sp = b.restore(&end);
    let a = after(b, term, &mut sp, cur, pre.root, pre.nonce);

    // Every check after the response, to a value.
    let rows = rows(b, term, &pre.images, &a);
    let images = b.sub(a.sigma, rows);
    let (sum, re) = partial_sums(b, &pre, &a);
    let wre = b.mul(a.wrap, re);
    let partials = b.sub(sum, wre);
    let (plus, minus) = embed_factors(b, a.alpha, d);
    let lhs = evaluation(b, &pre);
    let evaluation = b.sub(lhs, pre.traced.value);
    // 8. The scan's messages; its last check `fin = s·coef·cols·rows`,
    // `cols` the walk's.
    let (rounds, rho) = absorb_rounds(b, &mut sp, cur, SETUP_VARS, 2);
    let s = b.append_load_ext(&mut sp, tags::PCS_MESSAGE, cur.take(2), 1)[0];
    let fin = replay(b, &rounds, &rho, a.sigma);
    let (coef, rws) = weight_parts(b, tm, a.alpha, &a.w, &rho);
    let sc = b.mul(s, coef);
    let scale = b.mul(sc, rws);

    // The walk's start: its points, `ρ_pos`, its conjugate and the scan's
    // columns' coordinates, each padded with zeros to twelve.
    let z = b.zero();
    let pad = |xs: &[B::V]| -> [B::V; response::BITS] {
        core::array::from_fn(|j| xs.get(j).copied().unwrap_or(z))
    };
    let rho_pos = &pre.traced.rho_pos;
    let bars: Vec<B::V> = rho_pos.iter().map(|&r| conj(b, r)).collect();
    let lo = log2(d);
    let cols = &rho[lo..lo + log2(tm.m)];
    let walk = Walk {
        chunk: z,
        sponge: core::array::from_fn(|j| match j {
            0 => b.base(start.absorbed.into()),
            _ => start.lanes[j - 1],
        }),
        alpha: a.alpha,
        centre: konst(b, Fp::from_u64(top as u64)),
        points: [pad(rho_pos), pad(&bars), pad(cols)],
        sums: [z; response::FORMS],
        norm: z,
        deferred: [z; RATE],
    };
    let claim = Claim { rho, s };
    let deferred = Deferred {
        after: end.lanes,
        s_max: konst(b, Fp::from_u64(tm.s_max as u64)),
        images,
        partials,
        plus,
        minus,
        evaluation,
        fin,
        scale,
        merge: z,
        claim: claim.clone(),
    };
    (
        Split {
            claim,
            walk,
            deferred,
        },
        sp,
    )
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
    let (plus, minus) = embed_factors(b, alpha, d);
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

/// [`embedded`]'s two factors, `1/2 + K` and `1/2 − K`,
/// `K = ι·(α^{d/4} − α^{3d/4})/4`: the sum is `(1/2 + K)·Σ_x a_x·z_x +
/// (1/2 − K)·Σ_x ā_x·z_x`.
pub fn embed_factors<B: Builder>(b: &mut B, alpha: B::V, d: usize) -> (B::V, B::V) {
    let quarter = pow(b, alpha, (d / 4) as u64);
    let half = b.mul(quarter, quarter);
    let three = b.mul(half, quarter);
    let e = b.sub(quarter, three);
    let iota_4 = b.constant(IOTA * Fp2::from(HALF * HALF));
    let k = b.mul(iota_4, e);
    let h = konst(b, HALF);
    let plus = b.add(h, k);
    let minus = b.sub(h, k);
    (plus, minus)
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
    let (coef, rows) = weight_parts(b, tm, alpha, w, rho);
    let eq_cols = eq_table(b, &rho[lo..mid]);
    let mut cols = b.zero();
    for (&e, &zj) in eq_cols.iter().zip(za) {
        cols = b.muladd(e, zj, cols);
    }
    let t = b.mul(coef, cols);
    b.mul(t, rows)
}

/// `ω̃_T(ρ)`'s two axes that read no response: the coefficients',
/// `Π_b (1 − ρ_b + ρ_b·α^{2^b})` over the low `log₂ d` bits, and the rows',
/// `Σ_k w_k·eq(ρ, k)` over the bits past the columns'.
pub fn weight_parts<B: Builder>(
    b: &mut B,
    tm: &Terminal,
    alpha: B::V,
    w: &[B::V],
    rho: &[B::V],
) -> (B::V, B::V) {
    let lo = log2(tm.d_a);
    let mid = lo + log2(tm.m);
    let coef = geometric(b, &rho[..lo], alpha);
    let mut rows = b.zero();
    for (k, &wk) in w.iter().enumerate() {
        let e = eq_at(b, &rho[mid..], k);
        rows = b.muladd(wk, e, rows);
    }
    (coef, rows)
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
    let (claim, fin, expect) = merge_parts(b, sp, claims, cur);
    b.assert_eq(fin, expect, MERGE);
    claim
}

/// [`merge`], its last check deferred: the merged claim and `fin − expect`,
/// which the node's response walk holds to 0 at its end, after the
/// terminal's checks, as `verify` merges after the terminal
/// (`docs/spec/recursion.md` §6.4 item 2).
pub fn merge_split<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    claims: &[Claim<B::V>],
    cur: &mut Cursor,
) -> (Claim<B::V>, B::V) {
    let (claim, fin, expect) = merge_parts(b, sp, claims, cur);
    let d = b.sub(fin, expect);
    (claim, d)
}

/// The merge's messages and its last check's two sides.
fn merge_parts<B: Builder>(
    b: &mut B,
    sp: &mut B::Sponge,
    claims: &[Claim<B::V>],
    cur: &mut Cursor,
) -> (Claim<B::V>, B::V, B::V) {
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
    (Claim { rho, s }, fin, expect)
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
