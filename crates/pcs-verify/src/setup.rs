//! The setup's part of a fold's relation (R4, `docs/spec/pcs.md` §4.1, §7.3):
//! its weight `ω` on the setup's coefficients, the scan that proves
//! `σ_S = Σ_p S[p]·ω(p)` down to a claim `S̃(ρ) = s`, and that claim, which
//! the verifier of an opening records and never checks: it merges a proof's
//! claims into one ([`merge`]) and returns that, for whoever acts on the
//! proof to check ([`check_claim`]).
//!
//! At the fused sumcheck's `r₂` a fold's rows weigh the witness by
//! `m_{τ₁}(r₂) = m_local(r₂) + σ_S` (162). `σ_S` is every term [`terms`] tags
//! as a setup term — each group's `A` on its response, each outer slice's `B`
//! on its blocks' images, each opening slice's `D` on its partials and, with
//! compression, `F₁` and `F₂` on every chain — each a view entry at `α` times
//! its scale, under its row's `τ₁`-weight, against `eq(r₂, ·)`. A view entry
//! at `α` is `Σ_ℓ S[at + ℓ]·α^ℓ`, so `σ_S` is linear in the setup:
//! `σ_S = Σ_p S[p]·ω(p)`, `ω(p)` the sum over every use of coefficient `p`, at
//! `ℓ` into its entry, of the entry's column weight times `α^ℓ`. `ω` is fixed
//! by `τ₁`, `α`, `r₂` and the layout, and lies in the first
//! [`crate::params::SETUP_LEN`] coefficients (§5). Akita-G's verifier reads
//! the setup and computes `σ_S` itself ([`sigma_direct`], §9).
//!
//! The verifier takes `σ_S` from the prover, absorbs it, holds the fused
//! check to it, and runs the scan: [`SETUP_VARS`] rounds of degree 2 for
//! `Σ_x S̃(x)·ω̃(x)`, then `s`, the last round's value held to `s·ω̃(ρ)`. It
//! evaluates `ω̃(ρ)` from the rows' public inputs alone ([`weight_at`]) and
//! reads no setup coefficient. The claim `S̃(ρ) = s` it leaves holds the
//! scan, and so the fold, to the setup only once it is checked against the
//! prefix ([`setup_eval`], §7.3).
//!
//! The merge (C4, §7.3), at the terminal's end, draws `ζ` after every claim's
//! `s` and proves `Σ_j ζ^j·s_j = Σ_x S̃(x)·W̃_ζ(x)`, `W̃_ζ = Σ_j ζ^j·eq(ρ_j, ·)`,
//! by one more sumcheck of [`SETUP_VARS`] rounds, down to one claim
//! `S̃(ρ*) = s*`: if a merged claim is false, `(ρ*, s*)` is true with
//! probability at most `(J + 43)/|E|` (packet (C4.1)). The merge and the
//! claim's check are written over the claims' variable count `N`, which is
//! [`SETUP_VARS`] in every proof and small under test.

use alloc::vec;
use alloc::vec::Vec;

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use poly::{eq_eval, eq_table};
use transcript::Transcript;

use crate::params::{SETUP_LEN, SETUP_VARS};
use crate::proof::{Merge, Scan};
use crate::relation::{terms, Kind, Public};
use crate::ring::{eval, powers};
use crate::verify::{absorb_rounds, check, replay, Contraction, Error};

/// A setup claim (`docs/spec/pcs.md` §7.3): `S̃(ρ) = s`, `S̃` the setup
/// prefix's multilinear extension over `N` variables — [`SETUP_VARS`], every
/// proof's — variable `j` bit `j` of a coefficient's index. A claim of fewer
/// variables is one on the prefix's first `2^N` coefficients, what the merge
/// and the check are run on under test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetupClaim<const N: usize = SETUP_VARS> {
    pub rho: [Fp2; N],
    pub s: Fp2,
}

/// `ω`, the setup's weight in a fold's rows at `r₂` under the row weights
/// `eq_rows` (`docs/spec/pcs.md` §4.1): every setup term of [`terms`] — its
/// scale times its chunk's pattern against `eq(r₂, ·)`, under its row's
/// weight — summed into its view entry's column weight, and each entry's
/// spread over its `d` coefficients as `α^ℓ`; overlapping views add, and `ω`
/// ends with the longest view. A view's column is its witness place as
/// [`terms`] maps it, `p·δ̂ + u` for column `p·δ + u`. Reads no setup: the
/// reference every evaluation of `ω̃` is held to.
pub fn weight_dense(p: &Public, eq_rows: &[Fp2], r2: &[Fp2]) -> Vec<Fp2> {
    let views = columns(p, eq_rows, r2);
    let len = views.iter().map(|((n, m, d), _)| n * m * d).max();
    let alpha = powers(p.alpha, views.iter().map(|(k, _)| k.2).max().unwrap_or(0));
    let mut omega = vec![Fp2::ZERO; len.unwrap_or(0)];
    for ((_, _, d), columns) in &views {
        for (e, &c) in columns.iter().enumerate() {
            if c != Fp2::ZERO {
                for (o, &a) in omega[e * d..(e + 1) * d].iter_mut().zip(&alpha) {
                    *o += c * a;
                }
            }
        }
    }
    omega
}

/// `σ_S` read from the setup, `p.setup` (Akita-G's direct mode,
/// `docs/spec/pcs.md` §9): each view entry at `α`, once a distinct view,
/// against its column weight, the weights [`weight_dense`] spreads.
pub fn sigma_direct(p: &Public, eq_rows: &[Fp2], r2: &[Fp2]) -> Fp2 {
    let views = columns(p, eq_rows, r2);
    let alpha = powers(p.alpha, views.iter().map(|(k, _)| k.2).max().unwrap_or(0));
    let mut sigma = Fp2::ZERO;
    for ((_, _, d), columns) in &views {
        for (e, &c) in columns.iter().enumerate().filter(|(_, &c)| c != Fp2::ZERO) {
            sigma += c * eval(&p.setup[e * d..(e + 1) * d], &alpha);
        }
    }
    sigma
}

/// Per distinct setup view `(rows, width, d)`, every entry's column weight:
/// each setup term of [`terms`], its scale times its chunk's pattern against
/// `eq(r₂, ·)` under its row's weight, summed into its entry.
fn columns(p: &Public, eq_rows: &[Fp2], r2: &[Fp2]) -> Vec<((usize, usize, usize), Vec<Fp2>)> {
    // Each chunk under its pattern at r₂, as the walk weighs it.
    let chunks = Contraction::new(p, None, r2);
    // Per distinct view, `(rows, width, d)`: every entry's column weight.
    let mut views: Vec<((usize, usize, usize), Vec<Fp2>)> = Vec::new();
    terms(p, &mut |row, chunk, pat, w, kind| {
        if let Kind::Setup(e) = kind {
            let v = match views.iter().position(|(k, _)| *k == e.view) {
                Some(v) => v,
                None => {
                    let (rows, width, _) = e.view;
                    views.push((e.view, vec![Fp2::ZERO; rows * width]));
                    views.len() - 1
                }
            };
            views[v].1[e.index()] += eq_rows[row] * w * chunks.at(chunk, pat);
        }
    });
    views
}

mod weight;

pub use weight::{weights, Use};

/// `ω̃(ρ)` (`docs/spec/pcs.md` §4.2): every use's part from its factors
/// ([`weights`]), reading no setup coefficient and forming no table of the
/// setup's length. [`weight_dense`]'s table, extended at `ρ`, is its
/// reference.
pub fn weight_at(p: &Public, eq_rows: &[Fp2], r2: &[Fp2], rho: &[Fp2]) -> Fp2 {
    let mut total = Fp2::ZERO;
    weights(p, eq_rows, r2, rho, &mut |_, w| total += w);
    total
}

/// The multilinear extension at `point` of `table`, zero past its end:
/// variable `j` is bit `j` of an index, folded lowest first.
pub fn extension(mut table: Vec<Fp2>, point: &[Fp2]) -> Fp2 {
    debug_assert!(table.len() <= 1 << point.len(), "a table in the cube");
    for &r in point {
        let half = table.len().div_ceil(2);
        for i in 0..half {
            let lo = table[2 * i];
            let hi = table.get(2 * i + 1).copied().unwrap_or(Fp2::ZERO);
            table[i] = lo + r * (hi - lo);
        }
        table.truncate(half);
    }
    table.first().copied().unwrap_or(Fp2::ZERO)
}

/// `S̃(point)` (`docs/spec/pcs.md` §7.3): the setup prefix's extension, every
/// coefficient from `2^point.len()` on ignored and every one past `prefix`
/// zero. `2^n` multiply-adds: a half table of `eq` against each run of the
/// prefix, the other half against the runs' sums.
pub fn setup_eval(prefix: &[Fp], point: &[Fp2]) -> Fp2 {
    let n = point.len();
    let s = &prefix[..prefix.len().min(1 << n)];
    let (lo, hi) = (eq_table(&point[..n / 2]), eq_table(&point[n / 2..]));
    s.chunks(lo.len())
        .zip(&hi)
        .fold(Fp2::ZERO, |acc, (run, &h)| acc + h * dot(run, &lo))
}

/// `Σ_i x_i·w_i` for base `x` and extension `w`: each coordinate's 128-bit
/// products summed with their carries out of 128 bits counted, a carry being
/// `2^128 ≡ 59² = 3481`, and reduced once.
fn dot(x: &[Fp], w: &[Fp2]) -> Fp2 {
    let mut acc = [(0u128, 0u64); 2];
    for (&a, w) in x.iter().zip(w) {
        let a = a.to_u64() as u128;
        for (lane, c) in acc.iter_mut().zip([w.c0, w.c1]) {
            let (s, carry) = lane.0.overflowing_add(a * c.to_u64() as u128);
            *lane = (s, lane.1 + carry as u64);
        }
    }
    let r = |(s, k): (u128, u64)| Fp::from_u128(s) + Fp::from_u64(3481 * k);
    Fp2 {
        c0: r(acc[0]),
        c1: r(acc[1]),
    }
}

/// Absorb a scan's `σ`, which the check before its sumcheck reads, and return
/// it (`docs/spec/pcs.md` §4.1): `σ` is fixed before the first round's
/// challenge.
pub fn sigma(t: &mut Transcript, p: &Scan) -> Fp2 {
    t.append_ext(PCS_MESSAGE, &[p.sigma]);
    p.sigma
}

/// Verify a scan whose `σ` the transcript has absorbed ([`sigma`],
/// `docs/spec/pcs.md` §4.1): its [`SETUP_VARS`] rounds of degree 2 from `σ`,
/// round `j` binding variable `j`, each absorbed before its challenge; then
/// `s`, absorbed; and the last round's value held to `s·ω̃(ρ)`, `weight`
/// giving `ω̃` at the rounds' point `ρ`. Returns the setup claim `(ρ, s)`,
/// unchecked.
pub fn scan(
    t: &mut Transcript,
    p: &Scan,
    weight: impl FnOnce(&[Fp2]) -> Fp2,
) -> Result<SetupClaim, Error> {
    check(
        p.rounds.len() == SETUP_VARS,
        "the setup sumcheck has the wrong rounds",
    )?;
    let point = absorb_rounds(t, &p.rounds, 2)?;
    t.append_ext(PCS_MESSAGE, &[p.s]);
    let rho: [Fp2; SETUP_VARS] = core::array::from_fn(|j| point[j]);
    let fin = replay(&p.rounds, &rho, p.sigma);
    check(
        fin == p.s * weight(&rho),
        "the setup sumcheck does not close",
    )?;
    Ok(SetupClaim { rho, s: p.s })
}

/// The merge's target `T* = Σ_{j<J} ζ^j·s_j` (`docs/spec/pcs.md` §7.3),
/// `claims` in transcript order.
pub fn merge_target<const N: usize>(claims: &[SetupClaim<N>], zeta: Fp2) -> Fp2 {
    claims
        .iter()
        .rev()
        .fold(Fp2::ZERO, |acc, c| acc * zeta + c.s)
}

/// `W̃_ζ(x) = Σ_{j<J} ζ^j·Π_{i<N}(ρ_{j,i}·x_i + (1 − ρ_{j,i})·(1 − x_i))`
/// (`docs/spec/pcs.md` §7.3), `claims` in transcript order: `N` products a
/// claim, variable `i` bit `i` of an index, as in the scans, the merge's
/// rounds and [`setup_eval`].
pub fn merged_weight<const N: usize>(claims: &[SetupClaim<N>], zeta: Fp2, x: &[Fp2; N]) -> Fp2 {
    claims
        .iter()
        .rev()
        .fold(Fp2::ZERO, |acc, c| acc * zeta + eq_eval(&c.rho, x))
}

/// Verify the merge `p` of `claims`, every setup claim of a proof in
/// transcript order, each `s` already absorbed by its scan
/// (`docs/spec/pcs.md` §7.3): `ζ`, drawn after every claim; the target
/// `T* = Σ_j ζ^j·s_j`; `N` rounds of degree 2 for `Σ_x S̃(x)·W̃_ζ(x)`, round
/// `j` binding variable `j`, each absorbed before its challenge; then `s*`,
/// absorbed; and the last round's value held to `s*·W̃_ζ(ρ*)`. Returns the
/// merged claim `(ρ*, s*)`, unchecked ([`check_claim`]).
pub fn merge<const N: usize>(
    t: &mut Transcript,
    claims: &[SetupClaim<N>],
    p: &Merge,
) -> Result<SetupClaim<N>, Error> {
    check(!claims.is_empty(), "the merge has no claim")?;
    check(p.rounds.len() == N, "the merge has the wrong rounds")?;
    let zeta = t.challenge(PCS_CHALLENGE);
    let point = absorb_rounds(t, &p.rounds, 2)?;
    t.append_ext(PCS_MESSAGE, &[p.s]);
    let rho: [Fp2; N] = core::array::from_fn(|j| point[j]);
    let fin = replay(&p.rounds, &rho, merge_target(claims, zeta));
    check(
        fin == p.s * merged_weight(claims, zeta, &rho),
        "the merge does not close",
    )?;
    Ok(SetupClaim { rho, s: p.s })
}

/// Check `claim` against the prefix it is on (`docs/spec/pcs.md` §7.3):
/// `S̃(ρ) = s` by [`setup_eval`], `2^N` multiply-adds. It reads the fixed
/// prefix and the claim alone and draws no challenge, so it may run at any
/// time after the claim is fixed; an opening is accepted only with it, on
/// the claim [`crate::verify()`] returns (`docs/spec/proof.md` §6, step 12).
/// `prefix` is the one the claims were made over: a key's setup, its first
/// [`SETUP_LEN`] coefficients. A prefix of any other length is refused, for
/// [`setup_eval`] reads a coefficient past a short one as zero.
pub fn check_claim<const N: usize>(prefix: &[Fp], claim: &SetupClaim<N>) -> Result<(), Error> {
    check(
        prefix.len() == SETUP_LEN,
        "the setup prefix has the wrong length",
    )?;
    check(
        setup_eval(prefix, &claim.rho) == claim.s,
        "the setup claim does not hold",
    )
}
