//! The prover's scans and merge (R4, C4, `docs/spec/pcs.md` §4.1, §7.3, §8):
//! `σ = Σ_p S[p]·ω(p)` over the setup prefix the prover holds, and the setup
//! sumcheck over the two tables `S` and `ω` down to `s = S̃(ρ)`; then, at the
//! terminal's end, the merge of every claim the scans left, the same sumcheck
//! over `S` and `W_ζ = Σ_j ζ^j·eq(ρ_j, ·)`, down to `s* = S̃(ρ*)`. A fold's
//! weight `ω` is `pcs_verify::setup::weight_dense`, formed densely from the
//! rows' public inputs; `pcs_verify::setup` is the verifier's half.

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs_verify::params::{SETUP_LEN, SETUP_VARS};
use pcs_verify::proof::{Merge, Scan};
use pcs_verify::setup::SetupClaim;
use poly::eq_table;
use rayon::prelude::*;
use transcript::Transcript;

use crate::sumcheck::{prove as sumcheck, Table};

/// `Σ_p S[p]·ω(p)` over `ω`'s entries, `S` the prefix.
pub fn sigma(prefix: &[Fp], omega: &[Fp2]) -> Fp2 {
    omega
        .par_iter()
        .zip(prefix)
        .map(|(&w, &s)| w * s)
        .reduce(|| Fp2::ZERO, |a, b| a + b)
}

/// Prove the scan of `omega` over `setup`'s first [`SETUP_LEN`] coefficients
/// (`docs/spec/pcs.md` §4.1): `σ`, absorbed; [`SETUP_VARS`] rounds of degree 2
/// for `Σ_x S̃(x)·ω̃(x)`, round `j` binding variable `j`, each absorbed before
/// its challenge; then `s = S̃(ρ)`, absorbed. Returns the scan and its claim.
pub fn scan(t: &mut Transcript, setup: &[Fp], omega: Vec<Fp2>) -> (Scan, SetupClaim) {
    let prefix = &setup[..setup.len().min(SETUP_LEN)];
    debug_assert!(omega.len() <= prefix.len(), "ω lies in the prefix");
    let sigma = sigma(prefix, &omega);
    t.append_ext(PCS_MESSAGE, &[sigma]);
    // `S·ω` vanishes where both tables are zero, so only their windows' pairs
    // are visited.
    let mut tables = [Table::base(0, prefix.to_vec()), Table::ext(0, omega)];
    let (rounds, point) = sumcheck(t, SETUP_VARS, &mut tables, None, 2, false, |_, v| {
        v[0] * v[1]
    });
    let s = tables[0].get(0);
    t.append_ext(PCS_MESSAGE, &[s]);
    let rho = core::array::from_fn(|j| point[j]);
    (Scan { sigma, rounds, s }, SetupClaim { rho, s })
}

/// `W_ζ` on `{0,1}^N`: `Σ_j ζ^j·eq(ρ_j, x)` at every `x`, `claims` in
/// transcript order (`docs/spec/pcs.md` §7.3). Each claim's `eq` is the
/// product of a table over the low half of its point and one over the high
/// half, `ζ^j` folded into the high one, so an entry is `J` products.
pub fn merged_table<const N: usize>(claims: &[SetupClaim<N>], zeta: Fp2) -> Vec<Fp2> {
    let bits = N / 2;
    let mut halves = Vec::with_capacity(claims.len());
    let mut power = Fp2::ONE;
    for c in claims {
        let high: Vec<Fp2> = eq_table(&c.rho[bits..])
            .into_iter()
            .map(|e| power * e)
            .collect();
        halves.push((eq_table(&c.rho[..bits]), high));
        power *= zeta;
    }
    let mask = (1usize << bits) - 1;
    (0..1usize << N)
        .into_par_iter()
        .map(|x| {
            halves.iter().fold(Fp2::ZERO, |acc, (lo, hi)| {
                acc + lo[x & mask] * hi[x >> bits]
            })
        })
        .collect()
}

/// Prove the merge of `claims`, every setup claim of a proof in transcript
/// order, each `s` already absorbed by its scan, over `setup`'s first `2^N`
/// coefficients (`docs/spec/pcs.md` §7.3): `ζ`; `N` rounds of degree 2 for
/// `Σ_x S̃(x)·W̃_ζ(x)`, `W_ζ` [`merged_table`], round `j` binding variable
/// `j`, each absorbed before its challenge; then `s* = S̃(ρ*)`, absorbed.
/// Returns the merge and the merged claim `(ρ*, s*)`.
pub fn merge<const N: usize>(
    t: &mut Transcript,
    setup: &[Fp],
    claims: &[SetupClaim<N>],
) -> (Merge, SetupClaim<N>) {
    assert!(!claims.is_empty(), "a merge has a claim");
    let prefix = &setup[..setup.len().min(1 << N)];
    let zeta = t.challenge(PCS_CHALLENGE);
    // `W_ζ` is nonzero across the cube: every pair is visited.
    let mut tables = [
        Table::base(0, prefix.to_vec()),
        Table::ext(0, merged_table(claims, zeta)),
    ];
    let (rounds, point) = sumcheck(t, N, &mut tables, None, 2, true, |_, v| v[0] * v[1]);
    let s = tables[0].get(0);
    t.append_ext(PCS_MESSAGE, &[s]);
    let rho = core::array::from_fn(|j| point[j]);
    (Merge { rounds, s }, SetupClaim { rho, s })
}
