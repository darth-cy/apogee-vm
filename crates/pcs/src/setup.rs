//! The prover's scans (R4, `docs/spec/pcs.md` §4.1, §8): `σ = Σ_p S[p]·ω(p)`
//! over the setup prefix the prover holds, and the setup sumcheck over the
//! two tables `S` and `ω` down to `s = S̃(ρ)`. A fold's weight `ω` is
//! `pcs_verify::setup::weight_dense`, formed densely from the rows' public
//! inputs; `pcs_verify::setup` is the verifier's half.

use constants::transcript_tags::PCS_MESSAGE;
use field::{Fp, Fp2};
use pcs_verify::params::{SETUP_LEN, SETUP_VARS};
use pcs_verify::proof::Scan;
use pcs_verify::setup::SetupClaim;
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
