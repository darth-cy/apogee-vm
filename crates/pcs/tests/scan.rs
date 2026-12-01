//! The prover's scan (R4, `docs/spec/pcs.md` §4.1) against the verifier's:
//! `σ` is `Σ_p S[p]·ω(p)`, the scan verifies in one transcript with its
//! prover's, and its claim `S̃(ρ) = s` holds of the setup prefix, zero past
//! its end — for a weight shorter than the prefix, one as long, and a prefix
//! of the real setup's first coefficients. Light: a few thousand entries in
//! the scan's 22 variables.

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::sample::setup_prefix;
use pcs::setup::scan as prove_scan;
use pcs_verify::setup::{extension, scan, setup_eval, sigma};
use pcs_verify::SETUP_VARS;
use transcript::Transcript;

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

fn before() -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::ONE]);
    t
}

/// Prove and verify one scan of `omega` over `setup`.
fn check(setup: &[Fp], omega: Vec<Fp2>) {
    let mut pt = before();
    let (p, claim) = prove_scan(&mut pt, setup, omega.clone());
    let direct = omega
        .iter()
        .zip(setup)
        .fold(Fp2::ZERO, |a, (&w, &s)| a + w * s);
    assert_eq!(p.sigma, direct, "σ = Σ S·ω");
    assert_eq!(p.rounds.len(), SETUP_VARS);
    assert!(
        p.rounds.iter().all(|r| r.len() == 2),
        "degree 2, at 0 and 2"
    );
    let mut vt = before();
    assert_eq!(sigma(&mut vt, &p), p.sigma);
    let got = scan(&mut vt, &p, |rho| extension(omega.clone(), rho));
    assert_eq!(got, Ok(claim), "the verifier records the prover's claim");
    assert_eq!(claim.s, p.s);
    assert_eq!(setup_eval(setup, &claim.rho), claim.s, "S̃(ρ) = s");
    assert_eq!(
        vt.challenge(PCS_CHALLENGE),
        pt.challenge(PCS_CHALLENGE),
        "one transcript"
    );
}

#[test]
fn the_provers_scan_verifies_and_its_claim_holds() {
    let mut rng = test_support::Rng::new(11);
    for (n, w) in [(3000, 2500), (4096, 4096), (5000, 1)] {
        let setup: Vec<Fp> = (0..n).map(|_| Fp::from_u64(rng.next_u64())).collect();
        let omega = (0..w).map(|_| fp2(&mut rng)).collect();
        check(&setup, omega);
    }
    // The setup stream's own first coefficients.
    let setup = setup_prefix(6000);
    let omega = (0..5000).map(|_| fp2(&mut rng)).collect();
    check(&setup, omega);
}
