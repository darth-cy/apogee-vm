//! The prover's merge (C4, `docs/spec/pcs.md` §7.3) against the verifier's:
//! one transcript, the merged claim holds of the prefix, zero past its end,
//! and a merge of one false claim among several is refused at its close;
//! `W_ζ`'s table is `Σ_j ζ^j·eq(ρ_j, ·)`, whose extension is the verifier's
//! closed form, at an even and an odd variable count. At the real 22
//! variables, over a short prefix and the setup stream's own first
//! coefficients, and at the small analogue of `pcs-verify/tests/merge.rs`.

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::sample::setup_prefix;
use pcs::setup::{merge as prove_merge, merged_table};
use pcs_verify::setup::{check_claim, extension, merge, merged_weight, setup_eval, SetupClaim};
use pcs_verify::{SETUP_LEN, SETUP_VARS};
use poly::eq_table;
use transcript::Transcript;

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// A transcript that has absorbed something before the merge, as a proof's
/// has: every claim's `s`, by its scan.
fn before() -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::ONE]);
    t
}

/// `j` true claims of `N` variables on `prefix`, each at a random point.
fn true_claims<const N: usize>(
    rng: &mut test_support::Rng,
    prefix: &[Fp],
    j: usize,
) -> Vec<SetupClaim<N>> {
    (0..j)
        .map(|_| {
            let rho: [Fp2; N] = core::array::from_fn(|_| fp2(rng));
            SetupClaim {
                rho,
                s: setup_eval(prefix, &rho),
            }
        })
        .collect()
}

/// Prove and verify the merge of `claims` over `prefix`: the rounds' shape,
/// one transcript, the verifier's claim the prover's, and that claim true of
/// `prefix` with zeros past its end to the setup's length, the one
/// `check_claim` takes.
fn check<const N: usize>(prefix: &[Fp], claims: &[SetupClaim<N>]) {
    let mut pt = before();
    let (p, claim) = prove_merge(&mut pt, prefix, claims);
    assert_eq!(p.rounds.len(), N);
    assert!(
        p.rounds.iter().all(|r| r.len() == 2),
        "degree 2, at 0 and 2"
    );
    assert_eq!(claim.s, p.s);
    let mut vt = before();
    assert_eq!(
        merge(&mut vt, claims, &p),
        Ok(claim),
        "the verifier returns the prover's claim"
    );
    let mut full = prefix.to_vec();
    full.resize(SETUP_LEN, Fp::ZERO);
    assert_eq!(check_claim(&full, &claim), Ok(()), "S̃(ρ*) = s*");
    assert_eq!(
        vt.challenge(PCS_CHALLENGE),
        pt.challenge(PCS_CHALLENGE),
        "one transcript"
    );
}

#[test]
fn the_provers_merge_verifies_and_its_claim_holds() {
    let mut rng = test_support::Rng::new(21);
    for (n, j) in [(3000, 1), (3000, 2), (5000, 7)] {
        let prefix: Vec<Fp> = (0..n).map(|_| Fp::from_u64(rng.next_u64())).collect();
        check(&prefix, &true_claims::<SETUP_VARS>(&mut rng, &prefix, j));
    }
    // The setup stream's own first coefficients.
    let prefix = setup_prefix(6000);
    check(&prefix, &true_claims::<SETUP_VARS>(&mut rng, &prefix, 3));
    // The small analogue: a full prefix, a short one and a long one, whose
    // coefficients from 64 on are not the claims'.
    for n in [64, 40, 100] {
        let prefix: Vec<Fp> = (0..n).map(|_| Fp::from_u64(rng.next_u64())).collect();
        check(&prefix, &true_claims::<6>(&mut rng, &prefix, 4));
    }
}

/// One false claim among three: the prover's merge, honest over the prefix,
/// is refused at its close, at the real variable count and the analogue's.
#[test]
fn the_provers_merge_of_a_false_claim_is_refused() {
    let mut rng = test_support::Rng::new(22);
    let prefix: Vec<Fp> = (0..3000).map(|_| Fp::from_u64(rng.next_u64())).collect();
    for k in 0..3 {
        let mut claims = true_claims::<SETUP_VARS>(&mut rng, &prefix, 3);
        claims[k].s += Fp2::ONE;
        let (p, _) = prove_merge(&mut before(), &prefix, &claims);
        assert_eq!(
            merge(&mut before(), &claims, &p),
            Err("the merge does not close"),
            "claim {k} false"
        );
        let mut small = true_claims::<6>(&mut rng, &prefix, 3);
        small[k].s -= Fp2::ONE;
        let (p, _) = prove_merge(&mut before(), &prefix, &small);
        assert_eq!(
            merge(&mut before(), &small, &p),
            Err("the merge does not close"),
            "claim {k} of the analogue false"
        );
    }
}

/// `W_ζ`'s table, the prover's, is `Σ_j ζ^j·eq(ρ_j, ·)` entry for entry, and
/// its extension at a random point is the verifier's closed form: both in one
/// bit order, at an even and an odd variable count.
#[test]
fn the_merged_table_extends_to_the_verifiers_weight() {
    fn at<const N: usize>(rng: &mut test_support::Rng, j: usize) {
        let claims: Vec<SetupClaim<N>> = true_claims(rng, &[], j);
        let zeta = fp2(rng);
        let table = merged_table(&claims, zeta);
        let mut direct = vec![Fp2::ZERO; 1 << N];
        let mut power = Fp2::ONE;
        for c in &claims {
            for (o, e) in direct.iter_mut().zip(eq_table(&c.rho)) {
                *o += power * e;
            }
            power *= zeta;
        }
        assert_eq!(table, direct, "N {N}, J {j}");
        let x: [Fp2; N] = core::array::from_fn(|_| fp2(rng));
        assert_eq!(
            extension(table, &x),
            merged_weight(&claims, zeta, &x),
            "N {N}, J {j}"
        );
    }
    let mut rng = test_support::Rng::new(23);
    for j in [1, 3] {
        at::<6>(&mut rng, j);
        at::<7>(&mut rng, j);
        at::<12>(&mut rng, j);
    }
}
