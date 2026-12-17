//! The prover's scan (R4, `docs/spec/pcs.md` §4.1) against the verifier's:
//! `σ` is `Σ_p S[p]·ω(p)`, the scan verifies in one transcript with its
//! prover's, and its claim `S̃(ρ) = s` holds of the setup prefix, zero past
//! its end — for a weight shorter than the prefix, one as long, and a prefix
//! of the real setup's first coefficients. And the weight evaluator's twins
//! on proofs (§4.2; the review packet's §3d item 2): the prover's scan of a
//! fold's weight with one use left out — an `A`, a `B` slice, a `D` slice, a
//! compression map — is refused by `ω̃(ρ)` from its factors. Light: a few
//! thousand entries in the scan's 22 variables.

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::params::{Level, Method, D_F2, FAMILY_64, OPEN_SLICE};
use pcs::relation::{setup_len, terms, Kind, Layout, Opening, Public};
use pcs::ring::powers;
use pcs::sample::{fold_challenges, setup_prefix};
use pcs::setup::scan as prove_scan;
use pcs::verify::{log2_ceil, Contraction};
use pcs_verify::proof::Scan;
use pcs_verify::setup::{
    extension, scan, setup_eval, sigma, weight_at, weight_dense, SetupClaim, Use,
};
use pcs_verify::SETUP_VARS;
use poly::eq_table;
use transcript::{Suite, Transcript};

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

/// A compressed evaluation-trace level after the root, at `b⋆ = 2^4`: `n_A`
/// inner, `n_B` outer and `n_D` opening rows over `blocks` blocks, its slices
/// as a planner cuts them, so that its rows read every kind of view.
fn trace(blocks: usize, n_a: usize, n_b: usize, n_d: usize) -> Level {
    Level {
        method: Method::Trace,
        d_a: 64,
        family: FAMILY_64,
        m: 4,
        input_len: blocks * 4 * 64,
        blocks,
        src_log: 0,
        src_digits: 1,
        n_a,
        n_b,
        n_d,
        log_b: 4,
        open_digits: 16,
        fold_digits: 4,
        slice_blocks: blocks.min(32),
        open_blocks: blocks.min(OPEN_SLICE),
        compress: true,
        s_max: Some(1 << 40),
    }
}

/// The use each row of fold `p` reads the setup through, row by row
/// (`docs/spec/pcs.md` §4): per group its fold row (none) and its `n_A`
/// inner rows (`A`), per outer slice its rows (`B`), per opening slice its
/// `n_D` (`D`), with compression a first-map row a chain (`F₁`), then a
/// second-map row a chain (`F₂`), and last the scalar row (none).
fn uses(p: &Public) -> Vec<Option<Use>> {
    let (l, lay) = (p.parts[0].0, p.layout);
    let mut rows = Vec::with_capacity(lay.rows());
    for (g, (gl, _)) in p.parts.iter().enumerate() {
        rows.push(None);
        rows.extend(std::iter::repeat_n(Some(Use::A(g)), gl.n_a));
    }
    for sl in 0..lay.slices.len() {
        rows.extend(std::iter::repeat_n(Some(Use::B(sl)), lay.chain(sl).1));
    }
    for o in 0..lay.opens.len() {
        rows.extend(std::iter::repeat_n(Some(Use::D(o)), l.n_d));
    }
    if l.compress {
        rows.extend((0..lay.chains()).map(|ch| Some(Use::F1(ch))));
        rows.extend((0..lay.chains()).map(|ch| Some(Use::F2(ch))));
    }
    rows.push(None);
    assert_eq!(rows.len(), lay.rows(), "every row named");
    rows
}

/// `ω` (`docs/spec/pcs.md` §4.1) with the terms of `left_out`'s rows left
/// out: as `setup::weight_dense` forms it, every other setup term of the walk,
/// under its row's weight, against `eq(r₂, ·)` into its view entry's column
/// weight, and each entry spread over its coefficients as `α^ℓ`. With `None`,
/// `ω` itself: the weight a prover scans for a verifier whose evaluator drops
/// that use.
fn weight_without(p: &Public, eq_rows: &[Fp2], r2: &[Fp2], left_out: Option<Use>) -> Vec<Fp2> {
    let of_row = uses(p);
    let chunks = Contraction::new(p, None, r2);
    let mut views: Vec<((usize, usize, usize), Vec<Fp2>)> = Vec::new();
    terms(p, &mut |row, chunk, pat, w, kind| {
        let Kind::Setup(e) = kind else {
            return;
        };
        let used =
            of_row[row].unwrap_or_else(|| panic!("row {row}: a setup term outside every use"));
        if Some(used) == left_out {
            return;
        }
        let v = match views.iter().position(|(k, _)| *k == e.view) {
            Some(v) => v,
            None => {
                let (rows, width, _) = e.view;
                views.push((e.view, vec![Fp2::ZERO; rows * width]));
                views.len() - 1
            }
        };
        views[v].1[e.index()] += eq_rows[row] * w * chunks.at(chunk, pat);
    });
    let len = views.iter().map(|((n, m, d), _)| n * m * d).max();
    let alpha = powers(p.alpha, views.iter().map(|(k, _)| k.2).max().unwrap_or(0));
    let mut omega = vec![Fp2::ZERO; len.unwrap_or(0)];
    for ((_, _, d), columns) in &views {
        for (e, &c) in columns.iter().enumerate() {
            for (o, &a) in omega[e * d..(e + 1) * d].iter_mut().zip(&alpha) {
                *o += c * a;
            }
        }
    }
    omega
}

/// Verify the scan `p` from [`before`], `weight` giving `ω̃` at its point.
fn verify(p: &Scan, weight: impl FnOnce(&[Fp2]) -> Fp2) -> Result<SetupClaim, &'static str> {
    let mut t = before();
    assert_eq!(sigma(&mut t, p), p.sigma);
    scan(&mut t, p, weight)
}

/// **A scan made against a weight without one of its uses is refused** (the
/// review packet's §3d item 2; `docs/spec/pcs.md` §4.1, §4.2): the weight
/// evaluator's twins on proofs. A compressed trace fold of 37 blocks reads
/// every kind of view: its group's `A`, two outer slices' `B`, one opening
/// slice's `D`, and three chains' `F₁` and `F₂`. At one draw of its public
/// inputs, the prover's scan of `ω` with one use's terms left out, honest for
/// that weight, is what a prover sends a verifier whose `ω̃` dropped the use:
/// that weight's extension admits it, and `ω̃(ρ)` from its factors refuses it
/// at the scan's close — for the `A`, each `B` slice, the `D` slice, the
/// first chain's first map and the last chain's second. The scan of the whole
/// `ω`, which the walk's weight is, passes the factors.
#[test]
fn a_scan_against_a_weight_without_a_slice_or_a_map_is_refused() {
    let mut rng = test_support::Rng::new(31);
    let l = trace(37, 2, 2, 2);
    let parts = [(&l, vec![l.blocks])];
    let lay = Layout::new(&parts);
    assert_eq!(
        (lay.slices.len(), lay.opens.len(), lay.chains()),
        (2, 1, 3),
        "two outer slices, one opening slice, three chains"
    );
    let challenges = fold_challenges(Suite::A64, fp2(&mut rng), 0, l.family, lay.blocks)
        .expect("a coordinate refuses below 2^-62");
    // The tensor reduction leaves a point one shorter than its claim's.
    let lp = (l.d_a / 2).trailing_zeros() as usize;
    let log_m = l.m.trailing_zeros() as usize;
    let rho: Vec<Fp2> = (1..log2_ceil(l.input_len)).map(|_| fp2(&mut rng)).collect();
    let opening = Opening::Trace {
        rho_pack: rho[..lp].to_vec(),
        rho_pos: rho[lp..lp + log_m].to_vec(),
        rho_blk: rho[lp + log_m..].to_vec(),
        theta: fp2(&mut rng),
        value: fp2(&mut rng),
    };
    let payloads: Vec<Vec<Fp>> = (0..lay.chains())
        .map(|_| (0..D_F2).map(|_| Fp::from_u64(rng.next_u64())).collect())
        .collect();
    let public = Public {
        parts: &parts,
        layout: &lay,
        setup: &[],
        challenges: &challenges,
        alpha: fp2(&mut rng),
        opening: &opening,
        payloads: &payloads,
    };
    let tau1: Vec<Fp2> = (0..log2_ceil(lay.rows())).map(|_| fp2(&mut rng)).collect();
    let eq_rows = eq_table(&tau1);
    let r2: Vec<Fp2> = (0..lay.vars()).map(|_| fp2(&mut rng)).collect();
    let setup: Vec<Fp> = (0..setup_len(&l))
        .map(|_| Fp::from_u64(rng.next_u64()))
        .collect();

    let omega = weight_dense(&public, &eq_rows, &r2);
    assert_eq!(
        weight_without(&public, &eq_rows, &r2, None),
        omega,
        "the walk's weight is ω"
    );
    let factors = |rho: &[Fp2]| weight_at(&public, &eq_rows, &r2, rho);
    let (whole, claim) = prove_scan(&mut before(), &setup, omega.clone());
    assert_eq!(verify(&whole, factors), Ok(claim), "the whole weight");
    for u in [
        Use::A(0),
        Use::B(0),
        Use::B(1),
        Use::D(0),
        Use::F1(0),
        Use::F2(2),
    ] {
        let dropped = weight_without(&public, &eq_rows, &r2, Some(u));
        assert_ne!(dropped, omega, "{u:?} weighs nothing");
        let (p, claim) = prove_scan(&mut before(), &setup, dropped.clone());
        assert_eq!(
            verify(&p, |rho| extension(dropped.clone(), rho)),
            Ok(claim),
            "{u:?}: an evaluator without it admits the scan"
        );
        assert_eq!(
            verify(&p, factors),
            Err("the setup sumcheck does not close"),
            "{u:?}"
        );
    }
}
