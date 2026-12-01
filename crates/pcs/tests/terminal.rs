//! The evaluated terminal (`docs/spec/pcs.md` §7.2, R5–R7) on synthetic
//! inputs: a random witness of `blocks` blocks of `m·64` digits at m 1 to 8,
//! a random setup prefix the `A_term` view's size, and the inner images the
//! final fold would have sent and absorbed. An honest terminal verifies, its
//! claim holds and both sides end on one transcript; every quotient
//! coefficient, a partial, an inner image and a lane changed is refused; a
//! false quotient with every later message refitted is refused by its own
//! row; `α_T` follows the last quotient coefficient; a lane at `2^63`, a
//! field `2Z + 1` and a nonzero tail are refused; the response's two
//! encodings are one proof; `ω̃_T` is its dense table's extension, which
//! scans (159)'s `A_term` part; and `ζ` follows `s_T`, which a zero response
//! leaves free of its scan. Light: a few thousand coefficients, and the
//! scan's 22 rounds over them; the last test's merge runs over the setup's
//! `2^22`-entry cube.

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::params::{euclid_cap, lanes, Terminal as Params, FAMILY_64};
use pcs::proof::{Profile, Response, Terminal};
use pcs::relation::view;
use pcs::ring::{eval, fp, powers};
use pcs::setup::merge as prove_merge;
use pcs::verify::{
    absorb_round, challenges, eq_at, isqrt, log2_ceil, pack_lanes, recode, response,
    terminal_weight, terminal_weight_at, unpack_lanes, Error,
};
use pcs::{setup_eval, SetupClaim, SETUP_VARS};
use pcs_verify::setup::{extension, merge};
use poly::eq_table;
use transcript::{Transcript, TranscriptEvent};

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// A synthetic terminal's inputs: its parameters, a setup prefix of the
/// `A_term` view's `n_A·m·64` coefficients, a witness of digits in `[−8, 8)`,
/// a point, the claim `w̃(point)`, and the inner images the final fold sends.
struct Case {
    tm: Params,
    setup: Vec<Fp>,
    w: Vec<i8>,
    point: Vec<Fp2>,
    value: Fp2,
    images: Vec<Vec<Fp>>,
}

/// `S_max` is the planner's for packed sources below 16 — base-`2^4` digits
/// trace-packed — and `n_A` any rank: the rows' algebra, not the table's.
fn case(seed: u64, m: usize, n_a: usize, blocks: usize) -> Case {
    let mut rng = test_support::Rng::new(seed);
    let len = 64 * m * blocks;
    let tm = Params {
        d_a: 64,
        family: FAMILY_64,
        m,
        n_a,
        s_max: euclid_cap(FAMILY_64, len, 16),
    };
    let setup: Vec<Fp> = (0..n_a * m * 64)
        .map(|_| Fp::from_u64(rng.next_u64()))
        .collect();
    let w: Vec<i8> = (0..len).map(|_| (rng.next_u64() % 16) as i8 - 8).collect();
    let point: Vec<Fp2> = (0..len.trailing_zeros()).map(|_| fp2(&mut rng)).collect();
    let value = eq_table(&point)
        .iter()
        .zip(&w)
        .fold(Fp2::ZERO, |a, (&e, &x)| a + e * fp(x as i64));
    let images = pcs::terminal_images(&setup, &tm, &w);
    Case {
        tm,
        setup,
        w,
        point,
        value,
        images,
    }
}

/// The transcript the terminal starts from: the final fold's, which absorbed
/// `images`, every block's inner image (R6).
fn before(images: &[Vec<Fp>]) -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::ONE]);
    for image in images {
        t.append_scalars(PCS_MESSAGE, image);
    }
    t
}

/// The honest terminal, its claim and the prover's transcript after it.
fn prove(c: &Case) -> (Terminal, SetupClaim, Transcript) {
    let mut t = before(&c.images);
    let (p, claim) = pcs::terminal(&mut t, &c.setup, &c.tm, &c.point, &c.images, &c.w);
    (p, claim, t)
}

/// Verify `p` over the case's images.
fn check(c: &Case, p: &Terminal) -> (Result<SetupClaim, Error>, Transcript) {
    check_with(c, &c.images, p)
}

/// Verify `p` over `images`, which the transcript absorbs before it.
fn check_with(
    c: &Case,
    images: &[Vec<Fp>],
    p: &Terminal,
) -> (Result<SetupClaim, Error>, Transcript) {
    let mut t = before(images);
    let len = c.w.len();
    let got = pcs::verify::terminal(&mut t, &c.tm, &c.point, c.value, len, images, p);
    (got, t)
}

/// `p` with its quotients changed by `edit`, and every message after them
/// refitted honestly to the changed transcript — `α_T`, `τ_T`, `σ_T` and its
/// scan — by replaying pcs.md §7.2's order with the verifier's own pieces: a
/// prover who knows the quotient is false and makes everything else fit.
fn refit(c: &Case, p: &Terminal, edit: impl Fn(&mut Vec<Vec<Fp>>)) -> Terminal {
    let mut q = p.clone();
    edit(&mut q.quotients);
    let mut t = before(&c.images);
    t.append_ext(PCS_MESSAGE, &q.tensor.partials);
    let _ = t.challenge(PCS_CHALLENGE);
    for round in &q.tensor.rounds {
        absorb_round(&mut t, round);
    }
    for e in &q.partials {
        t.append_scalars(PCS_MESSAGE, e);
    }
    t.append_scalar(PCS_MESSAGE, Fp::from_u64(q.nonce as u64));
    let _ = t.challenge(PCS_CHALLENGE);
    let (z, packed) = response(&c.tm, &q.response).expect("the honest response");
    t.append_scalars(PCS_MESSAGE, &packed);
    for r in &q.quotients {
        t.append_scalars(PCS_MESSAGE, r);
    }
    let alpha = t.challenge(PCS_CHALLENGE);
    let tau = challenges(&mut t, log2_ceil(c.tm.n_a));
    let w: Vec<Fp2> = (0..c.tm.n_a).map(|k| eq_at(&tau, k)).collect();
    let pows = powers(alpha, 64);
    let zf: Vec<Fp> = z.iter().map(|&x| fp(x)).collect();
    let za: Vec<Fp2> = zf.chunks(64).map(|zj| eval(zj, &pows)).collect();
    let omega = terminal_weight(&c.tm, alpha, &w, &za);
    q.setup = pcs::setup::scan(&mut t, &c.setup, omega).0;
    q
}

const IMAGES: Error = "the terminal's inner images do not hold at α_T";
const PARTIALS: Error = "the terminal's partials do not hold at α_T";

/// Honest terminals verify at m 1, 2, 4 and 8, with `n_A` 1, 2, 3 and 5 —
/// one row, rows a power of two and not — and 2 or 4 blocks: every partial
/// and `n_A + 1` quotients of 63 coefficients are sent, the response
/// Rice-coded; the verifier returns the prover's claim, which holds of the
/// setup, and ends where the prover ends.
#[test]
fn an_honest_terminal_verifies_and_its_claim_holds() {
    for (seed, m, n_a, blocks) in [
        (1, 1, 1, 2),
        (2, 2, 2, 2),
        (3, 4, 3, 4),
        (4, 1, 5, 4),
        (5, 8, 5, 2),
    ] {
        let c = case(seed, m, n_a, blocks);
        let (p, claim, mut pt) = prove(&c);
        assert_eq!(p.partials.len(), blocks, "every partial (R6)");
        assert!(p.partials.iter().all(|e| e.len() == 64));
        assert_eq!(p.quotients.len(), n_a + 1);
        assert!(p.quotients.iter().all(|r| r.len() == 63));
        assert!(
            matches!(p.response, Response::Rice(_)),
            "the native profile"
        );
        let (got, mut vt) = check(&c, &p);
        assert_eq!(got, Ok(claim), "m {m}, n_A {n_a}");
        assert_eq!(setup_eval(&c.setup, &claim.rho), claim.s, "S̃(ρ_T) = s_T");
        assert_eq!(
            vt.challenge(PCS_CHALLENGE),
            pt.challenge(PCS_CHALLENGE),
            "one transcript"
        );
    }
}

/// Every coefficient of every quotient, a coefficient of every partial and
/// of every inner image, and `σ_T`, `s_T` and a scan round, each changed by
/// one: refused, every one.
#[test]
fn a_changed_quotient_partial_image_or_scan_is_refused() {
    let c = case(6, 2, 3, 4);
    let (p, _, _) = prove(&c);
    assert!(check(&c, &p).0.is_ok());
    for k in 0..p.quotients.len() {
        for l in 0..p.quotients[k].len() {
            let mut q = p.clone();
            q.quotients[k][l] += Fp::ONE;
            assert!(check(&c, &q).0.is_err(), "quotient {k}, coefficient {l}");
        }
    }
    for i in 0..p.partials.len() {
        let mut q = p.clone();
        q.partials[i][(17 * i) % 64] += Fp::ONE;
        assert!(check(&c, &q).0.is_err(), "partial {i}");
    }
    for i in 0..c.images.len() {
        let mut images = c.images.clone();
        let at = (67 * i) % images[i].len();
        images[i][at] += Fp::ONE;
        assert!(check_with(&c, &images, &p).0.is_err(), "inner image {i}");
    }
    let mut q = p.clone();
    q.setup.sigma += Fp2::ONE;
    assert_eq!(check(&c, &q).0, Err(IMAGES), "σ_T, after α_T: (159) alone");
    let mut q = p.clone();
    q.setup.s += Fp2::ONE;
    assert!(check(&c, &q).0.is_err(), "s_T");
    let mut q = p.clone();
    q.setup.rounds[3][1] += Fp2::ONE;
    assert!(check(&c, &q).0.is_err(), "a scan round");
}

/// The rows bind their quotients at `α_T` itself, not only through the
/// transcript (Lemma 3.8, packet (C5.1)): a quotient changed and every later
/// message refitted — `α_T`, `τ_T`, `σ_T` and the scan, honest for the
/// changed transcript — is refused by the row it falsified, (159) for an
/// `r_k`, (160) for `r_e`. Refitting no change gives the honest terminal, so
/// the replay is the prover's.
#[test]
fn a_refitted_false_quotient_is_refused_by_its_row() {
    let c = case(7, 2, 3, 2);
    let (p, _, _) = prove(&c);
    assert_eq!(refit(&c, &p, |_| {}), p, "the replay is the prover's");
    for k in 0..c.tm.n_a {
        let q = refit(&c, &p, |r| r[k][k] += Fp::ONE);
        assert_eq!(check(&c, &q).0, Err(IMAGES), "r_{k}");
    }
    for l in [0, 31, 62] {
        let q = refit(&c, &p, |r| r[3][l] += Fp::ONE);
        assert_eq!(check(&c, &q).0, Err(PARTIALS), "r_e, coefficient {l}");
    }
}

/// `α_T` is drawn right after the last quotient coefficient, then `τ_T`, then
/// `σ_T` is absorbed and its scan runs (pcs.md §7.2 items 4–7, packet §4d
/// item 1): the verifier's log ends so. And `r_e`'s last coefficient changed
/// alone moves `α_T`: (159), which `r_e` does not enter, refuses its stale
/// `σ_T`.
#[test]
fn alpha_t_follows_the_last_quotient_coefficient() {
    let c = case(8, 4, 5, 2);
    let (p, _, _) = prove(&c);
    let (got, t) = check(&c, &p);
    assert!(got.is_ok());
    let absorb = |n| TranscriptEvent::Absorb {
        tag: PCS_MESSAGE,
        n,
    };
    let challenge = TranscriptEvent::Challenge { tag: PCS_CHALLENGE };
    let mut tail = vec![absorb((c.tm.m * 64).div_ceil(lanes(c.tm.s_max).1))];
    tail.extend([absorb(63); 6]);
    tail.push(challenge);
    tail.extend([challenge; 3]);
    tail.push(absorb(2));
    for _ in 0..SETUP_VARS {
        tail.extend([absorb(4), challenge]);
    }
    tail.push(absorb(2));
    let log = t.event_log();
    assert!(
        log.ends_with(&tail),
        "the lanes, 6 quotients, α_T, 3 of τ_T, σ_T, the scan: {:?}",
        &log[log.len().saturating_sub(tail.len())..]
    );
    let mut q = p.clone();
    *q.quotients.last_mut().unwrap().last_mut().unwrap() += Fp::ONE;
    assert_eq!(check(&c, &q).0, Err(IMAGES));
}

/// The lanes (R7): packing and unpacking are inverse at the fields' ends
/// `−Z` and `Z`, every lane below `2^63`; a lane at `2^63`, a field `2Z + 1`,
/// a nonzero field past the last coefficient and a lane fewer are each
/// refused, alone and in a terminal's node-profile response, and a lane
/// changed within its fields is refused later.
#[test]
fn a_lane_past_its_fields_or_a_field_above_2z_is_refused() {
    let c = case(9, 1, 2, 2);
    let s = c.tm.s_max;
    let (w, k) = lanes(s);
    let top = isqrt(s) as i64;
    assert!(k >= 2 && w as usize * k <= 63, "w {w}, k {k}");
    let low = (1u64 << w) - 1;
    let field = |lane: Fp, f: u64| Fp::from_u64((lane.to_u64() & !low) | f);
    // A last lane of one field, then a tail.
    let n = 3 * k + 1;
    let ends: Vec<i64> = (0..n).map(|i| [-top, top, 0, 1 - top][i % 4]).collect();
    let packed = pack_lanes(&ends, s);
    assert_eq!(packed.len(), 4);
    assert!(packed.iter().all(|l| l.to_u64() < 1 << 63));
    assert_eq!(unpack_lanes(&packed, n, s), Ok(ends));
    let mut bad = packed.clone();
    bad[0] = Fp::from_u64(1 << 63);
    assert_eq!(
        unpack_lanes(&bad, n, s),
        Err("a response lane has a bit past its fields")
    );
    let mut bad = packed.clone();
    bad[1] = field(bad[1], 2 * top as u64 + 1);
    assert_eq!(
        unpack_lanes(&bad, n, s),
        Err("a response field is above 2Z")
    );
    let mut bad = packed.clone();
    bad[3] = Fp::from_u64(bad[3].to_u64() | 1 << w);
    assert_eq!(
        unpack_lanes(&bad, n, s),
        Err("the last response lane's tail is not zero")
    );
    assert_eq!(
        unpack_lanes(&packed[..3], n, s),
        Err("the response has the wrong lanes")
    );

    // In a terminal: its response recoded to the node profile's lanes.
    let (p, _, _) = prove(&c);
    let Ok(Response::Lanes(honest)) = recode(&c.tm, &p.response, Profile::Node) else {
        panic!("an honest response recodes to lanes")
    };
    let with = |lanes: Vec<Fp>| {
        let mut q = p.clone();
        q.response = Response::Lanes(lanes);
        check(&c, &q).0
    };
    assert!(with(honest.clone()).is_ok());
    let mut bad = honest.clone();
    bad[0] = Fp::from_u64(1 << 63);
    assert_eq!(with(bad), Err("a response lane has a bit past its fields"));
    let mut bad = honest.clone();
    bad[0] = field(bad[0], 2 * top as u64 + 1);
    assert_eq!(with(bad), Err("a response field is above 2Z"));
    let mut bad = honest.clone();
    bad.pop();
    assert_eq!(with(bad), Err("the response has the wrong lanes"));
    let mut bad = honest.clone();
    bad[1] = Fp::from_u64(bad[1].to_u64() ^ 1);
    assert!(with(bad).is_err(), "a lane changed within its fields");
}

/// The response's two encodings are one proof (R7): recoded to lanes, the
/// same `z` and the same lanes absorbed, `⌈N_z/k⌉` of them; recoded back, the
/// prover's own Rice code; both verify to the prover's claim and end on the
/// prover's transcript.
#[test]
fn rice_and_lanes_are_one_proof() {
    let c = case(10, 4, 3, 2);
    let (p, claim, mut pt) = prove(&c);
    let mut q = p.clone();
    q.response = recode(&c.tm, &p.response, Profile::Node).expect("an honest response");
    let count = (c.tm.m * 64).div_ceil(lanes(c.tm.s_max).1);
    assert!(matches!(&q.response, Response::Lanes(l) if l.len() == count));
    assert_eq!(
        response(&c.tm, &p.response),
        response(&c.tm, &q.response),
        "one z, one set of lanes"
    );
    assert_eq!(
        recode(&c.tm, &q.response, Profile::Native),
        Ok(p.response.clone()),
        "the one Rice code"
    );
    let (a, mut ta) = check(&c, &p);
    let (b, mut tb) = check(&c, &q);
    assert_eq!((a, b), (Ok(claim), Ok(claim)));
    let next = pt.challenge(PCS_CHALLENGE);
    assert_eq!(ta.challenge(PCS_CHALLENGE), next, "the native profile's");
    assert_eq!(tb.challenge(PCS_CHALLENGE), next, "the node profile's");
}

/// `ω̃_T(ρ)` from its three axes is its dense table's extension at random
/// `ρ`, and the table scans (159)'s `A_term` part: `Σ_p S[p]·ω_T(p) =
/// Σ_k w_k·Σ_j Ã_{k,j}(α)·z̃_j(α)`, each view entry evaluated directly.
#[test]
fn the_terminal_weight_factors_and_scans_the_a_term_part() {
    let mut rng = test_support::Rng::new(11);
    for (m, n_a) in [(1, 1), (2, 3), (4, 5), (8, 2)] {
        let tm = Params {
            d_a: 64,
            family: FAMILY_64,
            m,
            n_a,
            s_max: 1 << 20,
        };
        let alpha = fp2(&mut rng);
        let w: Vec<Fp2> = (0..n_a).map(|_| fp2(&mut rng)).collect();
        let za: Vec<Fp2> = (0..m).map(|_| fp2(&mut rng)).collect();
        let omega = terminal_weight(&tm, alpha, &w, &za);
        assert_eq!(omega.len(), n_a * m * 64);
        for _ in 0..3 {
            let rho: Vec<Fp2> = (0..SETUP_VARS).map(|_| fp2(&mut rng)).collect();
            assert_eq!(
                terminal_weight_at(&tm, alpha, &w, &za, &rho),
                extension(omega.clone(), &rho),
                "m {m}, n_A {n_a}"
            );
        }
        let setup: Vec<Fp> = (0..omega.len())
            .map(|_| Fp::from_u64(rng.next_u64()))
            .collect();
        let pows = powers(alpha, 64);
        let direct = w.iter().enumerate().fold(Fp2::ZERO, |acc, (k, &wk)| {
            let row = za.iter().enumerate().fold(Fp2::ZERO, |a, (j, &zj)| {
                a + eval(view(&setup, m, 64, k, j), &pows) * zj
            });
            acc + wk * row
        });
        let scanned = setup
            .iter()
            .zip(&omega)
            .fold(Fp2::ZERO, |a, (&s, &o)| a + o * s);
        assert_eq!(scanned, direct, "m {m}, n_A {n_a}");
    }
}

/// **`ζ` follows `s_T`, which a zero response leaves free of its scan**
/// (`docs/spec/pcs.md` §7.3, item 1; the review packet's §5d item 2). `ω_T`
/// is linear in `z`: at `z = 0` the honest scan's `σ_T` and every round are
/// 0 and its close, `0 = s_T·ω̃_T(ρ_T)`, holds whatever `s_T`, so `s_T + 1`
/// passes the terminal, which returns the false claim. Only the merge holds
/// it, and only because `s_T` is absorbed before `ζ`: the next challenge, the
/// verifier's `ζ`, is the prover's after the honest `s_T` and another after
/// `s_T + 1`; and the merge of the false claim, made honestly over the setup
/// at the `ζ` drawn after it, is refused at its close.
#[test]
fn zeta_follows_s_t_which_a_zero_response_leaves_free() {
    let mut c = case(12, 2, 3, 2);
    c.w.fill(0);
    c.value = Fp2::ZERO;
    c.images = pcs::terminal_images(&c.setup, &c.tm, &c.w);
    let (p, claim, mut pt) = prove(&c);
    assert_eq!(p.setup.sigma, Fp2::ZERO, "σ_T");
    assert!(
        p.setup.rounds.iter().flatten().all(|&x| x == Fp2::ZERO),
        "every round of the scan is 0"
    );
    let (got, mut honest) = check(&c, &p);
    assert_eq!(got, Ok(claim));
    assert_eq!(setup_eval(&c.setup, &claim.rho), claim.s, "a true claim");

    let mut q = p.clone();
    q.setup.s += Fp2::ONE;
    let (got, mut moved) = check(&c, &q);
    let false_claim = got.expect("a zero response's scan holds whatever s_T");
    assert_eq!(false_claim.rho, claim.rho, "s_T follows the scan's rounds");
    assert_eq!(false_claim.s, claim.s + Fp2::ONE);
    assert_ne!(setup_eval(&c.setup, &false_claim.rho), false_claim.s);

    let zeta = honest.challenge(PCS_CHALLENGE);
    assert_eq!(pt.challenge(PCS_CHALLENGE), zeta, "the prover's ζ");
    assert_ne!(moved.challenge(PCS_CHALLENGE), zeta, "ζ moves with s_T");

    let claims = [false_claim];
    let (made, _) = prove_merge(&mut check(&c, &q).1, &c.setup, &claims);
    assert_eq!(
        merge(&mut check(&c, &q).1, &claims, &made),
        Err("the merge does not close")
    );
}
