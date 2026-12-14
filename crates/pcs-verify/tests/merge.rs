//! The merge of a proof's setup claims (C4, `docs/spec/pcs.md` §7.3) on a
//! small analogue: the verifier's own code, generic over the claims' variable
//! count, at `N = 6` over a prefix of at most 64 coefficients, against a
//! direct prover written here; `check_claim` reads it zero-extended to the
//! setup's length, the one it takes.
//!
//! - An honest merge of true claims leaves a true claim, in one transcript
//!   with its prover.
//! - One false claim among `J` makes the merged claim false: the honest
//!   rounds then fail the merge's close, and the `s*` fitted to pass it fails
//!   `check_claim`.
//! - `ζ` moves with the last claim's `s`, so no claim can be fitted to `ζ` to
//!   cancel another (the review packet's §5d, items 1 and 2).
//! - Each round's values, `s*`, the round count and the degree are bound.
//! - `W̃_ζ`'s closed form is the dense table's extension, in the scans' bit
//!   order (§5d item 4).
//! - `setup_eval` is the naive extension, at the real 22 variables too, and
//!   `check_claim` refuses `s + 1`, and a prefix of any length but the
//!   setup's.
//! - The setup every key carries, expanded on every core, is `setup_prefix`'s.

mod common;

use common::Rng;
use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs_verify::proof::Merge;
use pcs_verify::ring::powers;
use pcs_verify::sample::{setup_prefix, Setup};
use pcs_verify::setup::{check_claim, merge, merge_target, merged_weight, setup_eval, SetupClaim};
use pcs_verify::verify::{absorb_round, interpolate, round_values};
use pcs_verify::{SETUP_LEN, SETUP_VARS};
use poly::eq_table;
use transcript::Transcript;

/// The analogue's variable count.
const N: usize = 6;

/// `S̃(ρ) = s` does not hold.
const FALSE: Result<(), &str> = Err("the setup claim does not hold");

/// `n` random prefix coefficients.
fn random_prefix(rng: &mut Rng, n: usize) -> Vec<Fp> {
    (0..n).map(|_| rng.fp()).collect()
}

/// `prefix` with zeros past its end to the setup's length, the one
/// `check_claim` takes: the same extension on every claim.
fn full(prefix: &[Fp]) -> Vec<Fp> {
    let mut v = prefix.to_vec();
    v.resize(SETUP_LEN, Fp::ZERO);
    v
}

/// `j` true claims on `prefix`, each at a random point.
fn true_claims(rng: &mut Rng, prefix: &[Fp], j: usize) -> Vec<SetupClaim<N>> {
    (0..j)
        .map(|_| {
            let rho: [Fp2; N] = core::array::from_fn(|_| rng.fp2());
            SetupClaim {
                rho,
                s: setup_eval(prefix, &rho),
            }
        })
        .collect()
}

/// A transcript as a proof's scans leave it: a seed, then each claim's `s`
/// in order, the last message of its scan.
fn after(seed: u64, claims: &[SetupClaim<N>]) -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::from(Fp::from_u64(seed))]);
    for c in claims {
        t.append_ext(PCS_MESSAGE, &[c.s]);
    }
    t
}

/// `v` bound at `r` in its variable 0: `v[2i] + r·(v[2i+1] − v[2i])`, zero
/// past its end.
fn bind(v: &[Fp2], r: Fp2) -> Vec<Fp2> {
    let at = |i: usize| v.get(i).copied().unwrap_or(Fp2::ZERO);
    (0..v.len().div_ceil(2))
        .map(|i| at(2 * i) + r * (at(2 * i + 1) - at(2 * i)))
        .collect()
}

/// `W_ζ` on the cube by whole tables: `Σ_j ζ^j·eq(ρ_j, ·)`.
fn dense_weight(claims: &[SetupClaim<N>], zeta: Fp2) -> Vec<Fp2> {
    let mut w = vec![Fp2::ZERO; 1 << N];
    let mut power = Fp2::ONE;
    for c in claims {
        for (o, e) in w.iter_mut().zip(eq_table(&c.rho)) {
            *o += power * e;
        }
        power *= zeta;
    }
    w
}

/// The multilinear extension of `table` at `x`, by binding one variable at a
/// time, lowest first.
fn naive_extension(mut table: Vec<Fp2>, x: &[Fp2]) -> Fp2 {
    for &r in x {
        table = bind(&table, r);
    }
    table.first().copied().unwrap_or(Fp2::ZERO)
}

/// A direct merge prover of `claims` over the prefix's first `2^N`
/// coefficients, `t` the transcript after the claims: `ζ` drawn; each
/// round's `g(0)` and `g(2)` summed over the pairs of `S` and `W_ζ` — the
/// true tables, whatever the claims say — both bound at the round's
/// challenge; then `s*`, absorbed: the prefix bound at every challenge, or
/// with `fit` the value the merge's close accepts after those rounds.
/// Returns the merge, its point and `ζ`.
fn prove(
    t: &mut Transcript,
    prefix: &[Fp],
    claims: &[SetupClaim<N>],
    fit: bool,
) -> (Merge, Vec<Fp2>, Fp2) {
    let zeta = t.challenge(PCS_CHALLENGE);
    let mut a: Vec<Fp2> = prefix.iter().take(1 << N).map(|&x| Fp2::from(x)).collect();
    let mut b = dense_weight(claims, zeta);
    let (mut rounds, mut point) = (Vec::new(), Vec::new());
    for _ in 0..N {
        let at = |v: &[Fp2], i: usize| v.get(i).copied().unwrap_or(Fp2::ZERO);
        let (mut g0, mut g2) = (Fp2::ZERO, Fp2::ZERO);
        for i in 0..a.len().max(b.len()).div_ceil(2) {
            let (a0, a1) = (at(&a, 2 * i), at(&a, 2 * i + 1));
            let (b0, b1) = (at(&b, 2 * i), at(&b, 2 * i + 1));
            g0 += a0 * b0;
            g2 += (a1 + a1 - a0) * (b1 + b1 - b0);
        }
        let round = vec![g0, g2];
        let r = absorb_round(t, &round);
        (a, b) = (bind(&a, r), bind(&b, r));
        rounds.push(round);
        point.push(r);
    }
    let s = if fit {
        let rho: [Fp2; N] = core::array::from_fn(|j| point[j]);
        let mut claim = merge_target(claims, zeta);
        for (round, &r) in rounds.iter().zip(&point) {
            claim = interpolate(&round_values(round, claim), r);
        }
        let weight = merged_weight(claims, zeta, &rho);
        claim * weight.inverse().expect("W̃_ζ(ρ*) is not zero")
    } else {
        a.first().copied().unwrap_or(Fp2::ZERO)
    };
    t.append_ext(PCS_MESSAGE, &[s]);
    (Merge { rounds, s }, point, zeta)
}

/// An honest merge of true claims verifies, ends the verifier's transcript
/// where the prover's ends, and returns the prover's claim, which holds —
/// of one claim and of several, over a full prefix and shorter ones.
#[test]
fn an_honest_merge_of_true_claims_leaves_a_true_claim() {
    let mut rng = Rng(1);
    for (seed, (len, j)) in [(64, 1), (64, 2), (50, 5), (1, 3), (64, 7)]
        .into_iter()
        .enumerate()
    {
        let prefix = random_prefix(&mut rng, len);
        let claims = true_claims(&mut rng, &prefix, j);
        let seed = seed as u64;
        let mut pt = after(seed, &claims);
        let (p, point, _) = prove(&mut pt, &prefix, &claims, false);
        assert_eq!(p.rounds.len(), N);
        let mut vt = after(seed, &claims);
        let got = merge(&mut vt, &claims, &p).expect("an honest merge verifies");
        assert_eq!((got.rho.to_vec(), got.s), (point, p.s), "len {len}, J {j}");
        assert_eq!(
            check_claim(&full(&prefix), &got),
            Ok(()),
            "len {len}, J {j}"
        );
        assert_eq!(
            vt.challenge(PCS_CHALLENGE),
            pt.challenge(PCS_CHALLENGE),
            "one transcript"
        );
    }
}

/// One false claim among `J`, wherever it stands, makes the merged claim
/// false (packet (C4.1)): the honest rounds over the true tables, with
/// `s* = S̃(ρ*)`, fail the merge's close; with `s*` fitted to the close after
/// those same rounds the merge passes, and the claim it returns at the same
/// point fails `check_claim`.
#[test]
fn one_false_claim_among_j_makes_the_merged_claim_false() {
    let mut rng = Rng(2);
    let prefix = random_prefix(&mut rng, 1 << N);
    let whole = full(&prefix);
    for j in [1, 2, 5] {
        for k in 0..j {
            let mut claims = true_claims(&mut rng, &prefix, j);
            claims[k].s += Fp2::ONE;
            assert_eq!(check_claim(&whole, &claims[k]), FALSE);
            let at = format!("J {j}, claim {k} false");
            let (honest, point, _) = prove(&mut after(9, &claims), &prefix, &claims, false);
            assert_eq!(
                merge(&mut after(9, &claims), &claims, &honest),
                Err("the merge does not close"),
                "{at}"
            );
            let (fitted, same, _) = prove(&mut after(9, &claims), &prefix, &claims, true);
            assert_eq!(same, point, "{at}: s* is sent after the last challenge");
            let got = merge(&mut after(9, &claims), &claims, &fitted)
                .expect("an s* fitted to the close passes the merge");
            assert_eq!(got.rho.to_vec(), point, "{at}");
            assert_ne!(got.s, honest.s, "{at}: the fitted s* is not S̃(ρ*)");
            assert_eq!(check_claim(&whole, &got), FALSE, "{at}");
        }
    }
}

/// `ζ` is drawn after every claim's `s` (packet §5d, items 1 and 2). With
/// claim 0 false by `δ`, the `ζ` drawn after the claims as they stand lets
/// claim 1 be refitted, `s₁ − δ/ζ`, so that `T*` is the true sum: drawn
/// before that `s₁` is absorbed, `ζ` admits the honest rounds and returns a
/// true claim, claim 0's fault hidden. Absorbed first, as a scan absorbs it,
/// the refitted `s₁` moves `ζ`, the fit cancels nothing at the new one, and
/// the honest rounds fail the merge's close.
#[test]
fn zeta_moves_with_the_last_claims_s() {
    let mut rng = Rng(3);
    let prefix = random_prefix(&mut rng, 1 << N);
    let truth = true_claims(&mut rng, &prefix, 2);
    let delta = Fp2::ONE;
    let mut claims = truth.clone();
    claims[0].s += delta;
    let zeta = after(5, &claims).challenge(PCS_CHALLENGE);
    let mut fitted = claims.clone();
    fitted[1].s -= delta * zeta.inverse().expect("ζ is not zero");
    assert_eq!(
        merge_target(&fitted, zeta),
        merge_target(&truth, zeta),
        "at that ζ the fit cancels claim 0"
    );
    // Drawn before the refitted s₁: the fault passes the merge, hidden.
    let (early, _, z) = prove(&mut after(5, &claims), &prefix, &fitted, false);
    assert_eq!(z, zeta);
    let hidden = merge(&mut after(5, &claims), &fitted, &early)
        .expect("a ζ drawn before the last s admits the fit");
    assert_eq!(
        check_claim(&full(&prefix), &hidden),
        Ok(()),
        "the fault is hidden"
    );
    // Drawn after it, as the proof draws it.
    let moved = after(5, &fitted).challenge(PCS_CHALLENGE);
    assert_ne!(moved, zeta, "ζ moves with the last claim's s");
    assert_ne!(
        merge_target(&fitted, moved),
        merge_target(&truth, moved),
        "at the ζ drawn the fit cancels nothing"
    );
    let (p, _, z) = prove(&mut after(5, &fitted), &prefix, &fitted, false);
    assert_eq!(z, moved);
    assert_eq!(
        merge(&mut after(5, &fitted), &fitted, &p),
        Err("the merge does not close")
    );
}

/// Every message of the merge is bound: either value of any round, and
/// `s*`, each changed, fail its close; a merge of a round fewer or more, or a
/// round of another degree, is refused before its rounds are absorbed; and a
/// merge of no claim is refused.
#[test]
fn every_merge_message_is_bound() {
    let mut rng = Rng(4);
    let prefix = random_prefix(&mut rng, 1 << N);
    let claims = true_claims(&mut rng, &prefix, 3);
    let (honest, _, _) = prove(&mut after(7, &claims), &prefix, &claims, false);
    let run = |p: &Merge| merge(&mut after(7, &claims), &claims, p);
    assert!(run(&honest).is_ok());
    let mut edits: Vec<(String, Merge)> = Vec::new();
    let mut edit = |name: String, f: &dyn Fn(&mut Merge)| {
        let mut p = honest.clone();
        f(&mut p);
        edits.push((name, p));
    };
    edit("s* + 1".into(), &|p| p.s += Fp2::ONE);
    for j in 0..N {
        for v in 0..2 {
            edit(format!("round {j}'s value {v}"), &|p| {
                p.rounds[j][v] += Fp2::ONE
            });
        }
    }
    for (name, p) in &edits {
        assert_eq!(run(p), Err("the merge does not close"), "{name}");
    }
    let mut short = honest.clone();
    short.rounds.pop();
    let mut long = honest.clone();
    long.rounds.push(honest.rounds[0].clone());
    for p in [short, long, Merge::default()] {
        assert_eq!(run(&p), Err("the merge has the wrong rounds"));
    }
    let mut low = honest.clone();
    low.rounds[2].pop();
    let mut high = honest.clone();
    high.rounds[2].push(Fp2::ZERO);
    for p in [low, high] {
        assert_eq!(run(&p), Err("a sumcheck round has the wrong degree"));
    }
    let none: [SetupClaim<N>; 0] = [];
    assert_eq!(
        merge(&mut after(7, &none), &none, &honest),
        Err("the merge has no claim")
    );
}

/// The closed forms are the dense ones (packet §5d, item 4): `T*` is
/// `Σ_j ζ^j·s_j`, and `W̃_ζ(x)` is the extension at `x` of the table
/// `Σ_j ζ^j·eq(ρ_j, ·)` — at a random point, and at each vertex of the cube,
/// where it is the table's entry whose bit `i` is `x_i`.
#[test]
fn the_merged_weight_is_the_dense_tables_extension() {
    let mut rng = Rng(5);
    let prefix = random_prefix(&mut rng, 1 << N);
    for j in [1, 2, 4] {
        let claims = true_claims(&mut rng, &prefix, j);
        let zeta = rng.fp2();
        let direct = claims
            .iter()
            .zip(powers(zeta, j))
            .fold(Fp2::ZERO, |a, (c, z)| a + c.s * z);
        assert_eq!(merge_target(&claims, zeta), direct, "J {j}");
        let table = dense_weight(&claims, zeta);
        let x: [Fp2; N] = core::array::from_fn(|_| rng.fp2());
        assert_eq!(
            merged_weight(&claims, zeta, &x),
            naive_extension(table.clone(), &x),
            "J {j}"
        );
        for (index, &entry) in table.iter().enumerate() {
            let vertex: [Fp2; N] = core::array::from_fn(|i| {
                if (index >> i) & 1 == 1 {
                    Fp2::ONE
                } else {
                    Fp2::ZERO
                }
            });
            assert_eq!(
                merged_weight(&claims, zeta, &vertex),
                entry,
                "J {j}, {index}"
            );
        }
    }
}

/// `setup_eval` is the prefix's extension bound one variable at a time — at
/// an even and an odd count, and at the real `SETUP_VARS` — over a prefix
/// shorter than the cube (zero past its end), as long, and longer (ignored
/// from `2^n` on).
#[test]
fn setup_eval_is_the_naive_extension() {
    let mut rng = Rng(6);
    for n in [1, N, 7, SETUP_VARS] {
        let lens = if n == SETUP_VARS {
            vec![(1 << n) + 5]
        } else {
            vec![(1 << n) - 1, 1 << n, (1 << n) + 5]
        };
        for len in lens {
            let prefix = random_prefix(&mut rng, len);
            let point: Vec<Fp2> = (0..n).map(|_| rng.fp2()).collect();
            let table = prefix.iter().take(1 << n).map(|&s| Fp2::from(s)).collect();
            assert_eq!(
                setup_eval(&prefix, &point),
                naive_extension(table, &point),
                "n {n}, len {len}"
            );
        }
    }
}

/// `check_claim` holds a true claim, and refuses it with `s + 1` or a
/// coordinate of `ρ` moved: a merged claim of the analogue, and a claim of
/// the real `SETUP_VARS` variables over a short prefix.
#[test]
fn a_claim_with_s_plus_one_fails_check_claim() {
    let mut rng = Rng(7);
    let prefix = random_prefix(&mut rng, 1 << N);
    let claims = true_claims(&mut rng, &prefix, 3);
    let (p, _, _) = prove(&mut after(3, &claims), &prefix, &claims, false);
    let merged = merge(&mut after(3, &claims), &claims, &p).expect("an honest merge verifies");
    let short = random_prefix(&mut rng, 3000);
    let rho: [Fp2; SETUP_VARS] = core::array::from_fn(|_| rng.fp2());
    let real = SetupClaim {
        rho,
        s: setup_eval(&short, &rho),
    };
    let (prefix, short) = (full(&prefix), full(&short));
    assert_eq!(check_claim(&prefix, &merged), Ok(()));
    assert_eq!(check_claim(&short, &real), Ok(()));
    let (mut s, mut moved) = (merged, merged);
    s.s += Fp2::ONE;
    moved.rho[N - 1] += Fp2::ONE;
    assert_eq!(check_claim(&prefix, &s), FALSE);
    assert_eq!(check_claim(&prefix, &moved), FALSE);
    let (mut s, mut moved) = (real, real);
    s.s += Fp2::ONE;
    moved.rho[0] += Fp2::ONE;
    assert_eq!(check_claim(&short, &s), FALSE);
    assert_eq!(check_claim(&short, &moved), FALSE);
}

/// `check_claim` refuses a prefix of any length but the setup's, before it
/// reads one: empty, under which every claim with `s = 0` would hold, and one
/// coefficient short, its last read as zero. Each claim is true of its
/// prefix so read; over the whole prefix its own claim holds.
#[test]
fn check_claim_refuses_a_prefix_not_of_the_setups_length() {
    let mut rng = Rng(8);
    let prefix = random_prefix(&mut rng, SETUP_LEN);
    let rho: [Fp2; SETUP_VARS] = core::array::from_fn(|_| rng.fp2());
    let claim = |prefix: &[Fp]| SetupClaim {
        rho,
        s: setup_eval(prefix, &rho),
    };
    for short in [&prefix[..0], &prefix[..SETUP_LEN - 1]] {
        assert_eq!(
            check_claim(short, &claim(short)),
            Err("the setup prefix has the wrong length"),
            "{} coefficients",
            short.len()
        );
    }
    assert_eq!(check_claim(&prefix, &claim(&prefix)), Ok(()));
}

/// The setup every key carries is `setup_prefix`'s, coefficient for
/// coefficient, though `Setup::shared` expands it on every core.
#[test]
fn the_shared_setup_is_the_setups_prefix() {
    assert_eq!(&Setup::shared().prefix()[..], &setup_prefix(SETUP_LEN)[..]);
}
