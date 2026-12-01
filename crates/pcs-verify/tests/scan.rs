//! A fold's setup part (R4, `docs/spec/pcs.md` §4.1): its weight `ω` against
//! a direct scan of the views, one `ω` over several random setups; and the
//! scan's verifier against a direct prover written here — an honest scan
//! leaves the true claim `S̃(ρ) = s`; `σ + 1`, any round's value and `s + 1`
//! are each refused, as is a scan of another length; and the first round's
//! challenge moves with `σ` (the review packet's §3d, item 3). Light:
//! synthetic shapes, and tables of a few thousand entries in the scan's 22
//! variables.

mod common;

use common::{check_fold, Claims, Rng};
use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs_verify::proof::Scan;
use pcs_verify::relation::Layout;
use pcs_verify::setup::{extension, scan, setup_eval, sigma, SetupClaim};
use pcs_verify::verify::absorb_round;
use pcs_verify::{setup_need, Grouping, Schedule, Shape, SETUP_VARS};
use poly::eq_table;
use transcript::Transcript;

fn shape(num_vars: u32, columns: &[usize]) -> Shape {
    Shape {
        num_vars,
        columns: columns.to_vec(),
    }
}

/// `v` bound at `r` in its variable 0: `v[2i] + r·(v[2i+1] − v[2i])`, zero
/// past its end.
fn bind(v: &[Fp2], r: Fp2) -> Vec<Fp2> {
    let at = |i: usize| v.get(i).copied().unwrap_or(Fp2::ZERO);
    (0..v.len().div_ceil(2))
        .map(|i| at(2 * i) + r * (at(2 * i + 1) - at(2 * i)))
        .collect()
}

/// A direct prover of a scan of `omega` over `setup`, `t` the verifier's
/// transcript before `σ`: `σ`, absorbed; each round's `g(0)` and `g(2)`
/// summed over every pair of the two tables, zero past their ends, `g(2)`
/// the product of each line's values at 2, then both tables bound at the
/// round's challenge; `s`, the setup bound at every challenge, absorbed.
/// Returns the scan and its point.
fn prove(t: &mut Transcript, setup: &[Fp], omega: &[Fp2]) -> (Scan, Vec<Fp2>) {
    let mut a: Vec<Fp2> = setup.iter().map(|&x| Fp2::from(x)).collect();
    let mut b = omega.to_vec();
    let sigma = a
        .iter()
        .zip(&b)
        .fold(Fp2::ZERO, |acc, (&x, &y)| acc + x * y);
    t.append_ext(PCS_MESSAGE, &[sigma]);
    let (mut rounds, mut point) = (Vec::new(), Vec::new());
    for _ in 0..SETUP_VARS {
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
    let s = a.first().copied().unwrap_or(Fp2::ZERO);
    t.append_ext(PCS_MESSAGE, &[s]);
    (Scan { sigma, rounds, s }, point)
}

/// A transcript that has absorbed something before the scan, as a fold's has.
fn before(seed: u64) -> Transcript {
    let mut t = Transcript::new();
    t.append_ext(PCS_MESSAGE, &[Fp2::from(Fp::from_u64(seed))]);
    t
}

/// Verify `p` from the transcript `before(seed)` with `ω̃` the extension of
/// `omega`: the claim or the refusal, the point the weight was asked at, and
/// the transcript after.
fn verify(
    seed: u64,
    p: &Scan,
    omega: &[Fp2],
) -> (Result<SetupClaim, &'static str>, Vec<Fp2>, Transcript) {
    let mut t = before(seed);
    let mut asked = Vec::new();
    let got = {
        let sigma_s = sigma(&mut t, p);
        assert_eq!(sigma_s, p.sigma);
        scan(&mut t, p, |rho| {
            asked = rho.to_vec();
            extension(omega.to_vec(), rho)
        })
    };
    (got, asked, t)
}

/// A random setup prefix of `n` coefficients and a random weight of `w`
/// entries.
fn tables(rng: &mut Rng, n: usize, w: usize) -> (Vec<Fp>, Vec<Fp2>) {
    let setup = (0..n).map(|_| rng.fp()).collect();
    (setup, rng.fp2s(w))
}

/// An honest scan verifies, ends the verifier's transcript where the
/// prover's ends, and leaves the claim `S̃(ρ) = s` at the rounds' point, true
/// of the setup — of a weight shorter than the setup and of one as long.
#[test]
fn an_honest_scan_leaves_the_true_claim() {
    let mut rng = Rng(1);
    for (seed, (n, w)) in [(3000, 2500), (4096, 4096), (1, 1)].into_iter().enumerate() {
        let (setup, omega) = tables(&mut rng, n, w);
        let mut pt = before(seed as u64);
        let (p, point) = prove(&mut pt, &setup, &omega);
        assert_eq!(p.rounds.len(), SETUP_VARS);
        let (got, asked, mut vt) = verify(seed as u64, &p, &omega);
        let claim = got.expect("an honest scan verifies");
        assert_eq!((claim.rho.to_vec(), claim.s), (point.clone(), p.s));
        assert_eq!(asked, point, "the weight is asked at the claim's point");
        assert_eq!(
            setup_eval(&setup, &claim.rho),
            claim.s,
            "S̃(ρ) = s for an honest prover"
        );
        assert_eq!(
            vt.challenge(PCS_CHALLENGE),
            pt.challenge(PCS_CHALLENGE),
            "one transcript"
        );
    }
}

/// `σ + 1`, either value of any round, and `s + 1` are each refused, at the
/// scan's close; a scan of a round fewer or more, or a round of another
/// degree, before any of its messages is absorbed.
#[test]
fn a_false_sigma_round_value_or_s_is_refused() {
    let mut rng = Rng(2);
    let (setup, omega) = tables(&mut rng, 3000, 2000);
    let (honest, _) = prove(&mut before(7), &setup, &omega);
    assert!(verify(7, &honest, &omega).0.is_ok());
    let close = Err("the setup sumcheck does not close");
    let mut edits: Vec<(String, Scan)> = Vec::new();
    let mut edit = |name: String, f: &dyn Fn(&mut Scan)| {
        let mut p = honest.clone();
        f(&mut p);
        edits.push((name, p));
    };
    edit("σ + 1".into(), &|p| p.sigma += Fp2::ONE);
    edit("s + 1".into(), &|p| p.s += Fp2::ONE);
    for j in 0..SETUP_VARS {
        for v in 0..2 {
            edit(format!("round {j}'s value {v}"), &|p| {
                p.rounds[j][v] += Fp2::ONE
            });
        }
    }
    for (name, p) in &edits {
        assert_eq!(verify(7, p, &omega).0, close, "{name}");
    }
    let mut short = honest.clone();
    short.rounds.pop();
    let mut long = honest.clone();
    long.rounds.push(honest.rounds[0].clone());
    for p in [short, long] {
        assert_eq!(
            verify(7, &p, &omega).0,
            Err("the setup sumcheck has the wrong rounds")
        );
    }
    let mut low = honest.clone();
    low.rounds[3].pop();
    let mut high = honest.clone();
    high.rounds[3].push(Fp2::ZERO);
    for p in [low, high] {
        assert_eq!(
            verify(7, &p, &omega).0,
            Err("a sumcheck round has the wrong degree")
        );
    }
}

/// `σ` is absorbed before the first round's challenge: the same rounds after
/// `σ + 1` are asked at another point, its first coordinate moved (packet §3d,
/// item 3), and so cannot be fitted to `σ` after the fact.
#[test]
fn the_first_challenge_moves_with_sigma() {
    let mut rng = Rng(3);
    let (setup, omega) = tables(&mut rng, 2048, 2048);
    let (p, point) = prove(&mut before(9), &setup, &omega);
    let mut moved = p.clone();
    moved.sigma += Fp2::ONE;
    let (honest, at_honest, _) = verify(9, &p, &omega);
    let (refused, at_moved, _) = verify(9, &moved, &omega);
    assert!(honest.is_ok() && refused.is_err());
    assert_eq!(at_honest, point);
    assert_ne!(at_moved[0], at_honest[0], "ρ₁ moves with σ");
}

/// `extension` and `setup_eval` are the direct sums against `eq`: a table
/// zero past its end, a prefix whose entries past `2^n` are ignored.
#[test]
fn extension_and_setup_eval_are_the_direct_sums() {
    let mut rng = Rng(4);
    for n in [0, 1, 5, 10] {
        let point = rng.fp2s(n);
        let eq = eq_table(&point);
        for len in [0, 1, 3, 1 << n, (1 << n) + 5] {
            let prefix: Vec<Fp> = (0..len).map(|_| rng.fp()).collect();
            let direct = prefix
                .iter()
                .zip(&eq)
                .fold(Fp2::ZERO, |a, (&s, &e)| a + e * s);
            assert_eq!(setup_eval(&prefix, &point), direct, "n {n}, len {len}");
            if len <= 1 << n {
                let table: Vec<Fp2> = prefix.iter().map(|&s| Fp2::from(s)).collect();
                assert_eq!(extension(table, &point), direct, "n {n}, len {len}");
            }
        }
    }
}

/// One `ω` a fold, over several random setups: `Σ_p S[p]·ω(p)` is the views'
/// direct scan for each — so `ω` is every setup coefficient's weight, never
/// a value that happens to match one setup — at every fold of a few planner
/// batches, one with two opening slices across its groups, under either
/// grouping.
#[test]
fn the_weight_is_the_views_direct_scan_on_random_setups() {
    let batches = [
        vec![shape(12, &[4, 2])],
        vec![shape(13, &[3, 1, 2]), shape(12, &[2, 1])],
        vec![shape(12, &[260]), shape(12, &[3])],
    ];
    let mut rng = Rng(5);
    for (i, batch) in batches.iter().enumerate() {
        for g in [Grouping::Shard, Grouping::Commitment] {
            let s = Schedule::new(batch, g).expect("a table plans it");
            let root = s
                .groups
                .iter()
                .map(|g| {
                    let shape = &s.shapes[g.shard];
                    let columns = shape.columns[g.commitments.clone()].iter().sum();
                    (shape.num_vars as usize, columns)
                })
                .collect();
            let mut claims = Claims::Root(root);
            for h in 0..s.folds() {
                let parts = s.parts(h);
                // The same seed draws the same public inputs, and so one `ω`.
                let seed = 1000 * i as u64 + h as u64;
                for _ in 0..3 {
                    let setup: Vec<Fp> = (0..setup_need(&s)).map(|_| rng.fp()).collect();
                    check_fold(&parts, &claims, &setup, seed);
                }
                claims = Claims::After(Layout::new(&parts).vars());
            }
        }
    }
}
