//! Akita-G, the wrap layer's opening (`docs/spec/pcs.md` §9): a batch and W's
//! two fixed prefix columns, opened under P2BN254 in direct mode with the
//! exact terminal, round-trips and leaves no claim; so does one without the
//! columns; every field of its proof altered, and the claim the columns
//! discharge, is refused, never by a panic; and neither profile's verifier
//! takes the other's proof.

mod common;

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::OnceLock;

use common::{batch, fp2, open_with, shards, Batch};
use field::{Fp, Fp2};
use pcs::params::Profile;
use pcs::proof::{Fold, Terminal};
use pcs::{commit, open_g, prefix_columns, setup_eval, verify_g, Opener, Prefix, Proof, Schedule};
use pcs::{SetupClaim, Shape, Source};
use poly::MultilinearPoly;
use transcript::{Suite, Transcript};

/// The prefix's variables here: two columns of `2^12`.
const N: usize = 13;

/// Two shards, whose G schedule has a packing level and a trace level after
/// the root.
const SHAPES: [(u32, &[usize]); 2] = [(13, &[3, 1, 2]), (12, &[150, 100])];

struct G {
    batch: Batch,
    shape: Shape,
    opener: Opener,
    claim: SetupClaim<N>,
    proof: Proof,
}

fn g() -> &'static G {
    static G: OnceLock<G> = OnceLock::new();
    G.get_or_init(|| {
        let batch = batch(7, &SHAPES, &[]);
        let setup = batch.setup.prefix();
        let columns = prefix_columns(setup, N);
        let refs: Vec<&MultilinearPoly> = columns.iter().collect();
        let shape = Shape {
            num_vars: N as u32 - 1,
            columns: vec![2],
        };
        let opener = commit(setup, &shape.root().unwrap(), &Source::Columns(&refs));
        let mut rng = test_support::Rng::new(7);
        let rho: [Fp2; N] = core::array::from_fn(|_| fp2(&mut rng));
        let s = setup_eval(setup, &rho);
        let claim = SetupClaim { rho, s };
        let proof = open_with(&batch, |sh| {
            open_g(&mut wrap(), setup, sh, Some((&opener, &claim)))
        });
        G {
            batch,
            shape,
            opener,
            claim,
            proof,
        }
    })
}

fn wrap() -> Transcript {
    Transcript::of(Suite::P2BN254)
}

fn verify(claim: &SetupClaim<N>, proof: &Proof) -> Result<(), pcs::Error> {
    let g = g();
    let commitment = &g.opener.commitment;
    let prefix = Some(Prefix { commitment, claim });
    let (setup, sh) = (g.batch.setup.prefix(), shards(&g.batch));
    verify_g(&mut wrap(), setup, &sh, prefix, proof)
}

/// The batch with the prefix columns round-trips and leaves no claim, its
/// slices narrow; without them it round-trips too; and Akita-R refuses the
/// proof, as Akita-G refuses Akita-R's.
#[test]
fn an_akita_g_batch_round_trips() {
    let g = g();
    assert_eq!(verify(&g.claim, &g.proof), Ok(()));
    assert_eq!(g.proof.prefix.len(), 2);
    let mut shapes: Vec<Shape> = g.batch.shards.iter().map(|s| s.shape.clone()).collect();
    shapes.push(g.shape.clone());
    let s = Schedule::plan_in(Profile::G, &shapes).unwrap();
    let narrow = s
        .levels
        .iter()
        .all(|l| l.slice_blocks <= 4 && l.open_blocks <= 4);
    assert!(narrow && s.groups.iter().all(|g| g.level.open_blocks <= 4));

    let (setup, sh) = (g.batch.setup.prefix(), shards(&g.batch));
    let bare = open_with(&g.batch, |o| open_g::<N>(&mut wrap(), setup, o, None));
    assert!(bare.prefix.is_empty() && bare.terminal.quotients.is_empty());
    assert_eq!(verify_g::<N>(&mut wrap(), setup, &sh, None, &bare), Ok(()));
    assert_eq!(
        pcs::verify(&mut wrap(), &sh, &g.proof),
        Err("an Akita-R opening has prefix values")
    );
    let r = open_with(&g.batch, |o| pcs::open(&mut wrap(), setup, o));
    assert!(verify_g::<N>(&mut wrap(), setup, &sh, None, &r).is_err());
}

/// Every field of the proof altered — the prefix values, each fold's every
/// message, an Akita-R scan added, every terminal message, a quotient, a scan
/// or a merge added — and the claim's `s*` or a coordinate of `ρ*`, each is
/// refused, never by a panic.
#[test]
#[allow(clippy::type_complexity)]
fn every_field_and_the_claim_are_bound() {
    let g = g();
    let top = g.claim.rho[N - 1];
    let mut twins: Vec<(String, Proof)> = Vec::new();
    let mut twin = |name: String, f: &dyn Fn(&mut Proof)| {
        let mut p = g.proof.clone();
        f(&mut p);
        if p != g.proof {
            twins.push((name, p));
        }
    };
    twin("v₀".into(), &|p| p.prefix[0] += Fp::ONE);
    // Both values moved along the claim's line: only the opening sees it.
    twin("v₀, v₁ on the line".into(), &|p| {
        p.prefix[0] += top;
        p.prefix[1] -= Fp2::ONE - top;
    });
    twin("a value dropped".into(), &|p| p.prefix.truncate(1));
    let folds: [(&str, fn(&mut Fold)); 10] = [
        ("tensor", |f| {
            f.tensor.iter_mut().for_each(|t| t.partials[0] += Fp::ONE)
        }),
        ("norm", |f| f.norm = f.norm.map(|n| n + Fp::ONE)),
        ("opening", |f| f.opening[0][0] += Fp::ONE),
        ("nonce", |f| f.nonce ^= 1),
        ("successor", |f| f.successor[0][0] += Fp::ONE),
        ("range", |f| f.range[0].rounds[0][0] += Fp::ONE),
        ("claims", |f| f.range[0].claims[0] += Fp::ONE),
        ("fused", |f| f.fused[0][0] += Fp::ONE),
        ("value", |f| f.value += Fp::ONE),
        ("a scan", |f| f.setup.sigma += Fp::ONE),
    ];
    for h in 0..g.proof.folds.len() {
        for (name, edit) in folds {
            twin(format!("{h}: {name}"), &|p| edit(&mut p.folds[h]));
        }
    }
    let terminal: [(&str, fn(&mut Terminal)); 7] = [
        ("tensor", |t| t.tensor.rounds[0][0] += Fp::ONE),
        ("partial", |t| t.partials[0][0] += Fp::ONE),
        ("nonce", |t| t.nonce ^= 1),
        ("response", |t| t.response[0] ^= 2),
        ("a quotient", |t| t.quotients.push(vec![])),
        ("a scan", |t| t.setup.s += Fp::ONE),
        ("a merge", |t| t.merge.s += Fp::ONE),
    ];
    for (name, edit) in terminal {
        twin(format!("terminal: {name}"), &|p| edit(&mut p.terminal));
    }
    let mut claims = vec![("s*".to_string(), g.claim)];
    claims[0].1.s += Fp::ONE;
    for j in [0, N - 2, N - 1] {
        let mut c = g.claim;
        c.rho[j] += Fp::ONE;
        claims.push((format!("ρ*_{j}"), c));
    }
    let tried = twins
        .iter()
        .map(|(name, p)| (name, &g.claim, p))
        .chain(claims.iter().map(|(name, c)| (name, c, &g.proof)));
    let admitted: Vec<String> = tried
        .filter_map(
            |(name, c, p)| match catch_unwind(AssertUnwindSafe(|| verify(c, p))) {
                Ok(Err(_)) => None,
                Ok(Ok(())) => Some(format!("{name}: admitted")),
                Err(_) => Some(format!("{name}: a panic")),
            },
        )
        .collect();
    assert!(admitted.is_empty(), "{admitted:#?}");
}
