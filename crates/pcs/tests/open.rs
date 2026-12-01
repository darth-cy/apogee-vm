//! Akita's openings, end to end at small shapes: an honest opening verifies,
//! and an opening of anything else does not; the setup claim it returns, the
//! merge of every scan's, holds, closes the proof's transcript, and is bound.

mod common;

use common::{case, prove, schedule, Case};
use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::params::OPEN_SLICE;
use pcs::proof::Response;
use pcs::relation::Layout;
use pcs::{check_claim, setup_eval, verify, Commitment, SetupClaim, Shard, SETUP_VARS};
use transcript::{Transcript, TranscriptEvent};

/// Verify `proof` of the case's one shard with `commitments` and `values`,
/// and check the setup claim it returns against the case's setup: the whole
/// of an opening's acceptance (`docs/spec/pcs.md` §7.3).
fn check(
    c: &Case,
    commitments: &[Commitment],
    values: &[Fp2],
    proof: &pcs::Proof,
) -> Result<(), pcs::Error> {
    let claim = verify_claim(c, commitments, values, proof, &mut Transcript::new())?;
    check_claim(&c.setup, &claim)
}

/// `verify`'s answer alone, in `t`: the merged setup claim, unchecked.
fn verify_claim(
    c: &Case,
    commitments: &[Commitment],
    values: &[Fp2],
    proof: &pcs::Proof,
    t: &mut Transcript,
) -> Result<SetupClaim, pcs::Error> {
    let shard = Shard {
        commitments: commitments
            .iter()
            .zip(&c.groups)
            .map(|(k, g)| (k, g.len()))
            .collect(),
        point: &c.point,
        values,
    };
    verify(t, &[shard], proof)
}

#[test]
fn an_honest_opening_verifies_and_a_false_value_does_not() {
    let c = case(1, 12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    assert_eq!(check(&c, &commitments, &c.values, &proof), Ok(()));
    let mut wrong = c.values.clone();
    wrong[1] += Fp2::ONE;
    assert!(
        check(&c, &commitments, &wrong, &proof).is_err(),
        "a false value is refused"
    );
    let mut other = commitments.clone();
    other[0].0[0][0] += Fp::ONE;
    assert!(
        check(&c, &other, &c.values, &proof).is_err(),
        "another commitment is refused"
    );
}

/// Every fold kind: the packing root, packing level 1, evaluation-trace folds
/// on the Euclidean route with and without compression, multi-stage range
/// trees, and the terminal.
#[test]
fn a_full_schedule_verifies() {
    let c = case(2, 16, &[4, 2]);
    let (s, _) = schedule(16, &[4, 2]);
    assert!(s
        .levels
        .iter()
        .any(|l| l.method == pcs::params::Method::Trace && l.s_max.is_some()));
    assert!(s.levels.iter().any(|l| !l.compress));
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    assert_eq!(check(&c, &commitments, &c.values, &proof), Ok(()));
}

/// Every message the verifier reads is bound: changing any one field of an
/// honest proof — a payload, a round, a claim, an inner image or a partial,
/// the response, a quotient, a scan's `σ`, round or `s` — is refused.
#[test]
fn every_proof_field_is_bound() {
    let c = case(3, 12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    let refused = |p: &pcs::Proof| check(&c, &commitments, &c.values, p).is_err();
    type Edit = fn(&mut pcs::Proof);
    let cases: [(&str, Edit); 26] = [
        ("opening payload", |p| p.folds[0].opening[0][0] += Fp::ONE),
        ("nonce", |p| p.folds[0].nonce ^= 1),
        ("successor image", |p| p.folds[0].successor[0][0] += Fp::ONE),
        ("terminal inner image", |p| {
            p.folds.last_mut().unwrap().successor[0][0] += Fp::ONE
        }),
        ("terminal's last inner image", |p| {
            let images = &mut p.folds.last_mut().unwrap().successor;
            *images.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
        }),
        ("range round", |p| {
            p.folds[0].range[0].rounds[0][0] += Fp2::ONE
        }),
        ("range claim", |p| p.folds[0].range[0].claims[0] += Fp2::ONE),
        ("fused round", |p| p.folds[0].fused[0][0] += Fp2::ONE),
        ("fused value", |p| p.folds[0].value += Fp2::ONE),
        ("setup σ_S", |p| p.folds[0].setup.sigma += Fp2::ONE),
        ("setup round", |p| p.folds[0].setup.rounds[0][0] += Fp2::ONE),
        ("last setup round", |p| {
            p.folds[0].setup.rounds.last_mut().unwrap()[1] += Fp2::ONE
        }),
        ("setup s", |p| p.folds[0].setup.s += Fp2::ONE),
        ("last fold's setup σ_S", |p| {
            p.folds.last_mut().unwrap().setup.sigma += Fp2::ONE
        }),
        ("last fold's setup s", |p| {
            p.folds.last_mut().unwrap().setup.s += Fp2::ONE
        }),
        ("terminal column partial", |p| {
            p.terminal.tensor.partials[1] += Fp2::ONE
        }),
        ("terminal tensor round", |p| {
            p.terminal.tensor.rounds[0][0] += Fp2::ONE
        }),
        ("terminal partial", |p| p.terminal.partials[0][0] += Fp::ONE),
        ("terminal's last partial", |p| {
            *p.terminal.partials.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
        }),
        ("terminal nonce", |p| p.terminal.nonce ^= 1),
        ("terminal response", |p| match &mut p.terminal.response {
            Response::Rice(code) => code[0] ^= 4,
            Response::Lanes(lanes) => lanes[0] += Fp::ONE,
        }),
        ("terminal quotient", |p| {
            p.terminal.quotients[0][0] += Fp::ONE
        }),
        ("terminal's last quotient", |p| {
            *p.terminal.quotients.last_mut().unwrap().last_mut().unwrap() += Fp::ONE
        }),
        ("terminal σ_T", |p| p.terminal.setup.sigma += Fp2::ONE),
        ("terminal setup round", |p| {
            p.terminal.setup.rounds[0][0] += Fp2::ONE
        }),
        ("terminal s_T", |p| p.terminal.setup.s += Fp2::ONE),
    ];
    for (name, edit) in cases {
        let mut p = proof.clone();
        edit(&mut p);
        assert!(refused(&p), "a changed {name} is refused");
    }
}

/// A root of more than `OPEN_SLICE` blocks applies the opening matrix in two
/// slices, each with its own payload (`docs/spec/pcs.md` §4), every fold one
/// payload a slice; and each payload is bound: the second changed in one
/// coefficient, dropped, lengthened, or swapped with the first, is refused.
#[test]
fn more_than_256_root_blocks_open_in_slices_each_bound() {
    let c = case(4, 12, &[260]);
    let (s, root) = schedule(12, &[260]);
    assert_eq!((root.m, root.blocks), (2, 260), "260 root blocks at m = 2");
    let proof = prove(&c, &mut Transcript::new());
    assert_eq!(proof.folds[0].opening.len(), 2, "two opening slices");
    let levels = (0..s.folds()).map(|h| s.parts(h)[0].0);
    for (h, (f, l)) in proof.folds.iter().zip(levels).enumerate() {
        assert_eq!(
            f.opening.len(),
            l.blocks.div_ceil(OPEN_SLICE),
            "fold {h}: a payload a slice"
        );
    }
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    assert_eq!(check(&c, &commitments, &c.values, &proof), Ok(()));
    type Edit = fn(&mut pcs::Proof);
    let cases: [(&str, Edit, Option<&str>); 4] = [
        (
            "a coefficient of the second payload changed",
            |p| p.folds[0].opening[1][0] += Fp::ONE,
            None,
        ),
        (
            "the second payload dropped",
            |p| drop(p.folds[0].opening.pop()),
            Some("the opening has the wrong slices"),
        ),
        (
            "the second payload lengthened",
            |p| p.folds[0].opening[1].push(Fp::ZERO),
            Some("an opening payload has the wrong length"),
        ),
        (
            "the two payloads swapped",
            |p| p.folds[0].opening.swap(0, 1),
            None,
        ),
    ];
    for (name, edit, why) in cases {
        let mut p = proof.clone();
        edit(&mut p);
        let got = check(&c, &commitments, &c.values, &p);
        match why {
            Some(why) => assert_eq!(got, Err(why), "{name}"),
            None => assert!(got.is_err(), "{name} is refused"),
        }
    }
}

/// The opening slices cut at `OPEN_SLICE` blocks: 256 root blocks are one
/// slice, 257 are two, the second of one block; and `n_d`, ranked at one
/// slice's width, is the same for both.
#[test]
fn opening_slices_cut_at_256_blocks() {
    let root = |columns: usize| schedule(12, &[columns]).1;
    let (at, over) = (root(256), root(257));
    assert_eq!((at.blocks, over.blocks), (256, 257));
    assert_eq!(Layout::new(&[(&at, vec![256])]).opens, [(0, 256)]);
    assert_eq!(
        Layout::new(&[(&over, vec![257])]).opens,
        [(0, 256), (256, 1)]
    );
    assert_eq!((at.open_blocks, over.open_blocks), (256, 256));
    assert_eq!(at.n_d, over.n_d, "n_d is ranked at one slice's width");
}

/// The claim `verify` returns is the merge's (`docs/spec/pcs.md` §7.3): at
/// `s*`, true of the setup for an honest opening, and refused by
/// `check_claim` with `s* + 1` or a coordinate of `ρ*` moved. Every merge
/// message is bound: the first round's either value, the last round's, and
/// `s*`, each changed, fail the merge's close; a round dropped or added, or
/// one of degree 3, is refused by its length.
#[test]
fn the_merged_claim_holds_and_every_merge_message_is_bound() {
    let c = case(5, 12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    let verified =
        |p: &pcs::Proof| verify_claim(&c, &commitments, &c.values, p, &mut Transcript::new());
    let claim = verified(&proof).expect("an honest opening verifies");
    assert_eq!(claim.s, proof.terminal.merge.s, "the claim is the merge's");
    assert_eq!(proof.terminal.merge.rounds.len(), SETUP_VARS);
    assert_eq!(setup_eval(&c.setup, &claim.rho), claim.s);
    assert_eq!(check_claim(&c.setup, &claim), Ok(()));
    let (mut s, mut moved) = (claim, claim);
    s.s += Fp2::ONE;
    moved.rho[SETUP_VARS - 1] += Fp2::ONE;
    for false_claim in [s, moved] {
        assert_eq!(
            check_claim(&c.setup, &false_claim),
            Err("the setup claim does not hold")
        );
    }
    type Edit = fn(&mut pcs::Proof);
    let close = "the merge does not close";
    let cases: [(&str, Edit, &str); 7] = [
        (
            "the first round's value at 0",
            |p| p.terminal.merge.rounds[0][0] += Fp2::ONE,
            close,
        ),
        (
            "the first round's value at 2",
            |p| p.terminal.merge.rounds[0][1] += Fp2::ONE,
            close,
        ),
        (
            "the last round's value at 2",
            |p| p.terminal.merge.rounds.last_mut().unwrap()[1] += Fp2::ONE,
            close,
        ),
        ("s*", |p| p.terminal.merge.s += Fp2::ONE, close),
        (
            "a round dropped",
            |p| drop(p.terminal.merge.rounds.pop()),
            "the merge has the wrong rounds",
        ),
        (
            "a round added",
            |p| p.terminal.merge.rounds.push(vec![Fp2::ZERO; 2]),
            "the merge has the wrong rounds",
        ),
        (
            "a round of degree 3",
            |p| p.terminal.merge.rounds[5].push(Fp2::ZERO),
            "a sumcheck round has the wrong degree",
        ),
    ];
    for (name, edit, why) in cases {
        let mut p = proof.clone();
        edit(&mut p);
        assert_eq!(verified(&p).map(drop), Err(why), "{name}");
    }
}

/// The merge closes the proof (`docs/spec/pcs.md` §7.2, item 8): the
/// verifier's last transcript operations are `ζ`, drawn after every other
/// message, each scan's `s` among them; then the merge's 22 rounds, each
/// absorbed before its challenge; then `s*`.
#[test]
fn the_merge_is_the_proofs_last_messages() {
    let c = case(6, 12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    let mut t = Transcript::new();
    verify_claim(&c, &commitments, &c.values, &proof, &mut t).expect("an honest opening verifies");
    let challenge = TranscriptEvent::Challenge { tag: PCS_CHALLENGE };
    let round = TranscriptEvent::Absorb {
        tag: PCS_MESSAGE,
        n: 4,
    };
    let mut merge = vec![challenge];
    for _ in 0..SETUP_VARS {
        merge.extend([round, challenge]);
    }
    merge.push(TranscriptEvent::Absorb {
        tag: PCS_MESSAGE,
        n: 2,
    });
    let log = t.event_log();
    assert!(log.len() > merge.len());
    assert_eq!(&log[log.len() - merge.len()..], merge.as_slice());
}
