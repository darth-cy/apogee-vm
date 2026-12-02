//! Akita's openings, end to end at small shapes: an honest opening verifies,
//! and an opening of anything else does not; the setup claim it returns, the
//! merge of every scan's, holds, closes the proof's transcript, and is bound.
//! Every challenge stage B adds is drawn after what it must follow, read off
//! the verifier's log; every message it adds is held to its length before it
//! is read; and at a zero opening, where neither the fused check nor the
//! terminal's scan sees them, each `σ_S` is held by its scan and `s_T` by the
//! merge.

mod common;

use common::{case, prove, schedule, zero_case, Case};
use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs::params::{lanes, Method, OPEN_SLICE};
use pcs::proof::{Profile, Response};
use pcs::relation::Layout;
use pcs::verify::{log2_ceil, recode};
use pcs::{check_claim, setup_eval, verify, Commitment, Schedule, SetupClaim, Shard, SETUP_VARS};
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

/// A message of `n` lanes in the verifier's log.
fn absorb(n: usize) -> TranscriptEvent {
    TranscriptEvent::Absorb {
        tag: PCS_MESSAGE,
        n,
    }
}

/// A challenge in the verifier's log.
const CHALLENGE: TranscriptEvent = TranscriptEvent::Challenge { tag: PCS_CHALLENGE };

/// [`SETUP_VARS`] rounds of degree 2 in the log, a scan's or the merge's:
/// each round absorbed, then its challenge.
fn rounds() -> Vec<TranscriptEvent> {
    (0..SETUP_VARS)
        .flat_map(|_| [absorb(4), CHALLENGE])
        .collect()
}

/// A scan in the log (`docs/spec/pcs.md` §4.1): `σ`, its rounds, `s`.
fn scan() -> Vec<TranscriptEvent> {
    let mut events = vec![absorb(2)];
    events.extend(rounds());
    events.push(absorb(2));
    events
}

/// A fold's last events: its last fused round (degree 3) and that round's
/// challenge, the claim `v` passed on, then its scan.
fn fold_end() -> Vec<TranscriptEvent> {
    let mut events = vec![absorb(6), CHALLENGE, absorb(2)];
    events.extend(scan());
    events
}

/// The log's last events under schedule `s`, from the terminal's partials on
/// (`docs/spec/pcs.md` §7.2, §7.3): every partial (R6), the nonce, the
/// challenges' root, the response's lanes (R7), the `n_A + 1` quotients of
/// `d − 1` coefficients, `α_T`, `τ_T`, the terminal's scan, then `ζ`, the
/// merge's rounds and `s*`.
fn terminal_tail(s: &Schedule) -> Vec<TranscriptEvent> {
    let tm = &s.terminal;
    let len = Layout::new(&s.parts(s.folds() - 1)).class();
    let mut events = vec![absorb(tm.d_a); len.div_ceil(tm.d_a * tm.m)];
    events.extend([absorb(1), CHALLENGE]);
    events.push(absorb((tm.m * tm.d_a).div_ceil(lanes(tm.s_max).1)));
    events.extend(vec![absorb(tm.d_a - 1); tm.n_a + 1]);
    events.push(CHALLENGE);
    events.extend(vec![CHALLENGE; log2_ceil(tm.n_a)]);
    events.extend(scan());
    events.push(CHALLENGE);
    events.extend(rounds());
    events.push(absorb(2));
    events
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
/// trees, and the terminal. No one schedule has them all: over every root
/// class the format admits, the planner (`docs/spec/pcs.md` §5) stops
/// compressing only at class `2^20`, after level 1, and that tail has one
/// trace level. So `2^16` rows give the trace fold with compression, and
/// `2^12`, of class `2^20`, the one without.
#[test]
fn a_full_schedule_verifies() {
    for (seed, n, compress) in [(2, 16, true), (8, 12, false)] {
        let c = case(seed, n, &[4, 2]);
        let (s, _) = schedule(n, &[4, 2]);
        assert_eq!(s.levels[0].method, Method::Pack, "2^{n}: level 1 packs");
        assert!(
            s.levels
                .iter()
                .any(|l| l.method == Method::Trace && l.s_max.is_some() && l.compress == compress),
            "2^{n}: a trace fold, compressed {compress}"
        );
        let proof = prove(&c, &mut Transcript::new());
        let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
        assert_eq!(check(&c, &commitments, &c.values, &proof), Ok(()), "2^{n}");
    }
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

/// **Every challenge stage B adds follows what it must** (`docs/spec/pcs.md`
/// §4.1, §7.2, §7.3; the review packet's §3d item 3, §4d item 1 and §5d
/// items 1 and 2), read off the verifier's log of an honest opening of every
/// fold kind. Each fold ends with its last fused round, its claim `v`, `σ_S`,
/// its scan's 22 rounds, each absorbed before its challenge, and `s`: `σ_S`
/// after `r₂` and before `ρ₁`, and no challenge between `v` and `s` but the
/// scan's own. The proof ends with the terminal's every partial and its nonce
/// before the challenges' root; the response's lanes and every quotient
/// coefficient before `α_T`; `α_T` before `τ_T`; `σ_T` after both and before
/// `ρ_T`; `s_T`; then `ζ`, after `s_T` and every other `s`; the merge's
/// rounds, each before its challenge; and `s*`, the last message.
#[test]
fn every_challenge_stage_b_adds_follows_what_it_must() {
    let c = case(7, 16, &[4, 2]);
    let (s, _) = schedule(16, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    let mut t = Transcript::new();
    verify_claim(&c, &commitments, &c.values, &proof, &mut t).expect("an honest opening verifies");
    let log = t.event_log();
    let end = fold_end();
    let ends = log
        .windows(end.len())
        .filter(|w| *w == end.as_slice())
        .count();
    assert_eq!(
        ends,
        s.folds(),
        "each fold ends with v, σ_S, its scan and s"
    );
    let tail = terminal_tail(&s);
    assert!(
        log.ends_with(&tail),
        "the terminal's partials to s*: {:?}",
        &log[log.len().saturating_sub(tail.len())..]
    );
}

/// **A message stage B adds of the wrong length is refused before it is
/// read** (`docs/spec/pcs.md` §7.2, Refusals: every message's length but the
/// Rice code's is the schedule's, and is held to it before the message is
/// read). Each is refused by its own count or degree, and the verifier's log
/// is the honest log cut where the message would start: a fold's scan of a
/// round fewer or with a round long, after the fold's `σ_S`, which the fused
/// check reads first; a partial fewer or short (R6), after the tensor
/// reduction; a lane fewer in the node profile (R7), after the challenges'
/// root; a quotient fewer or short, after the lanes; the terminal's scan of a
/// round fewer or with a round long, after `σ_T`; the merge of a round fewer,
/// after `s_T` and before `ζ`, and with a round long after `ζ`, before its
/// first round. The node profile's honest log is the native one's.
#[test]
fn a_message_stage_b_adds_of_the_wrong_length_is_refused_before_it_is_read() {
    let c = case(9, 12, &[4, 2]);
    let (s, _) = schedule(12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    let run = |p: &pcs::Proof| {
        let mut t = Transcript::new();
        let got = verify_claim(&c, &commitments, &c.values, p, &mut t).map(drop);
        (got, t.event_log().to_vec())
    };
    let (honest, log) = run(&proof);
    assert_eq!(honest, Ok(()));
    let mut node = proof.clone();
    node.terminal.response =
        recode(&s.terminal, &proof.terminal.response, Profile::Node).expect("an honest response");
    assert_eq!(run(&node), (Ok(()), log.clone()), "one transcript (R7)");

    // Where each message would start: after each fold's σ_S, the fourth
    // event of its end; after the tensor reduction, where the terminal's tail
    // starts; after its root; after the lanes; after σ_T; after s_T.
    let n = log.len();
    let end = fold_end();
    let sigma_s: Vec<usize> = (0..=n - end.len())
        .filter(|&i| log[i..i + end.len()] == end[..])
        .map(|i| i + 4)
        .collect();
    assert_eq!(sigma_s.len(), s.folds(), "each fold's end");
    let tail = terminal_tail(&s);
    assert!(log.ends_with(&tail), "the terminal's tail");
    let partials = n - tail.len();
    let lanes_at = partials + proof.terminal.partials.len() + 2;
    let merge = 2 * SETUP_VARS + 2;
    let sigma_t = n - merge - (2 * SETUP_VARS + 1);

    let count = "the setup sumcheck has the wrong rounds";
    let degree = "a sumcheck round has the wrong degree";
    let mut cases: Vec<(String, pcs::Proof, &str, usize)> = Vec::new();
    let mut edit = |name: String,
                    base: &pcs::Proof,
                    why: &'static str,
                    at: usize,
                    f: &dyn Fn(&mut pcs::Proof)| {
        let mut p = base.clone();
        f(&mut p);
        cases.push((name, p, why, at));
    };
    for (h, &at) in sigma_s.iter().enumerate() {
        edit(
            format!("fold {h}'s scan of a round fewer"),
            &proof,
            count,
            at,
            &|p| {
                p.folds[h].setup.rounds.pop();
            },
        );
        edit(
            format!("fold {h}'s scan with a round long"),
            &proof,
            degree,
            at,
            &|p| p.folds[h].setup.rounds[0].push(Fp2::ZERO),
        );
    }
    edit(
        "a partial fewer".into(),
        &proof,
        "the terminal has the wrong partials",
        partials,
        &|p| {
            p.terminal.partials.pop();
        },
    );
    edit(
        "a partial short".into(),
        &proof,
        "a terminal partial has the wrong length",
        partials,
        &|p| {
            p.terminal.partials[0].pop();
        },
    );
    edit(
        "a lane fewer".into(),
        &node,
        "the response has the wrong lanes",
        lanes_at,
        &|p| match &mut p.terminal.response {
            Response::Lanes(lanes) => {
                lanes.pop();
            }
            Response::Rice(_) => unreachable!("recoded to the node profile"),
        },
    );
    edit(
        "a quotient fewer".into(),
        &proof,
        "the terminal has the wrong quotients",
        lanes_at + 1,
        &|p| {
            p.terminal.quotients.pop();
        },
    );
    edit(
        "a quotient short".into(),
        &proof,
        "a terminal quotient has the wrong length",
        lanes_at + 1,
        &|p| {
            p.terminal.quotients[1].pop();
        },
    );
    edit(
        "the terminal's scan of a round fewer".into(),
        &proof,
        count,
        sigma_t,
        &|p| {
            p.terminal.setup.rounds.pop();
        },
    );
    edit(
        "the terminal's scan with a round long".into(),
        &proof,
        degree,
        sigma_t,
        &|p| p.terminal.setup.rounds[0].push(Fp2::ZERO),
    );
    edit(
        "the merge of a round fewer".into(),
        &proof,
        "the merge has the wrong rounds",
        n - merge,
        &|p| {
            p.terminal.merge.rounds.pop();
        },
    );
    edit(
        "the merge with a round long".into(),
        &proof,
        degree,
        n - merge + 1,
        &|p| p.terminal.merge.rounds[0].push(Fp2::ZERO),
    );
    for (name, p, why, at) in &cases {
        let (got, cut) = run(p);
        assert_eq!(got, Err(*why), "{name}");
        assert_eq!(
            cut.as_slice(),
            &log[..*at],
            "{name}: refused before it is read"
        );
    }
}

/// **At a zero opening each `σ_S` is held by its scan, and `s_T` by the merge
/// alone** (`docs/spec/pcs.md` §4.1, §7.3; the review packet's §3d item 3 and
/// §5d item 2). Every column zero makes every witness the opening folds zero.
/// Each fold's claim `v` is 0, so the fused check, `v·(m_local + σ_S) +
/// κ·v·(v + 1)`, reads no `σ_S`; and the terminal's response `z` is 0, so
/// `ω_T`, linear in it, is 0 — `σ_T` and every round of the terminal's scan
/// are 0, and its close, `s_T·ω̃_T(ρ_T)`, holds whatever `s_T`. The honest
/// opening verifies and its claim holds. Each fold's `σ_S + 1` is refused by
/// its scan, whose first challenge follows `σ_S`; and `s_T + 1`, which the
/// terminal admits, by the merge, whose `ζ` follows `s_T`.
#[test]
fn at_a_zero_opening_each_sigma_is_held_by_its_scan_and_s_t_by_the_merge() {
    let c = zero_case(10, 12, &[4, 2]);
    let proof = prove(&c, &mut Transcript::new());
    let commitments: Vec<Commitment> = c.openers.iter().map(|o| o.commitment.clone()).collect();
    assert_eq!(check(&c, &commitments, &c.values, &proof), Ok(()));
    assert!(
        proof.folds.iter().all(|f| f.value == Fp2::ZERO),
        "every fold's v is 0"
    );
    let terminal = &proof.terminal.setup;
    assert_eq!(terminal.sigma, Fp2::ZERO, "σ_T");
    assert!(
        terminal.rounds.iter().flatten().all(|&x| x == Fp2::ZERO),
        "every round of the terminal's scan is 0"
    );
    assert_ne!(terminal.s, Fp2::ZERO, "s_T is S̃(ρ_T), not 0");
    let verified = |p: &pcs::Proof| {
        verify_claim(&c, &commitments, &c.values, p, &mut Transcript::new()).map(drop)
    };
    for h in 0..proof.folds.len() {
        let mut p = proof.clone();
        p.folds[h].setup.sigma += Fp2::ONE;
        assert_eq!(
            verified(&p),
            Err("the setup sumcheck does not close"),
            "fold {h}'s σ_S"
        );
    }
    let mut p = proof.clone();
    p.terminal.setup.s += Fp2::ONE;
    assert_eq!(verified(&p), Err("the merge does not close"), "s_T");
}
