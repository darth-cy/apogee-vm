//! The add/sub statement end to end: `guests/addsub`, proved and verified
//! shard by shard.
//!
//! **Every test here is `#[ignore]`d, and runs by name with
//! `--include-ignored --test-threads=1`** — the execution family's shard is
//! `2^20` rows, the timestamp channel's floor, one statement's proof peaks at
//! about 3.9 GB, and CI does not run them. What needs no proof — the wire
//! forms, the key's load rules, the statement's refusals, the circuit row by
//! row — is in `crates/verifier-core/tests` and
//! `crates/checker/tests/families.rs`, and runs in ordinary CI.

mod common;

use constants::{family, transcript_tags as tags};
use prover::{
    global_commit_phase, open_batch, prove_shard, prove_shard_columns, public_inputs,
    shard_columns, statement_inputs, ProverSetup, ProvingContext,
};
use trace::TraceArchive;
use transcript::TranscriptEvent::{self, Absorb, Challenge};
use verifier::{verify_shard, Opening, PublicInputs, ShardProof, VerifyError};
use verifier_core::{global_commit, reduce_shard, statement_shards};

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const INIT: u32 = family::INIT_TEARDOWN;

/// The whole statement, streamed: the setup, the execution's archive — read
/// for its log, never proved from — and the statement with its shard proofs
/// and each shard's opening, the batch of that shard alone.
fn proved() -> (
    ProverSetup,
    TraceArchive,
    PublicInputs,
    Vec<ShardProof>,
    Vec<Opening>,
) {
    let setup = common::setup();
    // The archive is built and **not** proved from: the log's self-check below
    // reads it, which is a reading of the execution and not a proving path
    // (`docs/spec/streaming.md` §1).
    let archive = common::archive(&setup.program);
    let (public, proofs, openings) = common::streamed_shards(&setup, &common::empty_io());
    (setup, archive, public, proofs, openings)
}

/// The byte length a proof of `artifact` has: `docs/spec/proof.md` §9's
/// layout, every count read off the circuit and its opening shape. The
/// opening is its batch's, not the proof's.
fn proof_bytes(a: &constraints::CircuitArtifact) -> usize {
    let transitions: usize = (0..a.depth())
        .map(|k| {
            let claims = a.layer_width(k) as usize * if a.layers[k].halving { 2 } else { 1 };
            4 + 64 * a.layer_vars(k + 1) as usize + 4 + 16 * claims
        })
        .sum();
    let (slices, len) = verifier_core::opening_shape(a).commitment_shape(a.witness.len());
    4 + 4 + 16 + 16 + (4 + slices * (4 + 8 * len)) + (4 + 16 * a.outputs.len()) + 4 + transitions
}

// ---------------------------------------------------------------------------
// The statement proves and every shard verifies
// ---------------------------------------------------------------------------

/// The tiny guest decodes into exactly the add/sub family and the window
/// families, every pc claimed by the first; its trace self-checks; the
/// streaming prover proves one `INIT_TEARDOWN` shard, one `ADD_SUB_LUI_AUIPC`
/// shard and one shard of each public window; `verify_shard` accepts each
/// against one statement, with the opening of its batch alone; and every
/// proof has its circuit's shape — its round counts, its claim counts, and a
/// byte length that is a function of the key and the family alone. (The emulator's reading of the same guest is
/// `crates/emulator/tests/guests.rs`': the exit status and the journal, and
/// nothing below that.)
#[test]
#[ignore = "2^20 rows: one statement's proof peaks at 3.9 GB"]
fn a1_the_tiny_guest_proves_and_both_shards_verify() {
    let (setup, archive, public, proofs, openings) = proved();
    let config = &setup.program.config;
    assert_eq!(
        config.families,
        vec![
            (ADD, 1 << 20),
            (INIT, 1 << 16),
            (family::ZERO_WINDOWS, 1 << 16),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, 1 << 16)
        ]
    );
    let table = setup.program.tables.family(ADD).expect("the add/sub table");
    let live = (0..table.height as usize)
        .filter(|r| table.is_live(*r))
        .count();
    assert_eq!(live, 39, "every instruction of addsub is the family's");
    assert_eq!(
        archive.memory_log().self_check(&trace::InitialMemory {
            image: &setup.program.image,
            public_input: &archive.io_streams().input,
            advice: archive.advice(),
        }),
        Ok(())
    );
    // One entry per config family, in the config's order — which is ascending
    // `FamilyId`, so the public-value and advice families follow
    // `INIT_TEARDOWN` and `ZERO_WINDOWS`. Only `ADD` owns cycles here
    // (`trace::plan_shards`).
    assert_eq!(
        archive.cycle_profile().counts,
        vec![
            (ADD, 39),
            (INIT, 0),
            (family::ZERO_WINDOWS, 0),
            (family::PUBLIC_INPUT, 0),
            (family::PUBLIC_OUTPUT, 0),
            (family::ADVICE_WINDOWS, 0),
        ]
    );

    // The two public value families are in every config and prove one
    // shard each whatever the program does, and `ADVICE_WINDOWS` proves none
    // for a program with no advice (`docs/spec/public-values.md` §4).
    assert_eq!(public.shard_counts, vec![1, 1, 0, 1, 1, 0]);
    assert!(public.windows.is_empty(), "addsub touches no RAM");
    assert_eq!(public.exit_status, common::RESULT);
    assert!(public.input.is_empty() && public.output.is_empty());
    let shards: Vec<(u32, u32)> = proofs.iter().map(|p| (p.family, p.shard_index)).collect();
    assert_eq!(
        shards,
        vec![
            (INIT, 0),
            (ADD, 0),
            (family::PUBLIC_INPUT, 0),
            (family::PUBLIC_OUTPUT, 0)
        ]
    );

    for (proof, opening) in proofs.iter().zip(&openings) {
        assert_eq!(
            verify_shard(&setup.vk, proof, opening, &public, 0).map(|_| ()),
            Ok(())
        );
        let circuit = setup.vk.circuit(proof.family).expect("a circuit");
        let a = &circuit.artifact;
        assert_eq!(
            proof.gkr.layers.len(),
            a.depth(),
            "one transition per gate list"
        );
        for (k, layer) in proof.gkr.layers.iter().enumerate() {
            assert_eq!(
                layer.rounds.len(),
                a.layer_vars(k + 1) as usize,
                "transition {k}"
            );
            let claims = a.layer_width(k) as usize * if a.layers[k].halving { 2 } else { 1 };
            assert_eq!(layer.final_evals.len(), claims, "transition {k}");
        }
        assert_eq!(proof.gkr.layers[0].final_evals.len(), a.committed().len());
        assert_eq!(proof.outputs.len(), 2 + 2 * circuit.channels.len());
        assert_eq!(proof.to_bytes().len(), proof_bytes(a));
    }
}

// ---------------------------------------------------------------------------
// Statement twins
// ---------------------------------------------------------------------------

fn statement_refusal<T: std::fmt::Debug>(result: Result<T, VerifyError>, what: &str) {
    assert!(
        matches!(result, Err(VerifyError::Statement(_))),
        "{what}: expected a Statement refusal, got {result:?}"
    );
}

/// The honest proofs, checked against a statement they were not made for:
/// another program identity, another public I/O digest, another static
/// `VmConfig`, other shard counts and other public inputs altogether — each
/// refused as `Statement`, for every shard.
/// So is a statement whose memory commitments are swapped or replaced.
#[test]
#[ignore = "2^20 rows: one statement's proof peaks at 3.9 GB"]
fn a5_every_statement_twin_is_refused_as_statement() {
    let (setup, _, public, proofs, openings) = proved();
    let vk = &setup.vk;
    for (proof, o) in proofs.iter().zip(&openings) {
        let mut k = vk.clone();
        k.identity.0[0] += field::Fp::ONE;
        statement_refusal(verify_shard(&k, proof, o, &public, 0), "identity");

        let mut p = public.clone();
        p.output = vec![42];
        statement_refusal(verify_shard(vk, proof, o, &p, 0), "the public I/O digest");

        let mut k = vk.clone();
        k.config.bytecode_size_words += 1;
        statement_refusal(
            verify_shard(&k, proof, o, &public, 0),
            "the static VmConfig",
        );
        let mut k = vk.clone();
        k.config.families[0].1 = 1 << 22;
        statement_refusal(verify_shard(&k, proof, o, &public, 0), "a static height");

        let mut p = public.clone();
        p.shard_counts[0] = 2;
        statement_refusal(verify_shard(vk, proof, o, &p, 0), "the add/sub shard count");
        let mut p = public.clone();
        p.shard_counts[2] = 1;
        p.windows = vec![1];
        p.memory_roots.insert(1, p.memory_roots[0]);
        statement_refusal(
            verify_shard(vk, proof, o, &p, 0),
            "a zero-window shard added",
        );

        let mut p = public.clone();
        p.memory_commitments.swap(0, 1);
        statement_refusal(
            verify_shard(vk, proof, o, &p, 0),
            "two memory commitments swapped",
        );
        let mut p = public.clone();
        p.memory_commitments[1].0[0][0] += field::Fp::ONE;
        statement_refusal(
            verify_shard(vk, proof, o, &p, 0),
            "a memory commitment replaced",
        );

        let mut p = public.clone();
        p.input = vec![0, 0, 0, 0];
        statement_refusal(verify_shard(vk, proof, o, &p, 0), "other public inputs");
    }
}

/// Step 10's first check is the one link between the roots a shard's proof
/// establishes and the roots reconciliation multiplies: the statement's roots
/// are not absorbed. A statement whose init shard's root pair is scaled by one
/// constant still reconciles, so that shard's proof is what refuses it — while
/// the add/sub shard, whose own roots are untouched, accepts it. That is why a
/// statement is verified only when every one of its shards is.
#[test]
#[ignore = "2^20 rows: one statement's proof peaks at 3.9 GB"]
fn a_statement_root_that_is_not_its_proofs_is_refused_by_that_shard() {
    let (setup, _, public, proofs, openings) = proved();
    assert_eq!((proofs[0].family, proofs[1].family), (INIT, ADD));
    let seven = field::Fp::from_u64(7);
    let mut forged = public.clone();
    let [read, write] = forged.memory_roots[0];
    forged.memory_roots[0] = [read * seven, write * seven];
    assert_eq!(
        verify_shard(&setup.vk, &proofs[0], &openings[0], &forged, 0),
        Err(VerifyError::MemoryArgument(
            "the shard's roots are not the statement's"
        ))
    );
    assert_eq!(
        verify_shard(&setup.vk, &proofs[1], &openings[1], &forged, 0).map(|_| ()),
        Ok(())
    );
}

// ---------------------------------------------------------------------------
// The transcript schedule
// ---------------------------------------------------------------------------

/// A walker over the GKR events: a batch or child challenge is drawn only after
/// every claim it reduces is absorbed, and after each reduction exactly one
/// point is outstanding. Returns the index of the last GKR event.
fn one_claim_after_each_batch(a: &constraints::CircuitArtifact, log: &[TranscriptEvent]) -> usize {
    let depth = a.depth();
    let (mut outstanding, mut batches, mut last) = (0usize, 0usize, 0usize);
    let mut previous: Option<TranscriptEvent> = None;
    for (i, event) in log.iter().enumerate() {
        match *event {
            Absorb {
                tag: tags::GKR_OUTPUTS,
                ..
            } => outstanding = 1,
            Challenge {
                tag: tags::GKR_BATCH,
            } => {
                assert_eq!(outstanding, 1, "a batch reduces one outstanding point");
                assert!(matches!(
                    previous,
                    Some(Absorb {
                        tag: tags::GKR_LAYER_CLAIMS,
                        ..
                    }) | Some(Absorb {
                        tag: tags::GKR_OUTPUTS,
                        ..
                    }) | Some(Challenge {
                        tag: tags::GKR_CHILD
                    })
                ));
                outstanding = 0;
                batches += 1;
            }
            Absorb {
                tag: tags::GKR_LAYER_CLAIMS,
                n,
            } => {
                let k = depth - batches;
                let points = if a.layers[k].halving { 2 } else { 1 };
                assert_eq!(outstanding, 0);
                assert_eq!(n, 2 * points * a.layer_width(k) as usize);
                outstanding = points;
                last = i;
            }
            Challenge {
                tag: tags::GKR_CHILD,
            } => {
                assert_eq!(outstanding, 2, "the child challenge follows both children");
                outstanding = 1;
                last = i;
            }
            _ => {}
        }
        previous = Some(*event);
    }
    assert_eq!(batches, depth, "one batch per transition");
    assert_eq!(outstanding, 1, "the base claims sit at one point");
    last
}

/// The GKR engine's transcript events over `a`, as `docs/spec/gkr.md` §5.2
/// writes them, from the artifact's shape alone. Every message carries `Fp2`
/// values, two lanes each.
fn gkr_schedule(a: &constraints::CircuitArtifact) -> Vec<TranscriptEvent> {
    let depth = a.depth();
    let mut events = vec![Absorb {
        tag: tags::GKR_OUTPUTS,
        n: 2 * a.outputs.len(),
    }];
    for k in (0..depth).rev() {
        events.push(Challenge {
            tag: tags::GKR_BATCH,
        });
        for _ in 0..a.layer_vars(k + 1) {
            events.push(Absorb {
                tag: tags::SUMCHECK_ROUND,
                n: 2 * 4,
            });
            events.push(Challenge {
                tag: tags::SUMCHECK_CHALLENGE,
            });
        }
        let halving = a.layers[k].halving;
        events.push(Absorb {
            tag: tags::GKR_LAYER_CLAIMS,
            n: 2 * a.layer_width(k) as usize * if halving { 2 } else { 1 },
        });
        if halving {
            events.push(Challenge {
                tag: tags::GKR_CHILD,
            });
        }
    }
    events
}

/// On every shard's real transcript: the seed, the window and the witness
/// commitment first, then `g` and `β`, then the GKR schedule with at most one
/// outstanding point after each batch, top to bottom, and nothing after it:
/// the shard digest ends it. The shard's opening runs in the transcript of
/// its opening batch, the shard alone: the global digest and the range, the
/// shard's digest, then the opening's messages and nothing else. Every base
/// claim is at one point — the prover asserts it, and the verifier's
/// reduction re-derives the same point and opens there — and the global
/// transcript draws nothing before the boundary, which follows every shard's
/// memory commitment.
#[test]
#[ignore = "2^20 rows: one statement's proof peaks at 3.9 GB"]
fn a6_a8_every_base_claim_is_at_one_point_and_the_schedule_holds() {
    let setup = common::setup();
    let archive = common::archive(&setup.program);
    let inputs = statement_inputs(&setup, &archive).unwrap();
    let global = global_commit_phase(&setup.vk, &inputs, 0);
    let ctx = ProvingContext {
        setup: &setup,
        global: global.clone(),
    };

    // The global transcript: the boundary, then the five memory challenges
    // and the digest, and nothing drawn before.
    let g = global_commit(&setup.vk, &global.statement, 0);
    let log = g.transcript.event_log();
    let first_challenge = log
        .iter()
        .position(|e| matches!(e, Challenge { .. }))
        .unwrap();
    assert_eq!(
        log[first_challenge - 1],
        Absorb {
            tag: tags::MEMORY_BOUNDARY,
            n: 95
        }
    );
    assert_eq!(
        first_challenge + 6,
        log.len(),
        "five memory challenges and the digest"
    );
    assert_eq!(g.digest, global.digest);

    let mut proofs = Vec::new();
    let mut openings = Vec::new();
    let shards = statement_shards(&setup.vk.config, &inputs.shard_counts);
    for (at, (family, index)) in shards.into_iter().enumerate() {
        let columns = shard_columns(&setup, &archive, family, index, &inputs.windows).unwrap();
        let (proof, held, log) = prove_shard_columns(&ctx, family, index, columns);
        let a = &setup.vk.circuit(family).unwrap().artifact;

        assert_eq!(
            log[..5],
            [
                Absorb {
                    tag: tags::SHARD_SEED,
                    n: 4
                },
                Absorb {
                    tag: tags::SHARD_TS_WINDOW,
                    n: 2
                },
                Absorb {
                    tag: tags::WITNESS_COMMITMENT,
                    n: proof.witness_commitment.0.concat().len()
                },
                Challenge {
                    tag: tags::LOOKUP_CHALLENGE
                },
                Challenge {
                    tag: tags::LOOKUP_CHALLENGE
                },
            ]
        );
        assert_eq!(
            log[5],
            Absorb {
                tag: tags::GKR_OUTPUTS,
                n: 2 * a.outputs.len()
            }
        );
        let last_gkr = one_claim_after_each_batch(a, &log);
        // And the schedule event for event, `docs/spec/gkr.md` §5.2: the
        // outputs, then per transition from the top the batch, every round's
        // cubic and challenge, the claims, and a halving transition's child
        // challenge.
        assert_eq!(log[5..=last_gkr], gkr_schedule(a)[..], "the GKR schedule");
        // Nothing after the pass: S5 digests the shard transcript there.
        assert_eq!(
            last_gkr + 1,
            log.len(),
            "the shard transcript ends with the GKR pass"
        );

        // The opening batch of this shard alone, in its own transcript: O1 the
        // global digest and the range, O2 the shard's digest, then the opening
        // and nothing else.
        let at = at as u32;
        let (batch, log) = open_batch(&ctx, at, None, vec![held]);
        assert_eq!([batch.start, batch.end], [at, at + 1]);
        assert_eq!(
            log[..2],
            [
                Absorb {
                    tag: tags::OPENING_BATCH,
                    n: 4
                },
                Absorb {
                    tag: tags::SHARD_DIGEST,
                    n: 8
                },
            ]
        );
        let pcs_tags = [tags::PCS_MESSAGE, tags::PCS_CHALLENGE];
        assert!(log.len() > 2, "the opening follows the digests");
        assert!(
            log[2..].iter().all(|e| match e {
                Absorb { tag, .. } | Challenge { tag } => pcs_tags.contains(tag),
            }),
            "only the opening follows the digests"
        );
        proofs.push(proof);
        openings.push(batch.opening);
    }

    // The verifier re-derives the one point every base claim is at.
    let public = public_inputs(&global, &proofs);
    for (proof, opening) in proofs.iter().zip(&openings) {
        let claim = reduce_shard(&setup.vk, proof, opening, &public, 0)
            .unwrap_or_else(|e| panic!("the honest shard verifies: {e}"));
        assert_eq!(
            verify_shard(&setup.vk, proof, opening, &public, 0),
            Ok(claim),
            "verify_shard is reduce_shard, its setup claim the same"
        );
    }
    // And `prove_shard`, the per-shard entry point, is these same steps.
    let again = prove_shard(&ctx, &archive, ADD, 0);
    assert_eq!(again, proofs[1]);
}
