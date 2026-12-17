//! What `reduce_shard` decides before and around a proof,
//! `docs/spec/proof.md` §2, §5 and §6: the global and batch transcripts'
//! messages in their order, every `NonzeroExit`, `Statement` and `Malformed`
//! refusal — each the class its step names, none a panic — and an opening
//! batch handing every shard's commitments and claims to the opening. The
//! proofs themselves are `crates/prover/tests` and
//! `crates/checker/tests/tamper.rs`.

mod common;

use common::{shell, statement, tall_block, tall_vk, vk, ADD, INIT, ZERO};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use gkr_verify::SumcheckProof;
use transcript::TranscriptEvent::{Absorb, Challenge};
use transcript::{io_digest, Digest, Suite, Transcript};
use verifier_core::{
    absorb_commitment, absorb_statement_descriptor, batch_transcript, boundary_scalars,
    check_statement_rows, committed_groups, derive_global_phase, global_commit, identity_digest,
    memory_slots, reduce_shard, shard_challenges, shard_transcript, statement_rows,
    statement_shards, verify_global_memory, verify_opening_batch, BlockProof, ColumnClaims,
    Commitment, Opening, OpeningBatch, VerifyError, VmConfig, MAX_STATEMENT_ROWS,
};

fn refusal(
    vk: &verifier_core::VerifyingKey,
    proof: &verifier_core::ShardProof,
    public: &verifier_core::PublicInputs,
) -> VerifyError {
    match reduce_shard(vk, proof, &Opening::default(), public, 0) {
        Ok(_) => panic!("refused"),
        Err(e) => e,
    }
}

/// G1 to G9, event for event: the suite's version and layer, the
/// descriptor's two messages, the identity's 8 lanes, the I/O digest's 8
/// lanes, per position its family and window and then its memory commitment,
/// the boundary, five memory challenges, the digest.
#[test]
fn the_global_transcript_is_the_frozen_order() {
    let (key, public) = (vk(), statement());
    let g = global_commit(&key, &public, 0);
    let log: Vec<_> = g.transcript.event_log().to_vec();
    let absorb = |tag, n| Absorb { tag, n };
    let mut want = vec![
        // `[PROTOCOL_VERSION, layer]`.
        absorb(tags::PROTOCOL_SUITE, 2),
        // Six families: add/sub, the two RAM window ones, the public pair and
        // advice.
        absorb(tags::VM_CONFIG, 2 * 6 + 1),
        absorb(tags::SHARD_COUNTS, 6),
        absorb(tags::PROGRAM_IDENTITY, 8),
        absorb(tags::PUBLIC_INPUTS, 8),
    ];
    // G6a, per statement position in order: `[family, window]`, then its
    // memory commitment's payloads.
    for c in &public.memory_commitments {
        want.push(absorb(tags::SHARD_POSITION, 2));
        want.push(absorb(tags::MEMORY_COMMITMENT, c.0.concat().len()));
    }
    want.push(absorb(tags::MEMORY_BOUNDARY, 95));
    want.extend(
        [Challenge {
            tag: tags::MEMORY_CHALLENGE,
        }; 5],
    );
    want.push(Challenge {
        tag: tags::GLOBAL_STATE_DIGEST,
    });
    assert_eq!(log, want);
    assert_eq!(
        statement_shards(&key.config, &public),
        vec![(INIT, 0), (ADD, 0), (common::PIN, 0), (common::POUT, 0)]
    );

    // Every statement field moves the digest but the exit status, held to 0
    // at step 0 and to x10's final value at step 10b: the order and the
    // window ids among them, at G6a.
    let digest = g.digest;
    let moved = |edit: fn(&mut verifier_core::PublicInputs)| {
        let mut p = statement();
        edit(&mut p);
        global_commit(&key, &p, 0).digest != digest
    };
    assert!(moved(|p| p.input.push(0)));
    assert!(moved(|p| p.output.push(0)));
    assert!(moved(|p| p.boundary.reg_ts[3] += 1));
    assert!(moved(|p| p.boundary.pc_ts += 1));
    assert!(moved(|p| p.boundary.reg_values[0] += 1));
    assert!(moved(|p| {
        p.shard_counts[2] = 1;
        p.order.push(ZERO);
        p.windows.push(1);
        p.memory_commitments.push(common::memory_zeros(ZERO, 16));
    }));
    // A zero window's id, at its position: G6a's second lane.
    let windowed = |id: u32| {
        let mut p = statement();
        p.shard_counts[2] = 1;
        p.order.push(ZERO);
        p.windows.push(id);
        p.memory_commitments.push(common::memory_zeros(ZERO, 16));
        global_commit(&key, &p, 0).digest
    };
    assert_ne!(windowed(1), windowed(2));
    // Two positions swapped: another order, another statement.
    assert!(moved(|p| {
        p.order.swap(0, 1);
        p.memory_commitments.swap(0, 1);
    }));
    assert!(moved(|p| p.memory_commitments[1].0[0][0] += Fp::ONE));
    assert!(!moved(|p| p.exit_status += 1));
    let mut k = vk();
    k.identity.0[0] += Fp::ONE;
    assert_ne!(global_commit(&k, &public, 0).digest, digest);
}

/// The setup commitments — a family's decoded table, the image column and the
/// generic table among their columns — are bound into every challenge of the
/// statement and so of every shard seeded from it: a key whose setup
/// commitment moved has another identity, and is another statement.
#[test]
fn the_setup_commitments_are_bound_into_every_challenge() {
    let (key, public) = (vk(), statement());
    let honest = global_commit(&key, &public, 0);
    for i in [0, 1] {
        let mut k = vk();
        k.setup_commitments[i].0[0][0] += Fp::ONE;
        k.identity = identity_digest(
            k.code_version,
            &k.config,
            k.entry_pc,
            &k.setup_commitments,
            &k.circuits,
        );
        assert_ne!(
            k.identity, key.identity,
            "family {i}'s setup moves the identity"
        );
        let moved = global_commit(&k, &public, 0);
        assert_ne!(moved.memory, honest.memory);
        assert_ne!(moved.digest, honest.digest);
    }
}

/// **G1 absorbs the layer, which fixes the suite** (`docs/spec/proof.md`
/// §2, `docs/spec/transcript.md`, Suites): its message is `[PROTOCOL_VERSION,
/// layer]`, two lanes whatever the layer, so the script is one at every layer
/// and the values are not. At layers 0, 1, 255 and 256 the transcript rebuilt
/// by hand — G1 written out, G2 to G9 as `global_commit` runs them, A64's
/// sponges to 255 and P2BN254's at 256, G6's digest's three among them —
/// draws `global_commit`'s challenges and digest, and `derive_global_phase`
/// replays the layer it is given and carries its suite; the four layers'
/// digests and memory challenges differ pairwise.
#[test]
fn g1_absorbs_the_layer() {
    let (key, public) = (vk(), statement());
    let layers = [0, 1, 255, constants::MAX_LAYER];
    let globals: Vec<_> = layers
        .iter()
        .map(|&layer| global_commit(&key, &public, layer))
        .collect();
    for (g, &layer) in globals.iter().zip(&layers) {
        let suite = [Suite::A64, Suite::P2BN254][usize::from(layer == 256)];
        let log = g.transcript.event_log();
        assert_eq!(
            log[0],
            Absorb {
                tag: tags::PROTOCOL_SUITE,
                n: 2
            },
            "layer {layer}"
        );
        assert_eq!(
            log,
            globals[0].transcript.event_log(),
            "layer {layer}: one script at every layer"
        );

        let (memory, digest) = by_hand(&key, &public, layer, suite);
        assert_eq!(memory, g.memory, "layer {layer}");
        assert_eq!(digest, g.digest, "layer {layer}");

        let replay =
            derive_global_phase(&key, &public, layer).expect("a statement the key describes");
        assert_eq!(
            (replay.memory, replay.digest, replay.suite),
            (g.memory, g.digest, suite),
            "layer {layer}: the replay is at the layer given, under its suite"
        );
    }
    for i in 0..layers.len() {
        for j in i + 1..layers.len() {
            let (a, b) = (&globals[i], &globals[j]);
            let pair = (layers[i], layers[j]);
            assert_ne!(a.digest, b.digest, "layers {pair:?}");
            for (k, (x, y)) in a.memory.iter().zip(&b.memory).enumerate() {
                assert_ne!(x, y, "layers {pair:?}: memory challenge {k}");
            }
        }
    }
}

/// G1 to G9 rebuilt by hand at `layer`, every sponge under `suite`: the
/// memory challenges and the global state digest.
fn by_hand(
    key: &verifier_core::VerifyingKey,
    public: &verifier_core::PublicInputs,
    layer: u32,
    suite: Suite,
) -> ([Fp2; 5], Fp2) {
    let mut t = Transcript::of(suite);
    t.append_scalars(
        tags::PROTOCOL_SUITE,
        &[
            Fp::from_u64(constants::PROTOCOL_VERSION as u64),
            Fp::from_u64(layer as u64),
        ],
    );
    absorb_statement_descriptor(&mut t, &key.config, &public.shard_counts);
    t.append_scalars(tags::PROGRAM_IDENTITY, &key.identity.0);
    // G6, the two-level digest of the strings' digests.
    let string = |tag, bytes: &[u8]| {
        let mut t = Transcript::of(suite);
        t.append_bytes(tag, bytes);
        t.digest()
    };
    let mut io = Transcript::of(suite);
    let strings: Vec<Fp> = [
        string(tags::PUBLIC_INPUT_STREAM, &public.input),
        string(tags::PUBLIC_OUTPUT_STREAM, &public.output),
    ]
    .concat();
    io.append_scalars(tags::PUBLIC_INPUTS, &strings);
    let io = io.digest();
    assert_eq!(
        io,
        transcript::io_digest_in(suite, &public.input, &public.output)
    );
    if suite == Suite::A64 {
        assert_eq!(io, io_digest(&public.input, &public.output));
    }
    t.append_scalars(tags::PUBLIC_INPUTS, &io);
    // G6a: each position's family and window — none of this statement's
    // is a zero window, and its init window is 0 — then its commitment.
    for (&family, c) in public.order.iter().zip(&public.memory_commitments) {
        let window = match family {
            common::PIN => constants::family::PUBLIC_INPUT_WINDOW,
            common::POUT => constants::family::PUBLIC_OUTPUT_WINDOW,
            _ => 0,
        };
        t.append_scalars(
            tags::SHARD_POSITION,
            &[Fp::from_u64(family.into()), Fp::from_u64(window.into())],
        );
        absorb_commitment(&mut t, tags::MEMORY_COMMITMENT, c);
    }
    t.append_scalars(tags::MEMORY_BOUNDARY, &boundary_scalars(&public.boundary));
    let memory: [Fp2; 5] = core::array::from_fn(|_| t.challenge(tags::MEMORY_CHALLENGE));
    (memory, t.challenge(tags::GLOBAL_STATE_DIGEST))
}

/// **A shard proof made at one layer is refused at any other**, at step 5,
/// the check that binds a proof to its statement under its key at its layer
/// (`docs/spec/proof.md` §2). The shell proof carries layer 0's digest: at
/// layer 0 it passes step 5 and is refused further on, on its shape; at 1,
/// 2, 255 and 256 every challenge has moved and step 5 refuses it. The same
/// shell seeded with layer 1's digest is admitted past step 5 at 1 alone, and
/// at 256 A64's digest is refused, P2BN254's admitted (`transcript.md`, Suites).
#[test]
fn a_shard_proof_made_at_one_layer_is_refused_at_any_other() {
    let (key, public) = (vk(), statement());
    let at_zero = shell(&key, &public);
    let seed = VerifyError::Statement("the proof was made for another statement");
    let shape = VerifyError::Malformed("a GKR transition is not its layer's shape");
    let run = |proof: &verifier_core::ShardProof, layer| {
        reduce_shard(&key, proof, &Opening::default(), &public, layer)
    };
    assert_eq!(run(&at_zero, 0), Err(shape));
    for layer in [1, 2, 255, constants::MAX_LAYER] {
        assert_eq!(run(&at_zero, layer), Err(seed), "layer {layer}");
    }
    let mut at_one = at_zero.clone();
    at_one.global_digest = global_commit(&key, &public, 1).digest;
    assert_eq!(run(&at_one, 1), Err(shape));
    for layer in [0, 2, constants::MAX_LAYER] {
        assert_eq!(run(&at_one, layer), Err(seed), "layer {layer}");
    }
    for (suite, refused) in [(Suite::A64, seed), (Suite::P2BN254, shape)] {
        at_one.global_digest = by_hand(&key, &public, 256, suite).1;
        assert_eq!(run(&at_one, 256), Err(refused), "{suite:?} at 256");
    }
}

/// The shard's witness commitment: one shaped like a single compressed slice.
fn witness() -> Commitment {
    Commitment(vec![vec![Fp::from_u64(3); 16]])
}

/// S1 to S3, then `g` and `β`: the seed, the witness commitment, the two
/// challenges.
#[test]
fn a_shard_transcript_starts_with_its_seed() {
    let w = witness();
    let (t, g, beta) = shard_transcript(Suite::A64, Fp2::from(Fp::from_u64(7)), ADD, 0, &w);
    assert_ne!(g, beta);
    assert_eq!(
        t.event_log(),
        &[
            Absorb {
                tag: tags::SHARD_SEED,
                n: 4
            },
            Absorb {
                tag: tags::WITNESS_COMMITMENT,
                n: 16
            },
            Challenge {
                tag: tags::LOOKUP_CHALLENGE
            },
            Challenge {
                tag: tags::LOOKUP_CHALLENGE
            },
        ]
    );
    // Each part of the seed moves the challenges, either half of the digest
    // included.
    let (_, g1, _) = shard_transcript(
        Suite::A64,
        Fp2 {
            c0: Fp::from_u64(7),
            c1: Fp::ONE,
        },
        ADD,
        0,
        &w,
    );
    let seven = Fp2::from(Fp::from_u64(7));
    let (_, g2, _) = shard_transcript(Suite::A64, Fp2::from(Fp::from_u64(8)), ADD, 0, &w);
    let (_, g3, _) = shard_transcript(Suite::A64, seven, INIT, 0, &w);
    let (_, g4, _) = shard_transcript(Suite::A64, seven, ADD, 1, &w);
    let mut other_w = witness();
    other_w.0[0][15] += Fp::ONE;
    let (_, g6, _) = shard_transcript(Suite::A64, seven, ADD, 0, &other_w);
    for other in [g1, g2, g3, g4, g6] {
        assert_ne!(other, g);
    }
}

/// `g` then `β`: the first and the second `LOOKUP_CHALLENGE` squeeze after
/// the seed and the witness commitment, replayed by hand.
#[test]
fn g_is_the_first_lookup_squeeze_and_beta_the_second() {
    let digest = Fp2 {
        c0: Fp::from_u64(7),
        c1: Fp::from_u64(70),
    };
    let (_, g, beta) = shard_transcript(Suite::A64, digest, ADD, 3, &witness());
    let mut t = transcript::Transcript::new();
    t.append_scalars(
        tags::SHARD_SEED,
        &[
            digest.c0,
            digest.c1,
            Fp::from_u64(ADD as u64),
            Fp::from_u64(3),
        ],
    );
    t.append_scalars(tags::WITNESS_COMMITMENT, &[Fp::from_u64(3); 16]);
    assert_eq!(g, t.challenge(tags::LOOKUP_CHALLENGE));
    assert_eq!(beta, t.challenge(tags::LOOKUP_CHALLENGE));
}

/// The challenges a shard's circuit reads (§4): slots 1 to 4 from the memory
/// challenges; the window constant at the shard's own window — 0 for
/// `INIT_TEARDOWN`, `windows[index]` for each `ZERO_WINDOWS` shard, and none
/// for an execution family; and the LogUp slots from `g` and `β`.
#[test]
fn a_shard_reads_the_window_constant_of_its_own_window() {
    use constants::challenge_slot as slot;
    let key = vk();
    let memory = [11, 12, 13, 14, 15].map(|v| Fp2::from(Fp::from_u64(v)));
    let (g, beta) = (Fp2::from(Fp::from_u64(21)), Fp2::from(Fp::from_u64(22)));
    let windows = [3, 9];
    let expected = |circuit: &constraints::FamilyCircuit, window: u32| {
        let mut want = gkr_verify::window_challenges(
            &memory_slots(&memory),
            window,
            circuit.artifact.trace_vars,
        );
        gkr_verify::insert_lookup_challenges(&mut want, g, beta, &circuit.artifact);
        want
    };
    let (add, init, zero) = (&key.circuits[0], &key.circuits[1], &key.circuits[2]);
    assert_eq!((init.family, zero.family), (INIT, ZERO));

    let first = shard_challenges(zero, 0, &windows, &memory, g, beta);
    let second = shard_challenges(zero, 1, &windows, &memory, g, beta);
    assert_eq!(first, expected(zero, 3));
    assert_eq!(second, expected(zero, 9));
    assert_ne!(
        first.get(slot::MEM_WINDOW_CONSTANT),
        second.get(slot::MEM_WINDOW_CONSTANT),
        "two windows, two constants"
    );
    assert_eq!(
        shard_challenges(init, 0, &windows, &memory, g, beta),
        expected(init, 0)
    );

    let own = shard_challenges(add, 0, &windows, &memory, g, beta);
    assert_eq!(own.get(slot::MEM_WINDOW_CONSTANT), None);
    for (s, v) in [
        slot::MEM_GAMMA,
        slot::MEM_ALPHA_ADDR,
        slot::MEM_ALPHA_TS,
        slot::MEM_ALPHA_VAL,
        slot::MEM_ALPHA_HI,
    ]
    .into_iter()
    .zip(memory)
    {
        assert_eq!(own.get(s), Some(v));
    }
    assert_eq!(own.get(slot::LOOKUP_G), Some(g));
    assert_eq!(own.get(slot::LOOKUP_BETA), Some(beta));
}

/// Steps 1 to 5: a statement the key does not describe, or not the proof's, is
/// refused as `Statement`, each rule by name, before anything is indexed.
#[test]
fn a_statement_the_key_does_not_describe_is_refused_as_statement() {
    let key = vk();
    let honest = statement();
    let proof = shell(&key, &honest);
    let mut cases: Vec<(
        &str,
        verifier_core::VerifyingKey,
        verifier_core::PublicInputs,
        verifier_core::ShardProof,
    )> = Vec::new();

    let mut p = honest.clone();
    p.shard_counts.pop();
    cases.push((
        "not one shard count per config family",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut k = key.clone();
    k.circuits.pop();
    cases.push((
        "the key's circuits are not its config's families",
        k,
        honest.clone(),
        proof.clone(),
    ));
    let mut k = key.clone();
    k.config.families.swap(1, 2);
    cases.push((
        "the key's circuits are not its config's families",
        k,
        honest.clone(),
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.shard_counts[1] = 2;
    cases.push((
        "INIT_TEARDOWN proves exactly one shard",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.shard_counts[2] = 1;
    cases.push((
        "the window list has one id per ZERO_WINDOWS shard",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.shard_counts[2] = 2;
    p.windows = vec![5, 5];
    cases.push((
        "the window ids are strictly increasing",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.shard_counts[2] = 1;
    p.windows = vec![1 << 13];
    cases.push((
        "every window id is in [1, 2^29 / h - 1]",
        key.clone(),
        p,
        proof.clone(),
    ));
    // Step 3, the occurrence rule: the counts' total, then each entry a
    // config family occurring its count; then one commitment a position.
    let mut p = honest.clone();
    p.shard_counts[0] = 2;
    cases.push((
        "not one entry per shard the counts give",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.shard_counts[0] = u32::MAX;
    cases.push((
        "not one entry per shard the counts give",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.order.pop();
    cases.push((
        "not one entry per shard the counts give",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.order[1] = common::JBS;
    cases.push((
        "an order entry is not a family of the config",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.order[0] = ADD;
    cases.push((
        "a family does not occur in the order exactly its count",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.memory_commitments.pop();
    cases.push((
        "not one memory commitment per position",
        key.clone(),
        p,
        proof.clone(),
    ));
    let mut p = honest.clone();
    p.memory_commitments[1].0[0].pop();
    cases.push((
        "not its family's memory columns' shape",
        key.clone(),
        p,
        proof.clone(),
    ));
    // Everything the digest binds.
    let mut p = honest.clone();
    p.output.push(1);
    cases.push(("made for another statement", key.clone(), p, proof.clone()));
    let mut k = key.clone();
    k.config.bytecode_size_words += 1;
    cases.push((
        "made for another statement",
        k,
        honest.clone(),
        proof.clone(),
    ));
    let mut q = proof.clone();
    q.global_digest += Fp2::ONE;
    cases.push(("made for another statement", key.clone(), honest.clone(), q));

    for (want, k, p, q) in cases {
        match refusal(&k, &q, &p) {
            VerifyError::Statement(why) => assert!(why.contains(want), "expected `{want}`: {why}"),
            other => panic!("expected Statement(`{want}`), got {other:?}"),
        }
    }
}

/// **At most `2^32` rows** (`docs/spec/proof.md` §1.1): a statement's rows
/// are `Σ count·h`, and the cap accepts exactly `2^32`, 1,024 shards at
/// `2^22`, and refuses one row more, landed by a family at a height of 1,
/// which no config has. A sum past `u64` saturates and is refused, never
/// wrapped below the cap.
#[test]
fn the_row_cap_accepts_2_32_rows_and_refuses_one_more() {
    let config = |families: Vec<(u32, u32)>| VmConfig {
        families,
        bytecode_size_words: 1 << 20,
    };
    assert_eq!(MAX_STATEMENT_ROWS, 1 << 32);
    let at = config(vec![(ADD, 1 << 22)]);
    assert_eq!(statement_rows(&at, &[1024]), 1 << 32);
    assert_eq!(check_statement_rows(&at, &[1024]), Ok(1 << 32));
    let past = config(vec![(ADD, 1 << 22), (INIT, 1)]);
    assert_eq!(statement_rows(&past, &[1024, 1]), (1 << 32) + 1);
    assert_eq!(
        check_statement_rows(&past, &[1024, 1]),
        Err("the statement has more than 2^32 rows")
    );
    let huge = config(vec![(ADD, u32::MAX), (INIT, u32::MAX)]);
    assert_eq!(statement_rows(&huge, &[u32::MAX, u32::MAX]), u64::MAX);
    assert!(check_statement_rows(&huge, &[u32::MAX, u32::MAX]).is_err());
}

/// **Step 3 refuses a statement of more than `2^32` rows as `Statement`**,
/// and `BlockProof::shape` its block, at decode too; each accepts the most
/// rows below the cap a statement the window rules admit can have. Those are
/// `tall_block(62)`'s `2^32 − 2^16 + 2^13` and `tall_block(63)`'s
/// `2^32 + 2^13`: its public shards hold every statement to `2^13` rows past
/// a multiple of `2^16`.
#[test]
fn a_statement_past_the_row_cap_is_refused_at_step_3_and_at_decode() {
    let refused = "the statement has more than 2^32 rows";
    let key = tall_vk();
    let under = tall_block(62);
    assert_eq!(
        statement_rows(&under.config, &under.statement.shard_counts),
        (1 << 32) - (1 << 16) + (1 << 13)
    );
    derive_global_phase(&key, &under.statement, 0).expect("below the cap, step 3 holds");
    under
        .shape()
        .expect("below the cap, the block's shape holds");
    let over = tall_block(63);
    assert_eq!(
        statement_rows(&over.config, &over.statement.shard_counts),
        (1 << 32) + (1 << 13)
    );
    assert_eq!(
        derive_global_phase(&key, &over.statement, 0),
        Err(VerifyError::Statement(refused))
    );
    assert_eq!(over.shape(), Err(refused));
    assert_eq!(
        BlockProof::from_bytes(&over.to_bytes()).err(),
        Some(refused)
    );
    assert!(BlockProof::from_bytes(&under.to_bytes()).is_ok());
}

/// Step 6: a proof shaped wrong for its circuit, under the right digest, is
/// `Malformed` — never an index out of range.
#[test]
fn a_proof_shaped_wrong_is_refused_as_malformed() {
    let key = vk();
    let public = statement();
    let honest = shell(&key, &public);
    let mut cases: Vec<(&str, verifier_core::ShardProof)> = Vec::new();
    let mut q = honest.clone();
    q.family = ZERO;
    cases.push(("a shard the statement does not have", q));
    let mut q = honest.clone();
    q.shard_index = 1;
    cases.push(("a shard the statement does not have", q));
    let mut q = honest.clone();
    q.family = 3;
    cases.push(("a shard the statement does not have", q));
    let mut q = honest.clone();
    q.witness_commitment.0.pop();
    cases.push(("the circuit's witness columns' shape", q));
    let mut q = honest.clone();
    q.outputs.push(Fp2::ZERO);
    cases.push(("the outputs are not the circuit's output map", q));
    cases.push(("a GKR transition is not its layer's shape", honest.clone()));
    let mut q = honest.clone();
    q.gkr.layers = vec![
        SumcheckProof {
            rounds: vec![],
            final_evals: vec![],
        };
        key.circuits[0].artifact.depth()
    ];
    cases.push(("a GKR transition is not its layer's shape", q));
    for (want, q) in cases {
        match refusal(&key, &q, &public) {
            VerifyError::Malformed(why) => assert!(why.contains(want), "expected `{want}`: {why}"),
            other => panic!("expected Malformed(`{want}`), got {other:?}"),
        }
    }
}

/// Garbage in the fields `reduce_shard` indexes by before the replay — the
/// statement's shard counts, windows and roots, and the proof's family, shard
/// index and outputs — two thousand ways: every one is
/// refused, and none panics. The shell carries no GKR transitions, so nothing
/// here reaches step 7; the proofs that do are the prover's suites.
#[test]
fn garbage_is_refused_and_never_panics() {
    let key = vk();
    let public = statement();
    let proof = shell(&key, &public);
    let mut seed = 0x5316u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed >> 33
    };
    for _ in 0..2000 {
        let (mut p, mut q) = (public.clone(), proof.clone());
        match next() % 6 {
            0 => p.shard_counts[(next() % 3) as usize] = next() as u32,
            1 => p.windows = (0..next() % 4).map(|_| next() as u32).collect(),
            2 => p.order.truncate((next() % 3) as usize),
            3 => q.family = (next() % 12) as u32,
            4 => q.shard_index = next() as u32,
            _ => q.outputs.truncate((next() % 9) as usize),
        }
        assert!(reduce_shard(&key, &q, &Opening::default(), &p, 0).is_err());
    }
}

/// **Step 0 refuses a statement whose exit status is not 0, before anything
/// else**, `docs/spec/proof.md` §6: `NonzeroExit`, from `derive_global_phase`
/// and so from `reduce_shard`, whatever else is wrong. Each statement here is
/// a consistent run that exited `status`, `x10`'s final value the status too,
/// and is refused at step 0 against a proof step 5 would refuse — its digest
/// the honest statement's — and again with step 1 broken as well.
#[test]
fn a_statement_whose_exit_status_is_not_0_is_refused_first() {
    let key = vk();
    let proof = shell(&key, &statement());
    for status in [42, 101, 70, 71, 1, u32::MAX] {
        let mut p = statement();
        p.exit_status = status;
        p.boundary = common::finals(status);
        let refused = VerifyError::NonzeroExit { status };
        assert_eq!(derive_global_phase(&key, &p, 0), Err(refused), "{status}");
        assert_eq!(refusal(&key, &proof, &p), refused, "{status}");
        p.shard_counts.pop();
        assert_eq!(refusal(&key, &proof, &p), refused, "{status}");
    }
    assert!(
        derive_global_phase(&key, &statement(), 0).is_ok(),
        "0 passes step 0"
    );
}

/// **Step 1 refuses a layer above 256** (`docs/spec/proof.md` §2, §6): no
/// proof is made at one. It is `Statement`, from `derive_global_phase` and so
/// from `reduce_shard`, after step 0 — a nonzero exit status at such a layer
/// is still `NonzeroExit` — and before the statement's own checks: a
/// statement short a shard count is refused for the layer first. 256, the
/// wrap's, is admitted.
#[test]
fn a_layer_above_256_is_refused() {
    let key = vk();
    let proof = shell(&key, &statement());
    let above = VerifyError::Statement("the layer is above 256");
    for layer in [constants::MAX_LAYER + 1, 1 << 16, u32::MAX] {
        assert_eq!(
            derive_global_phase(&key, &statement(), layer),
            Err(above),
            "{layer}"
        );
        assert_eq!(
            reduce_shard(&key, &proof, &Opening::default(), &statement(), layer),
            Err(above),
            "{layer}"
        );
        let mut short = statement();
        short.shard_counts.pop();
        assert_eq!(
            derive_global_phase(&key, &short, layer),
            Err(above),
            "{layer}"
        );
        let mut failed = statement();
        failed.exit_status = 101;
        failed.boundary = common::finals(101);
        assert_eq!(
            derive_global_phase(&key, &failed, layer),
            Err(VerifyError::NonzeroExit { status: 101 }),
            "{layer}: step 0 first"
        );
    }
    assert!(
        derive_global_phase(&key, &statement(), constants::MAX_LAYER).is_ok(),
        "256 passes step 1"
    );
}

/// **Step 10b reads the statement, the key and every shard's two root
/// outputs**, `docs/spec/proof.md` §6: it is `verify_global_memory`, and a
/// block runs it once however many shards it has (B5). Its own three checks
/// run in order — the boundary's range, then the exit status, then the
/// product — so a statement broken two ways answers with the first. The
/// status itself is 0, step 0's, so what breaks the second check is `x10`'s
/// final value. A proof short of its two roots is `Malformed` before any is
/// read.
#[test]
fn the_memory_argument_is_one_check_over_every_proofs_roots() {
    let key = vk();
    let shards = common::block(&[[0, 4]]).shards;
    let answer = |edit: fn(&mut verifier_core::PublicInputs)| {
        let mut p = statement();
        edit(&mut p);
        // Every edit moves the digest, so each statement is judged against
        // challenges of its own.
        let g = derive_global_phase(&key, &p, 0).expect("a statement the key describes");
        verify_global_memory(&key, &g, &p, &shards)
    };
    let memory = VerifyError::MemoryArgument;
    let late = memory("a boundary timestamp is not below 2^38");
    assert_eq!(answer(|p| p.boundary.reg_ts[5] = 1 << 38), Err(late));
    assert_eq!(answer(|p| p.boundary.pc_ts = 1 << 38), Err(late));
    assert_eq!(
        answer(|p| p.boundary.reg_values[9] += 1),
        Err(memory("x10's final low word is not the exit status"))
    );
    // Both, and the range refusal is the one returned: 10b checks the range
    // first.
    assert_eq!(
        answer(|p| {
            p.boundary.pc_ts = 1 << 38;
            p.boundary.reg_values[9] += 1;
        }),
        Err(late)
    );
    // The synthetic roots, which no boundary reconciles.
    assert_eq!(
        answer(|_| ()),
        Err(memory("the statement's roots do not reconcile"))
    );
    // A proof short of its roots: refused as `Malformed`, read past nothing.
    let g = derive_global_phase(&key, &statement(), 0).expect("a statement the key describes");
    for keep in [0, 1] {
        let mut short = shards.clone();
        short[2].outputs.truncate(keep);
        assert_eq!(
            verify_global_memory(&key, &g, &statement(), &short),
            Err(VerifyError::Malformed(
                "a shard proof has not its two root outputs"
            ))
        );
    }
}

/// Eight lanes from `seed`: a stand-in shard digest.
fn lanes(seed: u64) -> Digest {
    core::array::from_fn(|i| Fp::from_u64(seed * 10 + i as u64))
}

/// O1 then O2 (`docs/spec/proof.md` §5.2): the global digest and the range,
/// then one 8-lane message per shard — event for event, and lane for lane
/// against a sponge run by hand.
#[test]
fn a_batch_transcript_is_its_range_then_its_shards_digests() {
    let digest = Fp2 {
        c0: Fp::from_u64(7),
        c1: Fp::from_u64(70),
    };
    let shards = [lanes(1), lanes(2), lanes(3)];
    let t = batch_transcript(Suite::A64, digest, 5, 8, &shards);
    let mut want = vec![Absorb {
        tag: tags::OPENING_BATCH,
        n: 4,
    }];
    want.extend(
        [Absorb {
            tag: tags::SHARD_DIGEST,
            n: 8,
        }; 3],
    );
    assert_eq!(t.event_log(), &want[..]);

    let mut by_hand = transcript::Transcript::new();
    by_hand.append_scalars(
        tags::OPENING_BATCH,
        &[digest.c0, digest.c1, Fp::from_u64(5), Fp::from_u64(8)],
    );
    for d in &shards {
        by_hand.append_scalars(tags::SHARD_DIGEST, d);
    }
    assert_eq!(t.digest(), by_hand.digest());

    // The tags are named, and of one kind each; `constants`'
    // `tests/transcript_tags.rs` holds the whole table.
    assert_eq!(
        tags::NAMES[tags::OPENING_BATCH as usize - 1],
        "OPENING_BATCH"
    );
    assert_eq!(tags::NAMES[tags::SHARD_DIGEST as usize - 1], "SHARD_DIGEST");
}

/// Everything O1 and O2 absorb moves the batch transcript: either half of the
/// global digest, `a`, `b`, any lane of any shard's digest, and the digests'
/// order — so an opening made for one statement, range or order of shards is
/// made in another sponge than any other's.
#[test]
fn the_batch_transcript_moves_with_everything_it_absorbs() {
    let digest = Fp2 {
        c0: Fp::from_u64(7),
        c1: Fp::from_u64(70),
    };
    let shards = [lanes(1), lanes(2), lanes(3)];
    let state =
        |d: Fp2, a: u32, b: u32, s: &[Digest]| batch_transcript(Suite::A64, d, a, b, s).digest();
    let honest = state(digest, 5, 8, &shards);
    assert_eq!(
        state(digest, 5, 8, &shards),
        honest,
        "a function of its input"
    );

    let mut moved = vec![
        state(digest + Fp2::from(Fp::ONE), 5, 8, &shards),
        state(
            Fp2 {
                c1: digest.c1 + Fp::ONE,
                ..digest
            },
            5,
            8,
            &shards,
        ),
        state(digest, 4, 7, &shards),
        state(digest, 6, 9, &shards),
    ];
    for i in 0..shards.len() {
        for lane in 0..8 {
            let mut s = shards;
            s[i][lane] += Fp::ONE;
            moved.push(state(digest, 5, 8, &s));
        }
    }
    let mut swapped = shards;
    swapped.swap(0, 2);
    moved.push(state(digest, 5, 8, &swapped));
    // One shard fewer, and the range that names it.
    moved.push(state(digest, 5, 7, &shards[..2]));
    for (i, m) in moved.iter().enumerate() {
        assert_ne!(*m, honest, "change {i}");
    }
}

/// The batch of the synthetic statement's four shards, `[0, 4)`: their
/// shells, and claims of their circuits' shape — a point of the circuit's
/// variables and one value per committed column — under stand-in digests.
fn four_shard_batch() -> (
    verifier_core::VerifyingKey,
    verifier_core::PublicInputs,
    Vec<verifier_core::ShardProof>,
    Vec<ColumnClaims>,
) {
    let block = common::block(&[[0, 4]]);
    let key = vk();
    let claims = block
        .shards
        .iter()
        .enumerate()
        .map(|(position, p)| {
            let artifact = &key.circuit(p.family).unwrap().artifact;
            ColumnClaims {
                position,
                digest: lanes(position as u64),
                point: vec![Fp2::from(Fp::from_u64(3)); artifact.trace_vars as usize],
                values: vec![Fp2::ONE; committed_groups(artifact).iter().sum()],
            }
        })
        .collect();
    (key, block.statement, block.shards, claims)
}

/// **A batch of several shards reaches the opening whole**
/// (`docs/spec/proof.md` §5.2, §6 step 11): every shard's statement `M`,
/// proof's `W` and key's `S` commitment, its column counts, point and values,
/// in order. Four shards of three heights, every commitment the shape of its
/// shard's root level, plan as one batch; the empty opening is refused for its
/// fold count, which only a planned batch has, and prefix values by the
/// scheme the layer's suite picks, Akita-R at 0 and Akita-G at 256. A short
/// point, a missing value or a commitment of another family, in any shard, is
/// refused by the opening before that.
#[test]
fn an_opening_batch_hands_the_opening_every_shard() {
    let (key, public, shards, claims) = four_shard_batch();
    let global = derive_global_phase(&key, &public, 0).expect("the statement is the key's");
    let batch = common::batch(0, 4);
    let opening = |shards: &[verifier_core::ShardProof], claims: &[ColumnClaims]| {
        verify_opening_batch(&key, &global, &public, shards, claims, &batch)
    };
    assert_eq!(
        opening(&shards, &claims),
        Err(VerifyError::Opening("the proof has the wrong folds"))
    );
    let wrap = derive_global_phase(&key, &public, 256).expect("the statement is the key's");
    let mut prefixed = batch.clone();
    prefixed.opening.prefix = vec![Fp2::ZERO; 2];
    for (global, refused) in [
        (&global, "an Akita-R opening has prefix values"),
        (&wrap, "the opening has prefix values"),
    ] {
        let got = verify_opening_batch(&key, global, &public, &shards, &claims, &prefixed);
        assert_eq!(got, Err(VerifyError::Opening(refused)));
    }
    for i in 0..4 {
        let mut c = claims.clone();
        c[i].point.truncate(11);
        assert_eq!(
            opening(&shards, &c),
            Err(VerifyError::Opening(
                "a shard's point has fewer than 12 variables"
            )),
            "shard {i}"
        );
        let mut c = claims.clone();
        c[i].values.pop();
        assert_eq!(
            opening(&shards, &c),
            Err(VerifyError::Opening("a shard has not one value per column")),
            "shard {i}"
        );
    }
    // The add/sub shard's proof under the init shard's claims: its `W` and
    // the add/sub family's `S` at the init window's height and `M`.
    let mut s = shards.clone();
    s.swap(0, 1);
    let mut c = claims.clone();
    c.swap(0, 1);
    c[0].position = 0;
    c[1].position = 1;
    c[0].point.truncate(16);
    c[1].point.resize(20, Fp2::ONE);
    assert_eq!(
        opening(&s, &c),
        Err(VerifyError::Opening(
            "a commitment is not of its root level's shape"
        ))
    );
}

/// `verify_opening_batch` takes a batch, proofs and claims from its caller,
/// and refuses as `Statement` — never by a panic — any that are not one batch
/// of 1 to `K` shards and its shards' in order.
#[test]
fn an_opening_batch_not_of_its_shards_is_refused_as_statement() {
    let (key, public, shards, claims) = four_shard_batch();
    let global = derive_global_phase(&key, &public, 0).expect("the statement is the key's");
    let check = |shards: &[verifier_core::ShardProof],
                 claims: &[ColumnClaims],
                 [start, end]: [u32; 2]|
     -> VerifyError {
        let batch = OpeningBatch {
            start,
            end,
            opening: Opening::default(),
        };
        verify_opening_batch(&key, &global, &public, shards, claims, &batch).expect_err("refused")
    };
    let bounded = VerifyError::Statement("an opening batch is empty or longer than K");
    assert_eq!(check(&[], &[], [0, 0]), bounded);
    assert_eq!(check(&shards, &claims, [4, 0]), bounded);
    assert_eq!(check(&shards, &claims, [u32::MAX, 3]), bounded);
    let many = vec![shards[1].clone(); constants::K as usize + 1];
    let many_claims = vec![claims[1].clone(); constants::K as usize + 1];
    assert_eq!(check(&many, &many_claims, [0, constants::K + 1]), bounded);

    let counts =
        VerifyError::Statement("an opening batch has not one proof and one claim set per shard");
    assert_eq!(check(&shards[..3], &claims, [0, 4]), counts);
    assert_eq!(check(&shards, &claims[..3], [0, 4]), counts);
    assert_eq!(check(&shards, &claims, [0, 3]), counts);
    assert_eq!(check(&shards, &claims, [0, 5]), counts);

    let order =
        VerifyError::Statement("an opening batch's claims are not its shards', in statement order");
    let mut c = claims.clone();
    c.swap(1, 2);
    assert_eq!(check(&shards, &c, [0, 4]), order);
    assert_eq!(check(&shards[1..], &claims[..3], [1, 4]), order);
    assert_eq!(check(&shards[1..], &claims[1..], [0, 3]), order);

    let mut s = shards.clone();
    s[2].family = 3;
    assert_eq!(
        check(&s, &claims, [0, 4]),
        VerifyError::Statement("an opening batch's proof is of no config family")
    );
    let mut short = public.clone();
    short.memory_commitments.pop();
    let batch = common::batch(0, 4);
    assert_eq!(
        verify_opening_batch(&key, &global, &short, &shards, &claims, &batch),
        Err(VerifyError::Statement(
            "the statement has not one memory commitment per position"
        ))
    );

    // A batch of one, as `reduce_shard` opens a shard: past the bounds, the
    // opening's.
    assert_eq!(
        verify_opening_batch(
            &key,
            &global,
            &public,
            &shards[2..3],
            &claims[2..3],
            &common::batch(2, 3)
        ),
        Err(VerifyError::Opening("the proof has the wrong folds"))
    );
}
