//! The final verifier over a proved final proof (`docs/spec/proof.md`
//! §10.4). No node program is built yet, so `guests/echo` stands in for a top
//! node: it echoes its advice into its journal and reads no input. Proved at
//! layer 1, its public input a `NodeInput` admitting its own identity and its
//! advice a `NodeJournal`, it is a final proof in every respect
//! `verify_final` reads: its key's identity is admitted, its statement is a
//! top node's, its block verifies at the journal's layer, and F4 to F6 read a
//! journal the proof binds.
//!
//! The honest final proof is accepted with its claims, in memory and through
//! `write_final` and `read_final`. F1, F2, F3 and F6 refuse it altered: a
//! verifier admitting another list, a shard tampered, a key of another setup,
//! claims not the journal's. F4 and F5 refuse journals proved for the
//! purpose, one listing an open segment and one carrying a false setup claim,
//! whose blocks `verify_block` accepts.
//!
//! `#[ignore]`d: it proves `guests/echo` three times, its execution families
//! at `2^20`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::path::PathBuf;

use constants::family;
use emulator::GuestIo;
use field::{Fp, Fp2};
use loader::load_elf;
use program::{decode_program, ProgramParams};
use prover::{Program, ProverSetup};
use verifier::proof_archive::{read_final, write_final};
use verifier::{
    verify_block, verify_final, BlockClaim, BlockProof, NodeInput, NodeJournal, ProgramIdentity,
    SetupClaim, VerifyError, VerifyingKey,
};
use verifier_core::{
    claims_chain, segments_chain, GlobalChallenges, GlobalSponge, Segment, Setup, SETUP_VARS,
    ZERO_DIGEST,
};

/// The top node's layer.
const LAYER: u32 = 1;

/// The vertex of the cube whose coefficient the true setup claim names.
const VERTEX: usize = 12_345;

/// `guests/echo`, decoded with the families a guest of the SDK executes at
/// `2^20`, the timestamp channel's floor, and every other at `2^16`, as
/// `guests/public-io` and `guests/mem` are; a family the image has no
/// instruction of is in no config, whatever its height.
fn echo_setup() -> ProverSetup {
    let image = load_elf(&common::fixture("echo")).expect("echo loads");
    let mut heights = [1 << common::WINDOW_VARS; family::COUNT as usize];
    for f in [
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
        family::ATOMICS,
    ] {
        heights[f as usize] = 1 << common::ADD_VARS;
    }
    let params = ProgramParams {
        heights,
        ..ProgramParams::defaults()
    };
    let (tables, config) = decode_program(&image, &params).expect("echo decodes");
    ProverSetup::new(Program {
        image,
        tables,
        config,
    })
    .expect("echo registers")
}

/// The cube's vertex at index `i`: variable `j` is bit `j` of `i`.
fn vertex(i: usize) -> [Fp2; SETUP_VARS] {
    core::array::from_fn(|j| {
        if (i >> j) & 1 == 1 {
            Fp2::ONE
        } else {
            Fp2::ZERO
        }
    })
}

/// Two block claims, apart: what the top node's journal lists.
fn claims() -> Vec<BlockClaim> {
    (1..=2u64)
        .map(|i| BlockClaim {
            identity: ProgramIdentity([Fp::from_u64(i); 8]),
            io: [Fp::from_u64(100 + i); 8],
        })
        .collect()
}

/// The top node's journal for `input`: its [`claims`], `setup` as its setup
/// claim, and `segments` open.
fn journal(input: &NodeInput, setup: SetupClaim, segments: &[Segment]) -> NodeJournal {
    NodeJournal {
        fam: input.fam(),
        layer: input.layer,
        setup,
        nblocks: 2,
        nsegs: segments.len() as u32,
        h_start: ZERO_DIGEST,
        h_end: claims_chain(ZERO_DIGEST, &claims()).unwrap().end(),
        segs: segments_chain(segments),
    }
}

/// `claims` as `verify_final` streams them.
fn stream(claims: &[BlockClaim]) -> Vec<Result<BlockClaim, &'static str>> {
    claims.iter().copied().map(Ok).collect()
}

/// `guests/echo` proved at [`LAYER`] on `input`, its advice and so its
/// journal `journal`, as a node is proved: one batch.
fn prove(setup: &ProverSetup, input: &NodeInput, journal: &NodeJournal) -> BlockProof {
    let io = GuestIo {
        input: input.to_bytes(),
        advice: journal.to_bytes(),
    };
    let block = common::streamed_k_at(setup, &io, common::WHOLE, LAYER);
    assert_eq!(block.statement.input, input.to_bytes());
    assert_eq!(
        block.statement.output,
        journal.to_bytes(),
        "echo's journal is its advice"
    );
    block
}

/// `vk` with its setup's first coefficient moved, its identity kept.
fn moved_setup(vk: &VerifyingKey) -> VerifyingKey {
    let mut prefix = vk.pcs.0.to_vec();
    prefix[0] += Fp::ONE;
    VerifyingKey {
        pcs: Setup(prefix.into()),
        ..vk.clone()
    }
}

#[test]
#[ignore = "proves guests/echo three times, its execution families at 2^20"]
fn a_final_proof_is_accepted_whole_and_refused_at_each_check() {
    let setup = echo_setup();
    let vk = &setup.vk;
    let admitted = [vk.identity];
    let input = NodeInput {
        layer: LAYER,
        admitted: admitted.to_vec(),
    };
    let claims = claims();
    let true_claim = SetupClaim {
        rho: vertex(VERTEX),
        s: Fp2::from(vk.pcs.0[VERTEX]),
    };
    let block = prove(&setup, &input, &journal(&input, true_claim, &[]));
    let public = block.statement();

    // Accepted whole, with its claims, in memory and from its four files.
    assert_eq!(
        verify_final(&admitted, vk, &block, public, stream(&claims)),
        Ok(2)
    );
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("final-proof-{}", std::process::id()));
    write_final(&dir, "top", vk, &block, claims.iter().copied()).expect("the final proof writes");
    let (vk2, public2, block2, claims2) = read_final(&dir, "top").expect("it reads back");
    assert_eq!(
        verify_final(&admitted, &vk2, &block2, &public2, claims2),
        Ok(2)
    );
    std::fs::remove_dir_all(&dir).ok();

    // F1 and F2: verifiers admitting another list.
    let statement = VerifyError::Statement;
    let other = ProgramIdentity([Fp::from_u64(9); 8]);
    assert_eq!(
        verify_final(&[other], vk, &block, public, stream(&claims)),
        Err(statement("the key's identity is not an admitted one"))
    );
    for list in [[vk.identity, other], [other, vk.identity]] {
        assert_eq!(
            verify_final(&list, vk, &block, public, stream(&claims)),
            Err(statement(
                "the node's admitted identities are not the verifier's"
            ))
        );
    }

    // F3: the block, at the journal's layer. A shard tampered is its
    // circuit's refusal; under a key of another setup, B7 refuses the top
    // proof's own setup claims before F5 reads the journal's.
    let mut tampered = block.clone();
    let i = tampered
        .shards
        .iter()
        .position(|s| !s.gkr.layers.is_empty())
        .expect("a shard with a GKR pass");
    tampered.shards[i].gkr.layers[0].final_evals[0] += Fp2::ONE;
    assert!(matches!(
        verify_final(&admitted, vk, &tampered, public, stream(&claims)),
        Err(VerifyError::Constraint { .. })
    ));
    assert_eq!(
        verify_final(&admitted, &moved_setup(vk), &block, public, stream(&claims)),
        Err(VerifyError::Opening("the setup claim does not hold"))
    );

    // F6: claims not the journal's.
    let mut fewer = claims.clone();
    fewer.pop();
    let mut swapped = claims.clone();
    swapped.swap(0, 1);
    let mut changed = claims.clone();
    changed[0].io[3] += Fp::ONE;
    for (name, list, want) in [
        ("one fewer", fewer, "the claims are not the journal's chain"),
        (
            "two swapped",
            swapped,
            "the claims are not the journal's chain",
        ),
        (
            "one changed",
            changed,
            "the claims are not the journal's chain",
        ),
    ] {
        assert_eq!(
            verify_final(&admitted, vk, &block, public, stream(&list)),
            Err(statement(want)),
            "{name}"
        );
    }

    // F4: a journal listing an open segment, proved; its block verifies.
    let segment = Segment {
        identity: other,
        kt: ZERO_DIGEST,
        glob: GlobalChallenges {
            memory: [Fp2::ONE; 5],
            digest: Fp2::ONE,
        },
        a: 0,
        b: 4,
        g_a: GlobalSponge {
            lanes: [Fp::ZERO; 16],
            at: 0,
        },
        g_b: GlobalSponge {
            lanes: [Fp::ONE; 16],
            at: 8,
        },
        w_a: ZERO_DIGEST,
        w_b: [Fp::ONE; 8],
        read: Fp2::ONE,
        write: Fp2::ONE,
        input: None,
        output: None,
    };
    let open = prove(&setup, &input, &journal(&input, true_claim, &[segment]));
    assert!(verify_block(vk, &open, open.statement(), LAYER).is_ok());
    assert_eq!(
        verify_final(&admitted, vk, &open, open.statement(), stream(&claims)),
        Err(statement("the journal lists an open segment"))
    );

    // F5: a journal whose setup claim is false, proved; its block verifies,
    // and only the claim every opening below merged into is refused.
    let false_claim = SetupClaim {
        s: true_claim.s + Fp2::ONE,
        ..true_claim
    };
    let falsely = prove(&setup, &input, &journal(&input, false_claim, &[]));
    assert!(verify_block(vk, &falsely, falsely.statement(), LAYER).is_ok());
    assert_eq!(
        verify_final(
            &admitted,
            vk,
            &falsely,
            falsely.statement(),
            stream(&claims)
        ),
        Err(VerifyError::Opening("the setup claim does not hold"))
    );
}
