//! The bitwise and mul/div statement end to end: `guests/alu`, proved and
//! verified shard by shard.
//!
//! **Every test here is `#[ignore]`d, and runs by name with
//! `--include-ignored --test-threads=1`**, for `tests/acceptance.rs`' reason:
//! all four execution families' shards are `2^20` rows, and CI does not run
//! them. The circuits row by row over the same guest, and everything else that
//! needs no proof, is `crates/checker/tests/families.rs`, in ordinary CI.

mod common;

use constants::family;
use prover::ProverSetup;
use trace::TraceArchive;
use verifier::{verify_block, BlockProof};

const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
const JBS: u32 = family::JUMP_BRANCH_SLT;
const BIT: u32 = family::BITWISE;
const MD: u32 = family::MUL_DIV;
const INIT: u32 = family::INIT_TEARDOWN;
const ZERO: u32 = family::ZERO_WINDOWS;

/// The whole statement, proved by the one proving path as a block: its
/// shards one batch, the runs of `K`.
fn proved() -> (ProverSetup, TraceArchive, BlockProof) {
    let setup = common::alu_setup();
    // The archive is built and **not** proved from: the log's self-check below
    // reads it, which is a reading of the execution and not a proving path
    // (`docs/spec/streaming.md` §1).
    let archive = common::alu_archive(&setup.program);
    let block = common::streamed(&setup, &common::empty_io());
    (setup, archive, block)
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
    // `docs/spec/proof.md`'s `ShardProof`: the family, the shard index, the
    // global digest, the witness commitment, the outputs and the GKR lists.
    4 + 4 + 16 + (4 + slices * (4 + 8 * len)) + (4 + 16 * a.outputs.len()) + 4 + transitions
}

/// The guest decodes into four execution families — add/sub, jump/branch/slt,
/// bitwise and mul/div — and the window families; its trace self-checks
/// and exits 0, every one of its checks run; the streaming prover proves one
/// shard of each execution family, of `INIT_TEARDOWN` and of each public
/// window, seven in all, `ZERO_WINDOWS` and `ADVICE_WINDOWS` proving none;
/// `verify_block` accepts them, one batch, against the one statement; and
/// every proof has its circuit's shape.
///
/// Every proof's shape is read off the registry's circuit
/// (`docs/spec/circuits.md` §1 tabulates the shapes). What the trace holds,
/// row by row, is `crates/checker/tests/families.rs` over the same fixture,
/// and the emulator's reading of it is
/// `crates/emulator/tests/guests.rs`', which checks the exit status and the
/// journal and nothing below that.
#[test]
#[ignore = "four 2^20-row execution shards: one statement's proof peaks near 21 GB at 4 in flight"]
fn a1_the_guest_proves_and_every_shard_verifies() {
    let (setup, archive, block) = proved();
    let (public, proofs) = (&block.statement, &block.shards);
    let config = &setup.program.config;
    assert_eq!(
        config.families,
        vec![
            (ADD, 1 << 20),
            (JBS, 1 << 20),
            (BIT, 1 << 20),
            (MD, 1 << 20),
            (INIT, 1 << 16),
            (ZERO, 1 << 16),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, 1 << 16)
        ]
    );
    let live = |f: u32| {
        let table = setup.program.tables.family(f).expect("a table");
        (0..table.height as usize)
            .filter(|r| table.is_live(*r))
            .count()
    };
    assert_eq!((live(ADD), live(JBS)), (925, 176));
    assert_eq!((live(BIT), live(MD)), (17, 459));
    assert_eq!(
        archive.memory_log().self_check(&trace::InitialMemory {
            image: &setup.program.image,
            public_input: &archive.io_streams().input,
            advice: archive.advice(),
        }),
        Ok(())
    );
    assert_eq!(public.shard_counts, vec![1, 1, 1, 1, 1, 0, 1, 1, 0]);
    assert!(public.windows.is_empty(), "alu touches no RAM");
    assert_eq!(public.exit_status, common::ALU_RESULT);
    assert!(public.input.is_empty() && public.output.is_empty());
    // Statement order (`docs/spec/proof.md` §1.2): the shards the run
    // fills, in fill order, then the window families', in family order.
    let shards: Vec<(u32, u32)> = proofs.iter().map(|p| (p.family, p.shard_index)).collect();
    assert_eq!(
        shards,
        vec![
            (ADD, 0),
            (JBS, 0),
            (BIT, 0),
            (MD, 0),
            (INIT, 0),
            (family::PUBLIC_INPUT, 0),
            (family::PUBLIC_OUTPUT, 0)
        ],
        "one shard per family that runs, in statement order"
    );

    assert_eq!(
        verify_block(&setup.vk, &block, public, 0).map(|_| ()),
        Ok(())
    );
    for proof in proofs {
        let circuit = setup.vk.circuit(proof.family).expect("a circuit");
        let a = &circuit.artifact;
        assert_eq!(proof.gkr.layers.len(), a.depth());
        for (k, layer) in proof.gkr.layers.iter().enumerate() {
            assert_eq!(layer.rounds.len(), a.layer_vars(k + 1) as usize);
            let claims = a.layer_width(k) as usize * if a.layers[k].halving { 2 } else { 1 };
            assert_eq!(layer.final_evals.len(), claims);
        }
        assert_eq!(proof.outputs.len(), 2 + 2 * circuit.channels.len());
        assert_eq!(proof.to_bytes().len(), proof_bytes(a));
    }
}
