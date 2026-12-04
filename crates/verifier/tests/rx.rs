//! The RX guests end to end (`docs/spec/rx.md`): `guests/rx-chain`,
//! `guests/rx-ops` and `guests/rx-data`, the last's challenges in
//! `RX_CHAL`'s data mode (§5.4), each proved as a block over `RX_RUN`'s four
//! families,
//! verified by `verify_block` at layer 0, and verified again from the files
//! `verifier::proof_archive::write_proof` dumps, the whole block with its
//! every opening batch. Each block's journal is its execution's, which
//! `crates/emulator/tests/rx.rs` holds to the native values. The `verifier`
//! CLI takes no block: it accepts a final proof alone (`docs/tools.md` §6).
//!
//! `#[ignore]`d with the rest of the proving suites: each proves a statement
//! whose execution families are at `2^20`. Run them with
//!
//! ```text
//! cargo test --release -p verifier --test rx -- --include-ignored
//! ```

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::path::PathBuf;

use constants::family;
use verifier_core::BlockProof;

/// `name`'s run proved, streamed: its block verifies with one setup claim
/// held a batch, exits 0 and journals what its execution does. Each RX
/// family's shard count is `want`'s. Then its files, written and read back,
/// verify as the block did: the key, the run's claimed identity, the
/// statement and the block, the same setup claims.
fn proves_verifies_and_reads_back(name: &str, want: [(u32, u32); 4]) -> BlockProof {
    let setup = common::rx_setup(name);
    let io = common::rx_io(name);
    let block = common::streamed(&setup, &io);
    let claims = verifier::verify_block(&setup.vk, &block, block.statement(), 0)
        .unwrap_or_else(|e| panic!("{name}: the block does not verify: {e:?}"));
    assert_eq!(
        claims.len(),
        block.openings().len(),
        "{name}: a claim a batch"
    );

    let statement = block.statement();
    let execution =
        emulator::run(&setup.program.image, &io).unwrap_or_else(|e| panic!("{name} runs: {e:?}"));
    assert_eq!(statement.exit_status, 0, "{name}");
    assert_eq!(statement.output, execution.io.output, "{name}: the journal");
    let counts: Vec<(u32, u32)> = setup
        .program
        .config
        .families
        .iter()
        .map(|(f, _)| *f)
        .zip(statement.shard_counts.iter().copied())
        .filter(|(f, _)| program::rx::is_rx(*f))
        .collect();
    assert_eq!(counts, want, "{name}: the RX families' shards");

    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("rx-files-{name}-{}", std::process::id()));
    verifier::proof_archive::write_proof(&dir, name, &setup.vk, &block)
        .unwrap_or_else(|e| panic!("{name}: the proof writes: {e:?}"));
    let (vk, identity, public, read) = verifier::proof_archive::read_proof(&dir, name)
        .unwrap_or_else(|e| panic!("{name}: the proof reads back: {e}"));
    assert_eq!(
        identity,
        setup.vk.identity.to_bytes(),
        "{name}: the run's claim"
    );
    assert_eq!(
        &public,
        read.statement(),
        "{name}: the block's own statement"
    );
    assert_eq!(read.to_bytes(), block.to_bytes(), "{name}: the block");
    let again = verifier::verify_block(&vk, &read, &public, 0)
        .unwrap_or_else(|e| panic!("{name}: the block from its files: {e:?}"));
    assert_eq!(again, claims, "{name}: the same setup claims");
    std::fs::remove_dir_all(&dir).ok();
    block
}

/// `rx-chain`, 40 calls of 100 links and one of 4,200: one `RX_IO` shard,
/// three of `RX_ROUNDS`, the first two handed over by the long call's one
/// step together, which the prover's pipeline admits for an RX family alone
/// (`docs/spec/streaming.md` §4); none of `RX_ARITH` or `RX_CHAL`, which its
/// calls leave empty.
#[test]
#[ignore = "proves rx-chain's statement: execution families at 2^20, three RX_ROUNDS shards"]
fn rx_chain_proves_verifies_and_reads_back() {
    proves_verifies_and_reads_back(
        "rx-chain",
        [
            (family::RX_IO, 1),
            (family::RX_ARITH, 0),
            (family::RX_CHAL, 0),
            (family::RX_ROUNDS, 3),
        ],
    );
}

/// `rx-ops`, every op in one call: a shard of each RX family.
#[test]
#[ignore = "proves rx-ops' statement: execution families at 2^20, a shard of each RX family"]
fn rx_ops_proves_verifies_and_reads_back() {
    proves_verifies_and_reads_back(
        "rx-ops",
        [
            (family::RX_IO, 1),
            (family::RX_ARITH, 1),
            (family::RX_CHAL, 1),
            (family::RX_ROUNDS, 1),
        ],
    );
}

/// `rx-data`, two challenges in the data mode at coordinates its program
/// computes and one at a constant coordinate, in one call: a shard of each
/// RX family, its data `CHECK`s' coordinates read at their ports.
#[test]
#[ignore = "proves rx-data's statement: execution families at 2^20, a shard of each RX family"]
fn rx_data_proves_verifies_and_reads_back() {
    proves_verifies_and_reads_back(
        "rx-data",
        [
            (family::RX_IO, 1),
            (family::RX_ARITH, 1),
            (family::RX_CHAL, 1),
            (family::RX_ROUNDS, 1),
        ],
    );
}
