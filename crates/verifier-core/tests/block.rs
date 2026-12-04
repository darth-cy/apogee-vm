//! The block types: `docs/spec/proof.md` §1.3, §5.1, §8 and §9 — the record
//! layout, the wire forms, the structural rule every decoded block keeps, the
//! opening batches' partition, and the public-data API.
//!
//! Nothing here is proved. `crates/prover/tests/block.rs` is the statement.

mod common;

use common::{root, statement, vk, wide_block, ADD, INIT, JBS, PIN, POUT, ZERO};
use field::{Fp, Fp2};
use verifier_core::{
    check_ts_windows, BlockProof, BlockReconciliation, ShardRecord, VerifyError, MAX_BATCH_SHARDS,
    TRIVIAL_TS_WINDOW,
};

/// A block of the synthetic statement — its `INIT_TEARDOWN` shard, its
/// `ADD_SUB_LUI_AUIPC` shard and the two public windows', in statement order,
/// with plausible windows — in two opening batches.
fn block() -> BlockProof {
    common::block(&[[0, 1], [1, 4]])
}

/// The record list is statement order, and each record is §1.3's layout read
/// off the shard's own proof: its window and its two root outputs.
#[test]
fn the_reconciliation_is_the_proofs() {
    let block = block();
    let records = block
        .reconciliation()
        .expect("every proof has its roots")
        .records;
    assert_eq!(records.len(), 4);
    assert_eq!(
        (records[0].family, records[0].shard_index),
        (INIT, 0),
        "the init family leads this statement's order"
    );
    assert_eq!((records[1].family, records[1].shard_index), (ADD, 0));
    for (i, r) in records.iter().enumerate() {
        assert_eq!(r.ts_window, block.shards[i].ts_window);
        assert_eq!(
            r.roots,
            [block.shards[i].outputs[0], block.shards[i].outputs[1]]
        );
    }
    assert_eq!(records[1].roots, root(1));
    // A proof short of its two roots is no record: refused, not read past.
    let mut short = block.clone();
    short.shards[2].outputs.truncate(1);
    assert_eq!(
        short.reconciliation(),
        Err(VerifyError::Malformed(
            "a shard proof has not its two root outputs"
        ))
    );
}

/// **Statement order is execution order** (`docs/spec/proof.md` §1.2): a
/// block whose order interleaves the families — the public pair between the
/// add/sub shards, the init window last — is a block, each family's shards in
/// index order wherever they stand; a proof at the wrong position, an order
/// entry of no config family, or a family a shard short or over is refused,
/// at decode and in memory alike.
#[test]
fn any_interleaving_is_a_statement_and_the_occurrence_rule_holds() {
    let mut b = wide_block(2, &[[0, 5]]);
    // Positions: ADD 0, PIN, ADD 1, POUT, INIT.
    let at = |b: &BlockProof, family, index| {
        b.shards
            .iter()
            .position(|p| (p.family, p.shard_index) == (family, index))
            .unwrap()
    };
    let wanted = [(ADD, 0), (PIN, 0), (ADD, 1), (POUT, 0), (INIT, 0)];
    let shards: Vec<_> = wanted
        .iter()
        .map(|&(f, i)| b.shards[at(&b, f, i)].clone())
        .collect();
    let commitments: Vec<_> = wanted
        .iter()
        .map(|&(f, i)| b.statement.memory_commitments[at(&b, f, i)].clone())
        .collect();
    b.shards = shards;
    b.statement.memory_commitments = commitments;
    b.statement.order = wanted.iter().map(|&(f, _)| f).collect();
    assert_eq!(b.shape(), Ok(()));
    assert_eq!(BlockProof::from_bytes(&b.to_bytes()), Ok(b.clone()));
    assert_eq!(
        verifier_core::statement_shards(&b.config, &b.statement),
        wanted.to_vec()
    );

    let refused = |b: &BlockProof, want: &str| {
        assert_eq!(b.shape(), Err(want));
        assert_eq!(BlockProof::from_bytes(&b.to_bytes()), Err(want));
    };
    // The two add/sub proofs swapped: each family's in index order.
    let mut swapped = b.clone();
    swapped.shards.swap(0, 2);
    refused(
        &swapped,
        "the block's proofs are not the statement's shards, in statement order",
    );
    // The order alone swapped against its proofs.
    let mut moved = b.clone();
    moved.statement.order.swap(0, 1);
    refused(
        &moved,
        "the block's proofs are not the statement's shards, in statement order",
    );
    let mut foreign = b.clone();
    foreign.statement.order[0] = JBS;
    refused(&foreign, "an order entry is not a family of the config");
    let mut twice = b.clone();
    twice.statement.order[1] = ADD;
    refused(
        &twice,
        "a family does not occur in the order exactly its count",
    );
    let mut short = b.clone();
    short.statement.order.pop();
    refused(
        &short,
        "the order has not one entry per shard the counts give",
    );
}

/// **B3 holds every proof to its two roots before B4 and B5 read them**
/// (`docs/spec/proof.md` §1.3, §6): a proof short of them is refused at
/// decode, and by `BlockProof::check` as `Malformed`, in memory too; and a
/// proof with outputs other than its circuit's count is `Malformed` at B3.
#[test]
fn a_proof_short_of_its_roots_is_malformed_before_anything_reads_them() {
    let key = vk();
    let honest = block();
    assert_eq!(honest.check(&key), Ok(()));
    let mut short = honest.clone();
    short.shards[1].outputs.truncate(1);
    assert_eq!(
        BlockProof::from_bytes(&short.to_bytes()),
        Err("a shard proof has not its two root outputs")
    );
    assert_eq!(
        short.check(&key),
        Err(VerifyError::Malformed(
            "a shard proof has not its two root outputs"
        ))
    );
    let mut none = honest.clone();
    none.shards[0].outputs.clear();
    assert_eq!(
        none.check(&key),
        Err(VerifyError::Malformed(
            "a shard proof has not its two root outputs"
        ))
    );
    let mut long = honest.clone();
    long.shards[1].outputs.push(Fp2::ZERO);
    assert_eq!(long.shape(), Ok(()));
    assert_eq!(
        long.check(&key),
        Err(VerifyError::Malformed(
            "the outputs are not the circuit's output map"
        ))
    );
}

/// The public-data API: the descriptor, the counts and a family's count, read
/// through a serialized block and nothing else, as an occupancy assertion
/// reads them.
#[test]
fn the_public_data_reads_through_the_wire_form() {
    let bytes = block().to_bytes();
    let back = BlockProof::from_bytes(&bytes).expect("a block round-trips");
    assert_eq!(back.to_bytes(), bytes, "byte for byte");
    assert_eq!(back.config(), &vk().config);
    assert_eq!(back.shard_counts(), &[1, 1, 0, 1, 1, 0]);
    assert_eq!(back.shard_count(ADD), 1);
    assert_eq!(back.shard_count(INIT), 1);
    assert_eq!(
        back.shard_count(ZERO),
        0,
        "a family with no shards this run"
    );
    assert_eq!(
        back.shard_count(JBS),
        0,
        "a family the config detaches reads 0, not a panic"
    );
    assert_eq!(back.shard_proofs().len(), 4);
    assert_eq!(back.openings(), block().openings());
    assert_eq!(back.statement(), &statement());
    assert_eq!(back.reconciliation(), block().reconciliation());
}

/// A decoded block is well-shaped, so its accessors are total: every way the
/// statement and the proofs can be different shard sets is refused at decode.
#[test]
fn a_block_whose_statement_and_proofs_disagree_is_refused() {
    let short_counts = {
        let mut b = block();
        b.statement.shard_counts.pop();
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&short_counts.to_bytes()),
        Err("the block has not one shard count per config family")
    );
    let extra_proof = {
        let mut b = block();
        let last = b.shards[1].clone();
        b.shards.push(last);
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&extra_proof.to_bytes()),
        Err("the block has not one proof per statement position")
    );
    let missing_proof = {
        let mut b = block();
        b.shards.pop();
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&missing_proof.to_bytes()),
        Err("the block has not one proof per statement position")
    );
    let out_of_order = {
        let mut b = block();
        b.shards.swap(0, 1);
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&out_of_order.to_bytes()),
        Err("the block's proofs are not the statement's shards, in statement order")
    );
    let wrong_index = {
        let mut b = block();
        b.shards[1].shard_index = 1;
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&wrong_index.to_bytes()),
        Err("the block's proofs are not the statement's shards, in statement order")
    );
}

/// The reader is total: a trailing byte, a truncation at every length and a
/// `VmConfig` the derivation could not have produced are each refused, and
/// none of them panics.
#[test]
fn the_block_reader_refuses_everything_it_did_not_write() {
    let bytes = block().to_bytes();
    let mut long = bytes.clone();
    long.push(0);
    assert_eq!(BlockProof::from_bytes(&long), Err("bytes follow the value"));
    for cut in 0..bytes.len() {
        assert!(
            BlockProof::from_bytes(&bytes[..cut]).is_err(),
            "a block truncated to {cut} bytes decoded"
        );
    }
    let mut no_windows = block();
    no_windows.config.families.retain(|(f, _)| *f != ZERO);
    assert_eq!(
        BlockProof::from_bytes(&no_windows.to_bytes()),
        Err("the block's VmConfig is refused"),
        "a config without both init families"
    );
}

/// `BlockReconciliation`'s own wire form: family, shard index, ts_start,
/// ts_end, read root, write root.
#[test]
fn the_reconciliation_round_trips_in_its_frozen_layout() {
    let records = block().reconciliation().expect("every proof has its roots");
    let bytes = records.to_bytes();
    let back = BlockReconciliation::from_bytes(&bytes).expect("it round-trips");
    assert_eq!(back, records);
    assert_eq!(back.to_bytes(), bytes);

    // The layout, field by field, over the second record.
    let one = BlockReconciliation {
        records: vec![ShardRecord {
            family: ADD,
            shard_index: 3,
            ts_window: [4, 0x1_0000_0000],
            roots: [Fp2::from(Fp::from_u64(11)), Fp2::from(Fp::from_u64(12))],
        }],
    };
    let b = one.to_bytes();
    assert_eq!(&b[..4], &1u32.to_le_bytes(), "the record count");
    assert_eq!(&b[4..8], &ADD.to_le_bytes());
    assert_eq!(&b[8..12], &3u32.to_le_bytes());
    assert_eq!(&b[12..20], &4u64.to_le_bytes());
    assert_eq!(&b[20..28], &0x1_0000_0000u64.to_le_bytes());
    assert_eq!(&b[28..44], &Fp2::from(Fp::from_u64(11)).to_bytes());
    assert_eq!(&b[44..60], &Fp2::from(Fp::from_u64(12)).to_bytes());
    assert_eq!(b.len(), 60);

    let mut long = b.clone();
    long.push(0);
    assert!(BlockReconciliation::from_bytes(&long).is_err());
    for cut in 0..b.len() {
        assert!(
            BlockReconciliation::from_bytes(&b[..cut]).is_err(),
            "a record list truncated to {cut} bytes decoded"
        );
    }
}

/// The window rule is per cycle-owning family, and a block whose records are
/// the honest ones keeps it.
#[test]
fn the_honest_block_keeps_the_window_rule() {
    let records = block()
        .reconciliation()
        .expect("every proof has its roots")
        .records;
    assert_eq!(check_ts_windows(&records), Ok(()));
    // The init shard's trivial window sits inside add/sub's and is exempt.
    assert_eq!(records[0].ts_window, TRIVIAL_TS_WINDOW);
    assert!(records[1].ts_window[1] < TRIVIAL_TS_WINDOW[1]);
}

/// `docs/spec/proof.md` §5.1: **the opening batches partition the shards**,
/// consecutive from shard 0 to the last, each of 1 to `MAX_BATCH_SHARDS`
/// shards. Every other cut is refused by `BlockProof::shape`, and so at
/// decode, by name — over the four-shard block, one of `MAX_BATCH_SHARDS + 1`
/// shards, and one of no shard.
#[test]
fn opening_batches_that_do_not_partition_the_shards_are_refused() {
    let consecutive = "the opening batches are not consecutive from position 0";
    let bounded = "an opening batch is empty or longer than MAX_BATCH_SHARDS";
    let covering = "the opening batches do not end at the last position";
    let none = common::shardless_block;
    const MAX: u32 = MAX_BATCH_SHARDS;
    let cases: Vec<(&str, BlockProof, &str)> = vec![
        (
            "the first batch at 1",
            common::block(&[[1, 4]]),
            consecutive,
        ),
        ("a gap", common::block(&[[0, 1], [2, 4]]), consecutive),
        ("an overlap", common::block(&[[0, 2], [1, 4]]), consecutive),
        (
            "out of order",
            common::block(&[[1, 4], [0, 1]]),
            consecutive,
        ),
        (
            "a batch repeated",
            common::block(&[[0, 2], [0, 2], [2, 4]]),
            consecutive,
        ),
        ("an empty batch", common::block(&[[0, 0], [0, 4]]), bounded),
        (
            "an empty last batch",
            common::block(&[[0, 4], [4, 4]]),
            bounded,
        ),
        ("b below a", common::block(&[[0, 2], [2, 1]]), bounded),
        (
            "MAX_BATCH_SHARDS + 1 shards in one batch",
            wide_block(MAX - 2, &[[0, MAX + 1]]),
            bounded,
        ),
        ("the last b short", common::block(&[[0, 3]]), covering),
        ("the last b past", common::block(&[[0, 5]]), covering),
        (
            "a batch past the last",
            common::block(&[[0, 4], [4, 5]]),
            covering,
        ),
        ("no batch for four shards", common::block(&[]), covering),
        ("a batch for no shard", none(&[[0, 1]]), covering),
    ];
    for (name, b, want) in cases {
        assert_eq!(b.shape(), Err(want), "{name}");
        assert_eq!(BlockProof::from_bytes(&b.to_bytes()), Err(want), "{name}");
    }

    // And every partition is admitted: one-shard batches throughout, batches
    // of mixed lengths, one batch of every shard, one of exactly
    // `MAX_BATCH_SHARDS`, `MAX_BATCH_SHARDS + 1` shards as the ceiling and 1,
    // and no batch for no shard. A wide block is `INIT_TEARDOWN`, its add/sub
    // shards and the two public windows.
    let wide = wide_block(MAX - 2, &[[0, MAX], [MAX, MAX + 1]]);
    assert_eq!(wide.shards.len() as u32, MAX + 1);
    let admitted = [
        common::block(&[[0, 1], [1, 2], [2, 3], [3, 4]]),
        common::block(&[[0, 1], [1, 3], [3, 4]]),
        common::block(&[[0, 4]]),
        wide_block(MAX - 3, &[[0, MAX]]),
        wide,
        wide_block(MAX - 2, &[[0, 1], [1, MAX + 1]]),
        none(&[]),
    ];
    for b in admitted {
        assert_eq!(b.shape(), Ok(()), "{:?}", b.openings);
        let bytes = b.to_bytes();
        let back = BlockProof::from_bytes(&bytes).expect("a partition decodes");
        assert_eq!(back, b);
        assert_eq!(back.to_bytes(), bytes);
    }
}

/// A batch's `start` and `end`, each moved alone in an honest block of three
/// batches, break the partition: refused in memory and on the wire, whichever
/// batch and whichever way.
#[test]
fn a_batch_bound_moved_alone_is_refused() {
    let honest = common::block(&[[0, 1], [1, 3], [3, 4]]);
    assert_eq!(honest.shape(), Ok(()));
    for i in 0..honest.openings.len() {
        for delta in [-1i64, 1] {
            for which in ["start", "end"] {
                let mut b = honest.clone();
                let bound = match which {
                    "start" => &mut b.openings[i].start,
                    _ => &mut b.openings[i].end,
                };
                match u32::try_from(*bound as i64 + delta) {
                    Ok(v) => *bound = v,
                    Err(_) => continue,
                }
                assert!(b.shape().is_err(), "batch {i}'s {which} moved by {delta}");
                assert!(
                    BlockProof::from_bytes(&b.to_bytes()).is_err(),
                    "batch {i}'s {which} moved by {delta}"
                );
            }
        }
    }
}
