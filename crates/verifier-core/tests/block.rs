//! The block types: `docs/spec/proof.md` §1.3, §5.1, §8 and §9 — the record
//! layout, the wire forms, the structural rule every decoded block keeps, the
//! opening batches' partition, and the public-data API.
//!
//! Nothing here is proved. `crates/prover/tests/block.rs` is the statement.

mod common;

use common::{statement, vk, wide_block, ADD, INIT, JBS, PIN, POUT, ZERO};
use field::{Fp, Fp2};
use verifier_core::{
    check_ts_windows, BatchShape, BlockProof, BlockReconciliation, Kind, ShardRecord,
    MAX_BATCH_SHARDS, MAX_KIND_COLUMNS, TRIVIAL_TS_WINDOW,
};

/// A block of the synthetic statement — its `INIT_TEARDOWN` shard, its
/// `ADD_SUB_LUI_AUIPC` shard and the two public windows', in statement order,
/// with plausible windows — in two opening batches.
fn block() -> BlockProof {
    common::block(&[[0, 1], [1, 4]])
}

/// The record list is statement order, and each record is §1.3's layout read
/// off the statement and the shard's own proof.
#[test]
fn the_reconciliation_is_the_statement_and_the_proofs() {
    let block = block();
    let records = block.reconciliation().records;
    assert_eq!(records.len(), 4);
    assert_eq!(
        (records[0].family, records[0].shard_index),
        (INIT, 0),
        "the init family leads statement order"
    );
    assert_eq!((records[1].family, records[1].shard_index), (ADD, 0));
    for (i, r) in records.iter().enumerate() {
        assert_eq!(r.ts_window, block.shards[i].ts_window);
        assert_eq!(r.roots, block.statement.memory_roots[i]);
    }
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
        Err("the block has not one proof and root pair per shard")
    );
    let missing_proof = {
        let mut b = block();
        b.shards.pop();
        b
    };
    assert_eq!(
        BlockProof::from_bytes(&missing_proof.to_bytes()),
        Err("the block has not one proof and root pair per shard")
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
    let records = block().reconciliation();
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
    assert_eq!(check_ts_windows(&block().reconciliation().records), Ok(()));
    // The init shard's trivial window sits inside add/sub's and is exempt.
    let records = block().reconciliation().records;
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
    let consecutive = "the opening batches are not consecutive from shard 0";
    let bounded = "an opening batch is empty or longer than MAX_BATCH_SHARDS";
    let covering = "the opening batches do not end at the last shard";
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

/// **A shape's kinds are bounded before anything is sized from them**
/// (`docs/spec/proof.md` §5.3, §9): the four-shard block, its one batch
/// under a shape of its four kinds marked and padding after them. A padding
/// kind outside 12 to 22 variables — `2^11`, `2^23` or `2^40` rows,
/// `u32::MAX` variables — or of more than `MAX_KIND_COLUMNS` columns — 373,
/// `2^40`, `u32::MAX` — is refused by `BlockProof::shape` by name, and so at
/// decode where the wire can carry it; so are 252 padding positions of
/// `2^28` columns at `2^12`, for whose root layout the planner would ask
/// about 64 GiB. Each is a check of the shape's lists, in microseconds; the
/// widest kinds at the bounds are admitted and read back.
#[test]
fn a_shape_out_of_bounds_is_refused_before_anything_is_sized() {
    let key = vk();
    let marked: Vec<Kind> = [INIT, ADD, PIN, POUT]
        .map(|f| Kind::of_family(&key, f).expect("a key family"))
        .to_vec();
    let honest = common::block(&[[0, 4]]);
    let shaped = |padding: &[Kind]| {
        let mut b = honest.clone();
        let mut kinds = marked.clone();
        kinds.extend_from_slice(padding);
        let mut mask = vec![true; marked.len()];
        mask.resize(kinds.len(), false);
        b.openings[0].shape = Some(BatchShape { kinds, mask });
        b
    };
    let kind = |num_vars: u32, columns: [usize; 3]| Kind { num_vars, columns };
    let rows = "a batch shape's kind has fewer rows than 2^12 or more than 2^22";
    let columns = "a batch shape's kind has more than MAX_KIND_COLUMNS columns";
    let wide = MAX_KIND_COLUMNS + 1;
    let wire = u32::MAX as usize;
    let cases = [
        ("2^11 rows", vec![kind(11, [3, 0, 0])], rows, true),
        ("2^23 rows", vec![kind(23, [3, 0, 0])], rows, true),
        ("2^40 rows", vec![kind(40, [1, 0, 0])], rows, true),
        (
            "u32::MAX variables",
            vec![kind(u32::MAX, [1, 0, 0])],
            rows,
            true,
        ),
        ("373 columns", vec![kind(12, [wide, 0, 0])], columns, true),
        (
            "373 over three groups",
            vec![kind(22, [124, 124, 125])],
            columns,
            true,
        ),
        (
            "u32::MAX columns",
            vec![kind(12, [wire, 0, 0])],
            columns,
            true,
        ),
        (
            "u32::MAX columns a group",
            vec![kind(22, [wire; 3])],
            columns,
            true,
        ),
        (
            "2^40 columns",
            vec![kind(12, [1 << 40, 0, 0])],
            columns,
            false,
        ),
        (
            "252 positions of 2^28 columns",
            vec![kind(12, [1 << 28, 0, 0]); MAX_BATCH_SHARDS as usize - 4],
            columns,
            true,
        ),
    ];
    for (name, padding, want, on_the_wire) in cases {
        let b = shaped(&padding);
        assert_eq!(b.shape(), Err(want), "{name}");
        if on_the_wire {
            assert_eq!(BlockProof::from_bytes(&b.to_bytes()), Err(want), "{name}");
        }
    }

    for padding in [
        vec![kind(12, [MAX_KIND_COLUMNS, 0, 0])],
        vec![kind(22, [124, 124, 124]), marked[2]],
    ] {
        let b = shaped(&padding);
        assert_eq!(b.shape(), Ok(()), "{padding:?}");
        assert_eq!(BlockProof::from_bytes(&b.to_bytes()), Ok(b));
    }
}
