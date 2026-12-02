//! Opening batches end to end (`docs/spec/pcs.md` §7): shards of mixed
//! shapes — families of one, two and three column groups, at heights whose
//! root levels differ in block length — each at its own point, opened by one
//! proof under either grouping; a family's `S` opener held by two shards, and
//! by each of 64, the block layer's most; the opening slices cut over the
//! batch's blocks across group boundaries and at one; and a batch of one
//! shard the lone shard's opening, byte for byte. What a batch's verifier
//! refuses is `tests/tamper.rs`.

mod common;

use std::collections::BTreeSet;

use common::{batch, case, check, open, prove_over, shards, Batch, BOTH, FIVE};
use constants::transcript_tags::PCS_CHALLENGE;
use pcs::params::OPEN_SLICE;
use pcs::relation::Layout;
use pcs::{shared_setup, Grouping, Proof, Schedule, Shape};
use transcript::Transcript;

fn schedule(b: &Batch, grouping: Grouping) -> Schedule {
    let shapes: Vec<Shape> = b.shards.iter().map(|sh| sh.shape.clone()).collect();
    Schedule::new(&shapes, grouping).expect("a table plans the batch")
}

/// Open `b` under `grouping` and verify it. The root has a group a shard
/// (`Shard`) or a column group (`Commitment`), a response each; a payload an
/// opening slice; and its first nonce admits every group's response, which
/// fails only with probability `2^−40` a group (`docs/spec/pcs.md` §7.2).
fn round_trip(b: &Batch, grouping: Grouping) -> Proof {
    let s = schedule(b, grouping);
    let groups = match grouping {
        Grouping::Shard => b.shards.len(),
        Grouping::Commitment => b.shards.iter().map(|sh| sh.commitments.len()).sum(),
    };
    let lay = Layout::new(&s.parts(0));
    assert_eq!((s.groups.len(), lay.groups.len()), (groups, groups));
    let proof = open(b, grouping);
    assert_eq!(
        proof.folds[0].opening.len(),
        lay.blocks.div_ceil(OPEN_SLICE)
    );
    assert_eq!(proof.folds[0].nonce, 0, "{grouping:?}: the first nonce");
    assert_eq!(
        check(b, &shards(b), grouping, &proof),
        Ok(()),
        "{grouping:?}"
    );
    proof
}

/// The root block lengths of the batch's shards.
fn block_lengths(b: &Batch) -> BTreeSet<usize> {
    let s = schedule(b, Grouping::Shard);
    s.groups.iter().map(|g| g.level.m).collect()
}

#[test]
fn a_batch_of_two_shards_opens() {
    let b = batch(11, &[(12, &[4, 2]), (13, &[3])], &[]);
    assert_eq!(block_lengths(&b), BTreeSet::from([2, 4]));
    for grouping in BOTH {
        round_trip(&b, grouping);
    }
}

#[test]
fn a_batch_of_three_shards_opens() {
    let b = batch(
        12,
        &[(12, &[4, 2]), (14, &[1, 1, 1]), (13, &[3, 1, 2])],
        &[],
    );
    assert_eq!(block_lengths(&b), BTreeSet::from([2, 4]));
    for grouping in BOTH {
        round_trip(&b, grouping);
    }
}

#[test]
fn a_batch_of_five_shards_opens() {
    let b = batch(13, &FIVE, &[(0, 3)]);
    assert_eq!(block_lengths(&b), BTreeSet::from([2, 4, 8]));
    assert_eq!(
        b.shards[0].commitments.last(),
        b.shards[3].commitments.last(),
        "one S opener in two shards"
    );
    assert_ne!(b.shards[0].point, b.shards[3].point);
    for grouping in BOTH {
        round_trip(&b, grouping);
    }
}

/// A batch of the block layer's most shards, 64 (`docs/spec/proof.md`
/// §5.1), each of three column groups and every one holding the first's `S`
/// opener at its own point, as a family's shards do: 64 groups, or 192 under
/// `Grouping::Commitment`, and one commitment in 64 of them.
#[test]
fn a_batch_of_64_shards_opens() {
    let shapes = [(12, &[1, 1, 1][..]); 64];
    let keys: Vec<(usize, usize)> = (1..64).map(|to| (0, to)).collect();
    let b = batch(15, &shapes, &keys);
    assert!(b.shards.iter().all(|sh| sh.commitments[2] == 2));
    for grouping in BOTH {
        round_trip(&b, grouping);
    }
}

/// The opening slices are the batch's blocks in order, whatever their groups
/// (`docs/spec/pcs.md` §4): 259 blocks of three shards whose root levels
/// differ in block length, response digits and slice width are cut at 256
/// inside a group, under either grouping.
#[test]
fn opening_slices_cross_group_boundaries() {
    let b = batch(14, &[(12, &[150, 100]), (13, &[3]), (12, &[4, 2])], &[]);
    for grouping in BOTH {
        let s = schedule(&b, grouping);
        let levels = |f: fn(&pcs::params::Level) -> usize| -> BTreeSet<usize> {
            s.groups.iter().map(|g| f(&g.level)).collect()
        };
        assert_eq!(levels(|l| l.m), BTreeSet::from([2, 4]));
        assert_eq!(levels(|l| l.fold_digits), BTreeSet::from([8, 9]));
        let lay = Layout::new(&s.parts(0));
        assert_eq!(lay.opens, [(0, 256), (256, 3)]);
        assert!(
            lay.groups
                .iter()
                .any(|g| g.first < 256 && 256 < g.first + g.blocks),
            "{grouping:?}: a slice ends inside a group"
        );
        round_trip(&b, grouping);
    }
}

/// The root's opening slices at and around their width: 255, 256 and 257
/// blocks, 512 and 513, from two shards of one block a column; and 259 whose
/// first slice ends where the first shard does.
#[test]
fn opening_slices_cut_at_256_batch_blocks() {
    for (seed, cols, blocks) in [
        (21, [200, 55], 255),
        (22, [200, 56], 256),
        (23, [200, 57], 257),
        (24, [300, 212], 512),
        (25, [300, 213], 513),
        (26, [256, 3], 259),
    ] {
        let b = batch(seed, &[(12, &cols[..1]), (12, &cols[1..])], &[]);
        let s = schedule(&b, Grouping::Shard);
        assert_eq!(
            s.groups.iter().map(|g| g.level.blocks).sum::<usize>(),
            blocks
        );
        let proof = round_trip(&b, Grouping::Shard);
        assert_eq!(proof.folds[0].opening.len(), blocks.div_ceil(OPEN_SLICE));
    }
}

/// A batch of one shard is the lone shard's opening, byte for byte: a shard
/// made alone, as `tests/open.rs` makes one, and opened by `pcs::open` over
/// the key's setup, is the opening of the same shard as a batch of one under
/// `Grouping::Shard`, and it verifies. The transcript's challenge after it,
/// which every message of the proof fixes, is the one recorded at `d1cfbc9`
/// for each shape — two, one and three column groups, more than 256 root
/// blocks, and every fold kind: the root alone at one column, a trace fold
/// without compression at `2^12` by `[4, 2]` and `2^13` by `[3, 1, 2]`, and
/// with it at `2^16` and at 260 columns.
///
/// Through stage A the values here were the openings v2.0.0's prover made of
/// a shard alone, before batches, at `a8dc9e5`; Akita-R changed every
/// opening (`docs/spec/pcs.md` §4, §7.2). The lone shard is opened over the
/// key's whole setup, not the prefix its case holds: a scan's rounds and `s`,
/// and the merge, read `S̃` on all of `{0,1}^22` (§4.1, §7.3).
#[test]
fn a_batch_of_one_shard_is_the_lone_shards_opening() {
    let recorded: [(u64, u32, &[usize], [u64; 2]); 5] = [
        (1, 12, &[4, 2], [2732845112571869419, 14532296251567215167]),
        (2, 16, &[4, 2], [3794425699810671035, 7764730667982889753]),
        (4, 12, &[260], [5697757241272357410, 14919249849855666195]),
        (5, 12, &[1], [13704195181451229633, 16658143264089158300]),
        (
            6,
            13,
            &[3, 1, 2],
            [10964695260907730803, 3231600729751413520],
        ),
    ];
    let setup = shared_setup();
    for (seed, n, groups, after) in recorded {
        let c = case(seed, n, groups);
        let mut t = Transcript::new();
        let lone = prove_over(&c, &setup.0, &mut t);
        let got = t.challenge(PCS_CHALLENGE);
        assert_eq!(
            [got.c0.to_u64(), got.c1.to_u64()],
            after,
            "({n}, {groups:?}) opens as recorded"
        );
        let b = batch(seed, &[(n, groups)], &[]);
        assert_eq!(
            open(&b, Grouping::Shard),
            lone,
            "({n}, {groups:?}): a batch of one is the lone shard's opening"
        );
        assert_eq!(check(&b, &shards(&b), Grouping::Shard, &lone), Ok(()));
    }
}
