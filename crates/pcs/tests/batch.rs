//! Opening batches end to end (`docs/spec/pcs.md` §7): shards of mixed
//! shapes — families of one, two and three column groups, at heights whose
//! root levels differ in block length — each at its own point, opened by one
//! proof under either grouping; a family's `S` opener held by two shards; the
//! opening slices cut over the batch's blocks across group boundaries; and a
//! batch of one shard the lone shard's opening, byte for byte.

mod common;

use std::collections::BTreeSet;

use common::{case, columns, fp2, prove};
use constants::transcript_tags::PCS_CHALLENGE;
use field::Fp2;
use pcs::params::OPEN_SLICE;
use pcs::relation::Layout;
use pcs::{
    commit, open_grouped, shared_setup, verify_grouped, Grouping, Opener, Proof, Schedule, Setup,
    Shape, Shard, ShardOpener, Source,
};
use poly::MultilinearPoly;
use transcript::Transcript;

const BOTH: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

/// A batch: its commitments — a column group's columns and opener, a family's
/// `S` once however many shards hold it — and its shards in order.
struct Batch {
    setup: Setup,
    commitments: Vec<(Vec<MultilinearPoly>, Opener)>,
    shards: Vec<Held>,
}

/// One shard of a batch: its shape, its column groups' commitments as
/// indices into the batch's, its point and its values.
struct Held {
    shape: Shape,
    commitments: Vec<usize>,
    point: Vec<Fp2>,
    values: Vec<Fp2>,
}

/// A batch of shards of `shapes`, `(n, columns of each column group)`, each
/// group committed under its shard's root level over the key's setup, each
/// shard at a random point. For each `(from, to)` of `keys`, shard `to`'s
/// last column group is shard `from`'s commitment, as a family's `S` is.
fn batch(seed: u64, shapes: &[(u32, &[usize])], keys: &[(usize, usize)]) -> Batch {
    let mut rng = test_support::Rng::new(seed);
    let setup = shared_setup();
    let mut commitments: Vec<(Vec<MultilinearPoly>, Opener)> = Vec::new();
    let mut shards: Vec<Held> = Vec::new();
    for (i, &(n, groups)) in shapes.iter().enumerate() {
        let shape = Shape {
            num_vars: n,
            columns: groups.to_vec(),
        };
        let root = shape.root().expect("a root level");
        let key = keys.iter().find(|k| k.1 == i).map(|&(from, _)| {
            assert_eq!(shards[from].shape, shape, "a key commitment of one family");
            *shards[from].commitments.last().expect("a column group")
        });
        let mut own = Vec::new();
        let mut first = 0;
        for (j, &cols) in groups.iter().enumerate() {
            first += cols;
            match key.filter(|_| j + 1 == groups.len()) {
                Some(c) => own.push(c),
                None => {
                    let cs = columns(&mut rng, n, root.d_a, first - cols, cols);
                    let refs: Vec<&MultilinearPoly> = cs.iter().collect();
                    let o = commit(&setup.0, &root, &Source::Columns(&refs));
                    commitments.push((cs, o));
                    own.push(commitments.len() - 1);
                }
            }
        }
        let point: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
        let values = own
            .iter()
            .flat_map(|&c| commitments[c].0.iter().map(|col| col.evaluate(&point)))
            .collect();
        shards.push(Held {
            shape,
            commitments: own,
            point,
            values,
        });
    }
    Batch {
        setup,
        commitments,
        shards,
    }
}

fn schedule(b: &Batch, grouping: Grouping) -> Schedule {
    let shapes: Vec<Shape> = b.shards.iter().map(|sh| sh.shape.clone()).collect();
    Schedule::new(&shapes, grouping).expect("a table plans the batch")
}

/// The batch's opening under `grouping`, in a fresh transcript.
fn open(b: &Batch, grouping: Grouping) -> Proof {
    let refs: Vec<Vec<&MultilinearPoly>> = b
        .commitments
        .iter()
        .map(|(cs, _)| cs.iter().collect())
        .collect();
    let shards: Vec<ShardOpener> = b
        .shards
        .iter()
        .map(|sh| ShardOpener {
            commitments: sh
                .commitments
                .iter()
                .map(|&c| (&b.commitments[c].1, Source::Columns(&refs[c])))
                .collect(),
            point: &sh.point,
            values: &sh.values,
        })
        .collect();
    open_grouped(&mut Transcript::new(), &b.setup.0, &shards, grouping)
}

/// The batch's shards as the verifier is given them.
fn shards(b: &Batch) -> Vec<Shard<'_>> {
    b.shards
        .iter()
        .map(|sh| Shard {
            commitments: sh
                .commitments
                .iter()
                .map(|&c| (&b.commitments[c].1.commitment, b.commitments[c].0.len()))
                .collect(),
            point: &sh.point,
            values: &sh.values,
        })
        .collect()
}

fn check(b: &Batch, shards: &[Shard], grouping: Grouping, proof: &Proof) -> Result<(), pcs::Error> {
    verify_grouped(&mut Transcript::new(), &b.setup.0, shards, grouping, proof)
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

/// The menu's family kinds side by side: `M`, `W` and `S` twice, the second
/// shard of the family holding the first's `S` opener at its own point; `M`
/// and `S` with no `W`, at two heights; and `M` and `W` with no `S`.
const FIVE: [(u32, &[usize]); 5] = [
    (13, &[3, 1, 2]),
    (12, &[2, 1]),
    (12, &[4, 6]),
    (13, &[3, 1, 2]),
    (16, &[2, 1]),
];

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

/// A batch's opening is of that batch: a changed value of its second shard,
/// two shards of one shape swapped, each with its commitments, point and
/// values, a coordinate of one shard's point, and the other grouping, are
/// each refused.
#[test]
fn a_batch_other_than_the_one_opened_is_refused() {
    let b = batch(13, &FIVE, &[(0, 3)]);
    for grouping in BOTH {
        let proof = open(&b, grouping);
        let honest = shards(&b);
        assert_eq!(check(&b, &honest, grouping, &proof), Ok(()));
        let refused = |s: &[Shard], name: &str| {
            let got = check(&b, s, grouping, &proof);
            assert!(got.is_err(), "{grouping:?}: {name} is refused");
        };
        let mut values = b.shards[1].values.clone();
        values[1] += Fp2::ONE;
        let mut s = shards(&b);
        s[1].values = &values;
        refused(&s, "a value of the second shard");
        let mut s = shards(&b);
        s.swap(0, 3);
        refused(&s, "two shards of one shape swapped");
        let mut point = b.shards[2].point.clone();
        point[7] += Fp2::ONE;
        let mut s = shards(&b);
        s[2].point = &point;
        refused(&s, "a coordinate of the third shard's point");
        let other = match grouping {
            Grouping::Shard => Grouping::Commitment,
            Grouping::Commitment => Grouping::Shard,
        };
        assert!(
            check(&b, &honest, other, &proof).is_err(),
            "a {grouping:?} opening is refused under {other:?}"
        );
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
/// blocks, 512 and 513, from two shards of one block a column.
#[test]
fn opening_slices_cut_at_256_batch_blocks() {
    for (seed, cols, blocks) in [
        (21, [200, 55], 255),
        (22, [200, 56], 256),
        (23, [200, 57], 257),
        (24, [300, 212], 512),
        (25, [300, 213], 513),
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

/// A batch of one shard is the opening the prover made of a shard alone
/// before batches, at `f0fd1df`, byte for byte: the transcript's challenge
/// after it, which every message of the proof fixes, is the one recorded
/// there for each shape — two, one and three column groups, more than 256
/// root blocks, and every fold kind at `n = 16`.
#[test]
fn a_batch_of_one_shard_is_the_lone_shards_opening() {
    let recorded: [(u64, u32, &[usize], [u64; 2]); 5] = [
        (1, 12, &[4, 2], [10757013038108158888, 15162145335459113193]),
        (2, 16, &[4, 2], [11563946247486676183, 7046083340645001780]),
        (4, 12, &[260], [3059454467937703041, 12240688263652889342]),
        (5, 12, &[1], [8178341836601629478, 7743228434839393098]),
        (
            6,
            13,
            &[3, 1, 2],
            [2039150379235602736, 1976525314217635469],
        ),
    ];
    for (seed, n, groups, after) in recorded {
        let c = case(seed, n, groups);
        let mut t = Transcript::new();
        let _ = prove(&c, &mut t);
        let got = t.challenge(PCS_CHALLENGE);
        assert_eq!(
            [got.c0.to_u64(), got.c1.to_u64()],
            after,
            "({n}, {groups:?}) opens as before batches"
        );
    }
}
