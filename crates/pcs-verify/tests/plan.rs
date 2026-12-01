//! The planner (`docs/spec/pcs.md` §5): a batch's schedule from its shards'
//! shapes and its grouping. The menu's shapes are `verifier-core`'s
//! `tests/plan.rs`; these are synthetic, to reach every case.

mod common;

use std::collections::BTreeMap;

use common::check_aligned;
use pcs_verify::params::{
    successor_len, try_linf_rank, v2_successor_len, Level, Terminal, D_C, OPEN_SLICE,
};
use pcs_verify::relation::{open_width, Layout};
use pcs_verify::{setup_need, Commitment, Grouping, Schedule, Shape, SETUP_LEN};

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

fn shape(num_vars: u32, columns: &[usize]) -> Shape {
    Shape {
        num_vars,
        columns: columns.to_vec(),
    }
}

/// The menu's family kinds side by side, the five shards `crates/pcs`'s
/// batch suites open: `M`, `W` and `S` twice, `M` and `S` at two heights, and
/// `M` and `W`.
fn five() -> Vec<Shape> {
    vec![
        shape(13, &[3, 1, 2]),
        shape(12, &[2, 1]),
        shape(12, &[4, 6]),
        shape(13, &[3, 1, 2]),
        shape(16, &[2, 1]),
    ]
}

/// A batch of every kind the planner meets: one shard, shards of one, two and
/// three column groups at several heights, and one shape twice — a family's
/// key commitment in two shards.
fn batches() -> Vec<Vec<Shape>> {
    vec![
        vec![shape(12, &[4, 2])],
        vec![shape(16, &[4, 2])],
        vec![shape(12, &[1])],
        vec![shape(20, &[27, 51, 11])],
        vec![
            shape(12, &[4, 2]),
            shape(13, &[3]),
            shape(14, &[1, 1, 1]),
            shape(12, &[2, 5, 1]),
            shape(12, &[4, 2]),
        ],
        vec![shape(16, &[164, 130]), shape(16, &[2, 1]), shape(12, &[3])],
        five(),
    ]
}

/// The schedule is a function of the shapes, in order, and the grouping.
#[test]
fn a_schedule_is_a_function_of_its_shapes_and_grouping() {
    for batch in batches() {
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).expect("a table plans it");
            assert_eq!(Schedule::new(&batch, g), Some(s.clone()));
            assert_eq!((s.shapes.as_slice(), s.grouping), (batch.as_slice(), g));
        }
    }
    let (a, b) = (shape(12, &[4, 2]), shape(14, &[1, 1, 1]));
    let ab = Schedule::new(&[a.clone(), b.clone()], Grouping::Shard).unwrap();
    let ba = Schedule::new(&[b, a], Grouping::Shard).unwrap();
    assert_eq!(
        ab.groups[0].level, ba.groups[1].level,
        "a group is its shard's"
    );
    assert_ne!(ab.groups, ba.groups, "the batch's order is its groups'");
}

/// A shard opened alone, one group, is its root level: the level its
/// commitments are formed under before any batch is known.
#[test]
fn one_shard_alone_is_its_root_level() {
    for batch in batches().into_iter().filter(|b| b.len() == 1) {
        let s = Schedule::new(&batch, Grouping::Shard).unwrap();
        let root = batch[0].root().expect("a root level");
        assert_eq!(s.groups.len(), 1);
        assert_eq!(s.groups[0].commitments, 0..batch[0].columns.len());
        assert_eq!(s.groups[0].level, root);
        assert_eq!(
            s.groups[0].level.input_len,
            batch[0].columns.iter().sum::<usize>() << batch[0].num_vars
        );
    }
}

/// A group a shard or a group a column group: the same blocks, opening slices
/// and partials either way, each group under its shard's frozen geometry.
#[test]
fn groups_follow_the_grouping_under_their_shards_geometry() {
    for batch in batches() {
        let by_shard = Schedule::new(&batch, Grouping::Shard).unwrap();
        let by_group = Schedule::new(&batch, Grouping::Commitment).unwrap();
        assert_eq!(by_shard.groups.len(), batch.len());
        let column_groups: usize = batch.iter().map(|s| s.columns.len()).sum();
        assert_eq!(by_group.groups.len(), column_groups);
        for s in [&by_shard, &by_group] {
            let blocks: usize = s.groups.iter().map(|g| g.level.blocks).sum();
            let first = &s.groups[0].level;
            let mut previous = None;
            for g in &s.groups {
                let shape = &batch[g.shard];
                let root = shape.root().unwrap();
                let columns: usize = shape.columns[g.commitments.clone()].iter().sum();
                let l = &g.level;
                assert!(previous.is_none_or(|p| p <= (g.shard, g.commitments.start)));
                previous = Some((g.shard, g.commitments.end));
                // Its own blocks and length, the commitments' geometry.
                assert_eq!(
                    l.blocks,
                    columns * ((1 << shape.num_vars) / root.block_len())
                );
                assert_eq!(l.input_len, columns << shape.num_vars);
                let frozen = |l: &Level| (l.m, l.n_a, l.n_b, l.slice_blocks, l.fold_digits);
                assert_eq!(frozen(l), frozen(&root));
                // The batch's: one range alphabet, one opening matrix.
                assert_eq!(l.open_blocks, blocks.min(OPEN_SLICE));
                let shared = |l: &Level| {
                    let fields = (l.method, l.d_a, l.family, l.src_log, l.src_digits);
                    (fields, l.log_b, l.open_digits, l.compress, l.s_max, l.n_d)
                };
                assert_eq!(shared(l), shared(first));
            }
        }
        // The two differ only in the responses and the rows that read them.
        let (shard, group) = (
            Layout::new(&by_shard.parts(0)),
            Layout::new(&by_group.parts(0)),
        );
        assert_eq!((&shard.slices, &shard.opens), (&group.slices, &group.opens));
        let same = |l: &Layout| {
            (
                l.e.len,
                l.t.len,
                l.q_outer.len,
                l.q_open.len,
                l.c1.len,
                l.q2.len,
            )
        };
        assert_eq!(same(&shard), same(&group));
        // A response a group, each at a multiple of its plane.
        let per = |s: &Schedule| -> usize {
            s.groups
                .iter()
                .map(|g| g.level.m * g.level.src_digits * g.level.fold_digits * g.level.d_a)
                .sum()
        };
        let responses = |l: &Layout| -> usize { l.groups.iter().map(|g| g.z.len).sum() };
        assert_eq!(
            (responses(&shard), responses(&group)),
            (per(&by_shard), per(&by_group))
        );
        assert!(shard.z.len >= per(&by_shard) && group.z.len >= per(&by_group));
        let first = &by_shard.groups[0].level;
        let d_op = first.d_op() * first.places();
        assert_eq!(shard.q_fold.len, batch.len() * d_op);
        assert_eq!(group.q_fold.len, column_groups * d_op);
    }
}

/// `parts`, `next` and `folds` route every fold: the root's groups, then one
/// witness a fold, each the last one's whole successor, its class `2^μ`
/// (`docs/spec/pcs.md` §5, R10), in whole blocks.
#[test]
fn every_fold_reads_the_last_ones_successor() {
    for batch in batches() {
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).unwrap();
            assert_eq!(s.folds(), 1 + s.levels.len());
            let root = s.parts(0);
            assert_eq!(root.len(), s.groups.len());
            for (part, group) in root.iter().zip(&s.groups) {
                assert_eq!(part.0, &group.level);
                assert_eq!(part.1.iter().sum::<usize>(), group.level.blocks);
            }
            let mut len = Layout::new(&root).class();
            for h in 1..s.folds() {
                let l = &s.levels[h - 1];
                assert_eq!(s.next(h - 1), Some(l));
                assert_eq!(s.parts(h), vec![(l, vec![l.blocks])]);
                assert_eq!(
                    l.input_len,
                    len,
                    "fold {h} opens fold {}'s successor",
                    h - 1
                );
                assert!(len.is_power_of_two() && l.blocks * l.block_len() == len);
                len = successor_len(l);
                assert_eq!(len, Layout::new(&s.parts(h)).class());
            }
            assert!(len.is_power_of_two());
            let tm = &s.terminal;
            assert_eq!(len % (tm.d_a * tm.m), 0, "the terminal's blocks are whole");
            assert_eq!(s.next(s.folds() - 1), None, "the terminal opens the last");
        }
    }
}

/// A batch's root of `B` blocks has `⌈B/256⌉` opening slices, in block order
/// whatever their group, and every group's level the batch's `open_blocks`.
#[test]
fn the_root_opens_in_slices_of_the_batchs_blocks() {
    for (shards, want) in [
        (vec![[199, 1], [54, 1]], 255),
        (vec![[199, 1], [55, 1]], 256),
        (vec![[199, 1], [56, 1]], 257),
        (vec![[255, 1], [255, 1]], 512),
        (vec![[255, 1], [254, 1], [1, 1]], 513),
    ] {
        let batch: Vec<Shape> = shards.iter().map(|c| shape(12, c)).collect();
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).unwrap();
            let blocks: usize = s.groups.iter().map(|g| g.level.blocks).sum();
            assert_eq!(blocks, want, "one block a column at 2^12");
            let lay = Layout::new(&s.parts(0));
            let runs: Vec<(usize, usize)> = (0..blocks)
                .step_by(OPEN_SLICE)
                .map(|first| (first, OPEN_SLICE.min(blocks - first)))
                .collect();
            assert_eq!(lay.opens, runs);
            assert_eq!(lay.opens.len(), blocks.div_ceil(OPEN_SLICE));
            assert!(s
                .groups
                .iter()
                .all(|g| g.level.open_blocks == blocks.min(OPEN_SLICE)));
        }
    }
}

/// Every level's `n_d` is the table's rank at one opening slice's width:
/// each root group's at the batch's `open_blocks`, and each later level's.
/// The batch `five()` has 37 root blocks, a slice of 3,256 elements of
/// `R_64`, which needs rank 2 where its first shard alone, 6 blocks, needs 1:
/// this test fails under the mutant that keeps the first group's own `n_d`
/// (`n_d := first.n_d` in `Schedule::new`), which leaves that batch's opening
/// matrix below the 128-bit floor.
#[test]
fn every_n_d_is_the_tables_rank_at_one_opening_slice() {
    for batch in batches() {
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).unwrap();
            for l in s.groups.iter().map(|g| &g.level).chain(&s.levels) {
                let eta = (1 << l.log_b) - 1;
                let rank = try_linf_rank(D_C, eta, open_width(l));
                assert_eq!(Some(l.n_d), rank, "{batch:?}, {g:?}");
            }
        }
    }
    let five = five();
    let alone = five[0].root().expect("a root level");
    assert_eq!((alone.blocks, open_width(&alone), alone.n_d), (6, 528, 1));
    for g in GROUPINGS {
        let s = Schedule::new(&five, g).unwrap();
        let root = &s.groups[0].level;
        assert_eq!((root.open_blocks, open_width(root)), (37, 3256), "{g:?}");
        assert!(s.groups.iter().all(|g| g.level.n_d == 2), "{g:?}");
    }
}

/// Every fold's successor is aligned (`docs/spec/pcs.md` §4, R10): every local
/// run a power of two at a multiple of itself, its segments in order,
/// disjoint and inside its class — at the root of every batch under either
/// grouping, and at every later level.
#[test]
fn every_successor_is_aligned() {
    for batch in batches() {
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).unwrap();
            for h in 0..s.folds() {
                let parts = s.parts(h);
                check_aligned(&parts, &Layout::new(&parts));
            }
        }
    }
}

/// Everything after the root is a function of the root successor's class
/// alone (`docs/spec/pcs.md` §5, R10): one shard of `c` columns at `2^12` to
/// `2^14`, `c` 1 to 48, has a few root classes, and any two batches of one
/// class have one tail. A root level is still chosen on v2.0.0's layout,
/// which the aligned one never undercuts.
#[test]
fn the_tail_is_a_function_of_the_root_successors_class() {
    let mut tails: BTreeMap<usize, (Vec<Level>, Terminal)> = BTreeMap::new();
    let mut shared = 0;
    for vars in 12..=14 {
        for c in 1..=48 {
            let batch = [shape(vars, &[c, 1])];
            let s = Schedule::new(&batch, Grouping::Shard).unwrap();
            let root = Layout::new(&s.parts(0));
            let l = &s.groups[0].level;
            let blocks = s.parts(0)[0].1.clone();
            assert!(v2_successor_len(l, &blocks) <= root.len, "{batch:?}");
            let tail = (s.levels.clone(), s.terminal.clone());
            match tails.get(&root.class()) {
                Some(t) => {
                    assert_eq!(t, &tail, "{batch:?}: one class, one tail");
                    shared += 1;
                }
                None => {
                    tails.insert(root.class(), tail);
                }
            }
        }
    }
    assert!(shared > 0 && tails.len() < 3 * 48, "classes are shared");
}

/// Every view of every schedule lies in the setup a key carries.
#[test]
fn every_schedule_reads_within_the_setup() {
    for batch in batches() {
        for g in GROUPINGS {
            let s = Schedule::new(&batch, g).unwrap();
            assert!(setup_need(&s) <= SETUP_LEN);
        }
    }
}

/// A shape out of range, or a batch no table plans, is refused, never a panic.
#[test]
fn a_shape_list_off_the_tables_is_refused() {
    let refused = [
        vec![],
        vec![shape(11, &[4])],
        vec![shape(12, &[])],
        vec![shape(12, &[4, 0])],
        vec![shape(12, &[1 << 40])],
        vec![shape(40, &[1 << 20])],
        vec![shape(63, &[1])],
        vec![shape(64, &[1])],
        vec![shape(u32::MAX, &[1])],
        vec![shape(12, &[usize::MAX, 1])],
        vec![shape(12, &[4, 2]), shape(12, &[1 << 40])],
    ];
    for batch in refused {
        for g in GROUPINGS {
            assert_eq!(Schedule::new(&batch, g), None, "{batch:?}");
        }
        // No commitment, not even the empty one, fits a shape with no root.
        for s in batch.iter().filter(|s| s.root().is_none()) {
            assert!(!s.fits(&Commitment(Vec::new()), 0), "{s:?}");
        }
    }
}
