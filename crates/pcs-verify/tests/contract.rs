//! The verifier's contraction, run by run, against its reference, the walk
//! (`docs/spec/pcs.md` §4): one value, one set of row targets and one `κ̃` at
//! every fold of every schedule here, under either grouping, at several random
//! draws of `r₂`, the challenges and every other public input — each fold's
//! successor aligned (R10) and no term of its walk on a padding entry. The
//! shapes and levels are synthetic, to reach every case; the menu's are
//! `verifier-core`'s `tests/contract.rs`.

mod common;

use common::{check_fold, check_schedule, Claims, Rng};
use field::Fp;
use pcs_verify::params::{Level, Method, FAMILY_128, FAMILY_64, OPEN_SLICE};
use pcs_verify::relation::setup_len;
use pcs_verify::verify::log2_ceil;
use pcs_verify::{Grouping, Schedule, Shape};

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

fn shape(num_vars: u32, columns: &[usize]) -> Shape {
    Shape {
        num_vars,
        columns: columns.to_vec(),
    }
}

/// Every fold of the schedule of `batch` under either grouping, `draws` draws
/// a fold.
fn check(batch: &[Shape], draws: u64, seed: u64) {
    for (i, g) in GROUPINGS.into_iter().enumerate() {
        let s = Schedule::new(batch, g).expect("a table plans it");
        check_schedule(&s, draws, seed + i as u64);
    }
}

/// `pcs-verify`'s planner batches: one shard; shards of one, two and three
/// column groups at several heights; one shape twice; a 2^20 shard of three.
#[test]
fn the_planners_batches_contract_as_they_walk() {
    let batches = [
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
        vec![
            shape(13, &[3, 1, 2]),
            shape(12, &[2, 1]),
            shape(12, &[4, 6]),
            shape(13, &[3, 1, 2]),
            shape(16, &[2, 1]),
        ],
    ];
    for (i, batch) in batches.iter().enumerate() {
        check(batch, 3, 100 * i as u64);
    }
}

/// A root of 255 to 513 blocks, one a column: its opening slices end before,
/// at and after a group's end, and a slice holds one block.
#[test]
fn opening_slices_at_every_boundary_contract_as_they_walk() {
    for (i, shards) in [
        vec![[199, 1], [54, 1]],
        vec![[199, 1], [55, 1]],
        vec![[199, 1], [56, 1]],
        vec![[255, 1], [255, 1]],
        vec![[255, 1], [254, 1], [1, 1]],
    ]
    .iter()
    .enumerate()
    {
        let batch: Vec<Shape> = shards.iter().map(|c| shape(12, c)).collect();
        check(&batch, 2, 1000 + 10 * i as u64);
    }
}

/// 64 shards: of one small shape, so 64 groups of one geometry whose runs
/// start at every offset a block's digits can; and of four shapes in turn,
/// whose groups' regions and slices start between buckets.
#[test]
fn sixty_four_shards_contract_as_they_walk() {
    let one = vec![shape(12, &[3, 1]); 64];
    check(&one, 2, 2000);
    let four: Vec<Shape> = [
        shape(12, &[1]),
        shape(13, &[2, 3]),
        shape(12, &[5, 1, 2]),
        shape(14, &[1, 1]),
    ]
    .into_iter()
    .cycle()
    .take(64)
    .collect();
    check(&four, 2, 2100);
}

/// A packing level of `blocks` blocks over `d_A`, each group's own geometry
/// differing: `src_digits` 4 is root-like (`2^16` sources, `b⋆ = 2^3`), else
/// level-1-like (identity sources, `b⋆ = 2^4`).
#[allow(clippy::too_many_arguments)]
fn pack(
    d_a: usize,
    src_digits: usize,
    m: usize,
    n_a: usize,
    n_b: usize,
    fold_digits: usize,
    blocks: usize,
    compress: bool,
) -> Level {
    let (src_log, log_b, open_digits) = match src_digits {
        4 => (16, 3, 22),
        _ => (0, 4, 16),
    };
    Level {
        method: Method::Pack,
        d_a,
        family: FAMILY_128,
        m,
        input_len: blocks * m * d_a,
        blocks,
        src_log,
        src_digits,
        n_a,
        n_b,
        n_d: 2,
        log_b,
        open_digits,
        fold_digits,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress,
        s_max: None,
    }
}

/// An evaluation-trace level on the Euclidean route.
fn trace(blocks: usize, n_a: usize, log_b: u32, compress: bool) -> Level {
    Level {
        method: Method::Trace,
        d_a: 64,
        family: FAMILY_64,
        m: 4,
        input_len: blocks * 4 * 64,
        blocks,
        src_log: 0,
        src_digits: 1,
        n_a,
        n_b: 1,
        n_d: 2,
        log_b,
        open_digits: 64usize.div_ceil(log_b as usize),
        fold_digits: 4,
        slice_blocks: 32,
        open_blocks: OPEN_SLICE,
        compress,
        s_max: Some(1 << 40),
    }
}

/// Levels no planner makes, to reach what it does not: a root of three
/// groups of different `m`, `n_A`, `n_B` and response digits at `d_A = 256`,
/// compressed or not; packing levels of `n_A` up to 3; trace levels at every
/// `b⋆`, compressed or not, of one to 300 blocks.
#[test]
fn synthetic_levels_contract_as_they_walk() {
    let mut rng = Rng(3000);
    let mut seed = 3000;
    let mut run = |parts: &[(&Level, Vec<usize>)], claims: &Claims| {
        let need = parts.iter().map(|(l, _)| setup_len(l)).max().unwrap();
        let setup: Vec<Fp> = (0..need).map(|_| rng.fp()).collect();
        for _ in 0..3 {
            seed += 1;
            check_fold(parts, claims, &setup, seed);
        }
    };
    for compress in [true, false] {
        let (one, two) = (
            |b| pack(256, 4, 1, 1, 2, 7, b, compress),
            |b| pack(256, 4, 2, 2, 1, 8, b, compress),
        );
        let groups = [
            (one(130), vec![130]),
            (two(100), vec![70, 30]),
            (one(70), vec![50, 20]),
        ];
        let parts: Vec<(&Level, Vec<usize>)> = groups.iter().map(|(l, c)| (l, c.clone())).collect();
        // A point per group: the packing, tail and position variables, then
        // the blocks of one of its claims (a column each).
        let claims = Claims::Root(
            parts
                .iter()
                .zip([13, 10, 7])
                .map(|((g, _), columns)| {
                    let vars = g.stride().trailing_zeros() as usize
                        + g.family.dim.trailing_zeros() as usize
                        + g.m.trailing_zeros() as usize
                        + log2_ceil(g.blocks / columns);
                    (vars, columns)
                })
                .collect(),
        );
        run(&parts, &claims);
        for (n_a, blocks) in [(1, 300), (2, 33), (3, 1)] {
            let l = pack(256, 1, 2, n_a, 2, 3, blocks, compress);
            let parts = [(&l, vec![blocks])];
            run(&parts, &Claims::After(log2_ceil(l.input_len)));
        }
        for log_b in [4, 5, 6] {
            for (n_a, blocks) in [(2, 300), (1, 1), (3, 37)] {
                let l = trace(blocks, n_a, log_b, compress);
                let parts = [(&l, vec![blocks])];
                run(&parts, &Claims::After(log2_ceil(l.input_len)));
            }
        }
    }
}
