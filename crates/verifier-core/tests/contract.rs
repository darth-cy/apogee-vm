//! The verifier's contraction, run by run, against its reference, the walk
//! (`docs/spec/pcs.md` §4), over the menu: every registered shape alone, the
//! reference block, mixed batches of 1 to 64 shards and up to the ceiling,
//! and the largest batches — every fold of each schedule, under either
//! grouping, at random draws of `r₂`, the challenges and every other public
//! input. `pcs-verify`'s `tests/contract.rs` holds the synthetic cases and
//! the check both run.

#[path = "../../pcs-verify/tests/common/mod.rs"]
mod common;

use common::{check_schedule, Rng};
use constants::family;
use constraints::family_circuit;
use pcs_verify::relation::Layout;
use pcs_verify::{Grouping, Schedule, Shape};
use verifier_core::opening_shape;

const GROUPINGS: [Grouping; 2] = [Grouping::Shard, Grouping::Commitment];

/// The most shards an opening batch holds (`docs/spec/proof.md` §5.1).
const MAX_BATCH_SHARDS: usize = verifier_core::MAX_BATCH_SHARDS as usize;

/// Every registered family at every menu height it has a circuit for: the
/// family, the height's variables, and the shape of its shards.
fn menu() -> Vec<(u32, u32, Shape)> {
    let mut out = Vec::new();
    for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
        for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
            if let Some(c) = family_circuit(f, vars) {
                out.push((f, vars, opening_shape(&c.artifact)));
            }
        }
    }
    out
}

fn shape_of(f: u32, vars: u32) -> Shape {
    opening_shape(&family_circuit(f, vars).expect("a menu shape").artifact)
}

/// Every fold of `batch`'s schedule under either grouping, `draws` draws a
/// fold.
fn check(batch: &[Shape], draws: u64, seed: u64) {
    for (i, g) in GROUPINGS.into_iter().enumerate() {
        let s = Schedule::new(batch, g).expect("the menu plans");
        check_schedule(&s, draws, seed + i as u64);
    }
}

/// Every menu shape opened alone.
#[test]
fn every_menu_shape_alone_contracts_as_it_walks() {
    for (i, (_, _, shape)) in menu().iter().enumerate() {
        check(std::slice::from_ref(shape), 1, 10 * i as u64);
    }
}

/// The reference block's 43 shards (the measured Amazon run of 2026-11-22),
/// one batch.
#[test]
fn the_reference_block_contracts_as_it_walks() {
    use family as x;
    let block = [
        (x::ADD_SUB_LUI_AUIPC, 22, 1),
        (x::JUMP_BRANCH_SLT, 20, 1),
        (x::BITWISE, 20, 1),
        (x::MUL_DIV, 20, 1),
        (x::MEM_WORD, 20, 2),
        (x::MEM_SUBWORD, 20, 1),
        (x::INIT_TEARDOWN, 16, 1),
        (x::ZERO_WINDOWS, 16, 6),
        (x::PUBLIC_INPUT, 12, 1),
        (x::PUBLIC_OUTPUT, 12, 1),
        (x::ADVICE_WINDOWS, 16, 6),
        (x::POSEIDON2, 16, 1),
        (x::POSEIDON2_ROUNDS, 16, 9),
        (x::FALCON, 16, 1),
        (x::FALCON_SPLIT, 16, 1),
        (x::FALCON_PRODUCT, 16, 1),
        (x::FALCON_SAMPLE, 16, 1),
        (x::FALCON_DECODE, 16, 4),
        (x::MPT, 16, 1),
        (x::MPT_NODES, 16, 1),
        (x::MPT_ROUNDS, 16, 1),
    ];
    let shapes: Vec<Shape> = block
        .iter()
        .flat_map(|&(f, vars, count)| vec![shape_of(f, vars); count])
        .collect();
    assert_eq!(shapes.len(), 43);
    check(&shapes, 2, 7000);
}

/// Batches of the menu's shapes up to `2^16`, drawn at random: every size
/// from 1 to 64, groups of every root level side by side, runs starting at
/// every offset, then 128 and the ceiling, `MAX_BATCH_SHARDS`. Every size up
/// to the ceiling would walk about thirty times as much.
#[test]
fn mixed_batches_of_one_to_the_ceiling_contract_as_they_walk() {
    let menu = menu();
    let small: Vec<&Shape> = menu
        .iter()
        .filter(|(_, vars, _)| *vars <= 16)
        .map(|(.., s)| s)
        .collect();
    let mut rng = Rng(8000);
    for n in (1..=64).chain([128, MAX_BATCH_SHARDS]) {
        let batch: Vec<Shape> = (0..n)
            .map(|_| small[rng.u64() as usize % small.len()].clone())
            .collect();
        check(&batch, 1, 8000 + 10 * n as u64);
    }
}

/// The largest batches of `n` shards: the menu's `n` largest shapes, one
/// shard each, and `n` shards of its largest.
fn largest_batches(n: usize) -> [Vec<Shape>; 2] {
    let entries = |s: &Shape| s.columns.iter().sum::<usize>() << s.num_vars;
    let mut by_size: Vec<Shape> = menu().into_iter().map(|(.., s)| s).collect();
    by_size.sort_by_key(|s| (std::cmp::Reverse(entries(s)), s.clone()));
    by_size.dedup();
    let largest: Vec<Shape> = by_size.iter().take(n).cloned().collect();
    let one = vec![by_size[0].clone(); n];
    [largest, one]
}

/// Every fold of each of `batches`, its root successor printed.
fn check_largest(batches: &[Vec<Shape>], seed: u64) {
    for (i, batch) in batches.iter().enumerate() {
        let s = Schedule::new(batch, Grouping::Shard).expect("the menu plans");
        let root = Layout::new(&s.parts(0));
        println!("root successor {} of class {}", root.len, root.class());
        check(batch, 1, seed + 10 * i as u64);
    }
}

/// The largest batches of 64 shards, the ceiling until 2026-11-30: the
/// menu's 64 largest shapes, and 64 shards of its largest, a root successor
/// of 6.5·10^9 entries. The same at the ceiling is ignored below.
#[test]
fn the_largest_batches_contract_as_they_walk() {
    check_largest(&largest_batches(64), 9000);
}

/// The largest batches the verifier admits: `MAX_BATCH_SHARDS` shards of the
/// menu's largest shapes, and of its largest, a root successor of
/// 2.6·10^10 entries under `Grouping::Shard` and 3.7·10^10 under
/// `Grouping::Commitment` (the prover's budget cuts it where its machine is
/// smaller).
#[test]
#[ignore = "walks about 6·10^10 root-successor entries, four times the batches of 64"]
fn the_largest_batches_at_the_ceiling_contract_as_they_walk() {
    check_largest(&largest_batches(MAX_BATCH_SHARDS), 9100);
}
