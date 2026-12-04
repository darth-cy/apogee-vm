//! **The derived sizes hold over real batches** (`docs/spec/orchestration.md`
//! §7.1, "Measurement confirms, never sets"): real openings of small random
//! batches — random kinds, orders and lengths up to `K` — each hold less than
//! the derived opening proof bound, and the prover's opening allowance of
//! each is at most the derived allowance; and a deployment at the standard
//! heights derives its `P`, `O_K` and `R_L`.

#[path = "../../pcs/tests/common/mod.rs"]
mod common;

use std::mem::size_of;

use pcs::params::GROUPING;
use pcs::proof::{Fold, Proof, Response, Terminal};
use tree::derive::{derive_batch, opening_bounds};
use tree::{Measured, Sizes};
use verifier_core::Kind;

fn vec<T>(v: &Vec<T>) -> u64 {
    (v.capacity() * size_of::<T>()) as u64
}

fn nested<T>(v: &Vec<Vec<T>>) -> u64 {
    vec(v) + v.iter().map(vec).sum::<u64>()
}

fn fold(f: &Fold) -> u64 {
    f.tensor.as_ref().map_or(0, |t| nested(&t.rounds))
        + nested(&f.opening)
        + nested(&f.successor)
        + vec(&f.range)
        + f.range
            .iter()
            .map(|s| nested(&s.rounds) + vec(&s.claims))
            .sum::<u64>()
        + nested(&f.fused)
        + nested(&f.setup.rounds)
}

fn terminal(t: &Terminal) -> u64 {
    let response = match &t.response {
        Response::Rice(bytes) => vec(bytes),
        Response::Lanes(lanes) => vec(lanes),
    };
    nested(&t.tensor.rounds)
        + nested(&t.partials)
        + response
        + nested(&t.quotients)
        + nested(&t.setup.rounds)
        + nested(&t.merge.rounds)
}

/// What a real opening proof holds at its buffers' capacities: what
/// `BatchReady::bytes` counts of it.
fn held(p: &Proof) -> u64 {
    vec(&p.folds) + p.folds.iter().map(fold).sum::<u64>() + terminal(&p.terminal)
}

fn kind(n: u32, groups: &[usize]) -> Kind {
    let mut columns = [0; 3];
    columns[..groups.len()].copy_from_slice(groups);
    Kind {
        num_vars: n,
        columns,
    }
}

#[test]
fn the_derived_opening_bounds_hold_over_real_small_batches() {
    let menu: [(u32, &[usize]); 3] = [(12, &[4, 2]), (13, &[3]), (12, &[1, 1, 1])];
    let kinds: Vec<Kind> = menu.iter().map(|&(n, g)| kind(n, g)).collect();
    let k = 4;
    let bounds = opening_bounds(&kinds, k).unwrap();
    assert!(bounds.proof > 0 && bounds.allowance > 0);
    let mut rng = test_support::Rng::new(41);
    for seed in 0..6u64 {
        let len = 1 + (rng.next_u64() % k as u64) as usize;
        let batch: Vec<(u32, &[usize])> = (0..len)
            .map(|_| menu[(rng.next_u64() % menu.len() as u64) as usize])
            .collect();
        let b = common::batch(seed, &batch, &[]);
        let proof = common::open(&b, GROUPING);
        let actual = held(&proof);
        assert!(
            actual <= bounds.proof,
            "batch {batch:?}: its opening holds {actual} bytes, past the derived {}",
            bounds.proof
        );
        let batch_kinds: Vec<Kind> = batch.iter().map(|&(n, g)| kind(n, g)).collect();
        let allowance = prover::opening_allowance(&batch_kinds);
        assert!(
            allowance <= bounds.allowance,
            "batch {batch:?}: its allowance {allowance}, past the derived {}",
            bounds.allowance
        );
    }
}

/// **A deployment at the standard heights derives its sizes**: `P` at least
/// `K` of its largest shard, `O_K` at least the opening allowance of `K` of
/// each supported kind alone, and `R_L(s)` at least `P`, growing with `s`.
#[test]
fn the_standard_deployment_derives_its_sizes() {
    let pairs = recursion::classes::standard_pairs();
    let k = 8;
    let d = derive_batch(&pairs, k).unwrap();
    assert!(d.p >= k as u64 * d.shard);
    assert!(d.o_k >= d.opening.allowance);
    for &(f, h) in &pairs {
        let kind = recursion::classes::kind_of(f, h).unwrap();
        let alone = prover::opening_allowance(&vec![kind; k as usize]);
        assert!(alone <= d.opening.allowance, "{k} shards of ({f}, {h})");
    }
    let measured = Measured {
        threads: 8,
        w1: 1,
        w: 1,
        h: 1,
        e: 1,
        d: 1,
        leaf_extra: 0,
        r_j: vec![1],
    };
    let sizes = Sizes::derive(&pairs, k, recursion::class::Class::N22, &measured).unwrap();
    assert_eq!(sizes.p, d.p);
    assert_eq!(sizes.o_k, d.o_k);
    assert!(sizes.r_l[0] >= sizes.p);
    assert!(sizes.r_l.windows(2).all(|w| w[0] <= w[1]));
    println!(
        "K = {k}: P = {} MiB, O_K = {} MiB, R_L(1) = {} MiB, mu {:?}",
        d.p >> 20,
        d.o_k >> 20,
        sizes.r_l[0] >> 20,
        d.opening.mu
    );
}
