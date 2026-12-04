//! **The release test's openings** (`docs/spec/orchestration.md` §7.4,
//! beside its workloads): `#[ignore]`d for the dev box. At the frozen
//! deployment's `K` over the standard pairs, real openings of random mixes,
//! of the costliest kind repeated, of the orders that push the alignment
//! furthest, and of every length a block's last batch can have, each its
//! peak live heap — the held parts it opens beside, its working memory and
//! its proof — below the derived `O_K`, and its proof's bytes below `P`.
//! The derivation is fixed (§7.1); a value above its bound fails the test.
//!
//! `K` is the frozen record's: the `k` line of the file `APOGEE_RELEASE`
//! names, the host's half's input (`crates/host/tests/release.rs`).

#[path = "../../pcs/tests/common/mod.rs"]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::mem::size_of;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use pcs::params::GROUPING;
use pcs::proof::{Fold, Proof, Response, Terminal};
use recursion::classes::{kind_of, standard_pairs};
use tree::{Measured, Sizes, LEAF_CLASS};
use verifier_core::Kind;

/// The process's live heap and its peak, every allocation counted.
struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grew(by: usize) {
    let now = LIVE.fetch_add(by, Relaxed) + by;
    PEAK.fetch_max(now, Relaxed);
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        if !p.is_null() {
            grew(layout.size());
        }
        p
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(layout) };
        if !p.is_null() {
            grew(layout.size());
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) };
        LIVE.fetch_sub(layout.size(), Relaxed);
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new: usize) -> *mut u8 {
        let p = unsafe { System.realloc(ptr, layout, new) };
        if !p.is_null() {
            match new >= layout.size() {
                true => grew(new - layout.size()),
                false => {
                    LIVE.fetch_sub(layout.size() - new, Relaxed);
                }
            }
        }
        p
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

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

/// An opening proof's bytes at its buffers' capacities, as
/// `BatchReady::bytes` counts them.
fn held(p: &Proof) -> u64 {
    vec(&p.folds) + p.folds.iter().map(fold).sum::<u64>() + terminal(&p.terminal)
}

/// The frozen record's `K`: the `k = …` line of the file `APOGEE_RELEASE`
/// names.
fn frozen_k() -> usize {
    let path = std::env::var("APOGEE_RELEASE")
        .expect("APOGEE_RELEASE names the frozen deployment's inputs (docs/tools.md §10)");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    text.lines()
        .map(|l| l.split('#').next().unwrap_or("").trim())
        .find_map(|l| {
            let (name, value) = l.split_once('=')?;
            (name.trim() == "k").then(|| value.trim().parse().expect("k is a number"))
        })
        .unwrap_or_else(|| panic!("{path} names k"))
}

/// `batch` opened for real: its peak live heap and its proof's bytes.
fn opened(seed: u64, batch: &[Kind]) -> (u64, u64) {
    let shapes: Vec<(u32, Vec<usize>)> = batch
        .iter()
        .map(|k| {
            let s = k.shape();
            (s.num_vars, s.columns)
        })
        .collect();
    let refs: Vec<(u32, &[usize])> = shapes.iter().map(|(n, c)| (*n, c.as_slice())).collect();
    PEAK.store(LIVE.load(Relaxed), Relaxed);
    let b = common::batch(seed, &refs, &[]);
    let proof = common::open(&b, GROUPING);
    let peak = PEAK.load(Relaxed) as u64;
    (peak, held(&proof))
}

#[test]
#[ignore = "opens batches of up to K shards at the standard heights: the dev server, --release --test-threads=1"]
fn the_frozen_deployment_s_openings_hold_o_k_and_p() {
    let k = frozen_k();
    let pairs = standard_pairs();
    // O_K and P are derived from the format alone; the measured parts are
    // placeholders, no bound here reading them.
    let measured = Measured {
        threads: rayon::current_num_threads(),
        w1: 1,
        w: 1,
        h: 1,
        e: 1,
        d: 1,
        leaf_extra: 0,
        r_j: vec![1],
    };
    let sizes = Sizes::derive(&pairs, k as u32, LEAF_CLASS, &measured)
        .unwrap_or_else(|e| panic!("the sizes: {e}"));
    let kinds: Vec<Kind> = pairs
        .iter()
        .map(|&(f, h)| kind_of(f, h).expect("a supported pair has a kind"))
        .collect();
    let costliest = *kinds
        .iter()
        .max_by_key(|kd| prover::opening_allowance(&vec![**kd; k]))
        .expect("a kind");
    let by_size = {
        let mut v = kinds.clone();
        v.sort_by_key(|kd| kd.width() << kd.num_vars);
        v
    };

    let mut batches: Vec<(String, Vec<Kind>)> = Vec::new();
    // Random mixes: random kinds, orders and lengths up to K.
    let mut rng = test_support::Rng::new(7);
    for i in 0..8 {
        let len = 1 + (rng.next_u64() % k as u64) as usize;
        let batch = (0..len)
            .map(|_| kinds[(rng.next_u64() % kinds.len() as u64) as usize])
            .collect();
        batches.push((format!("random {i}"), batch));
    }
    // The costliest kind repeated, at every length a block's last batch can
    // have, K among them.
    for len in 1..=k {
        batches.push((format!("costliest ×{len}"), vec![costliest; len]));
    }
    // Orders that push the alignment furthest: by size up, down, and the
    // largest and smallest alternating, each K long.
    let cycle = |order: &[Kind]| -> Vec<Kind> { (0..k).map(|i| order[i % order.len()]).collect() };
    let up = by_size.clone();
    let down: Vec<Kind> = by_size.iter().rev().copied().collect();
    let alternating: Vec<Kind> = (0..by_size.len())
        .map(|i| match i % 2 {
            0 => by_size[by_size.len() - 1 - i / 2],
            _ => by_size[i / 2],
        })
        .collect();
    batches.push(("sizes up".into(), cycle(&up)));
    batches.push(("sizes down".into(), cycle(&down)));
    batches.push(("sizes alternating".into(), cycle(&alternating)));

    for (seed, (name, batch)) in batches.iter().enumerate() {
        let (peak, proof) = opened(seed as u64, batch);
        eprintln!(
            "{name} ({} shards): peak {peak} of O_K {}, proof {proof} of P {}",
            batch.len(),
            sizes.o_k,
            sizes.p
        );
        assert!(
            peak <= sizes.o_k,
            "{name}: the opening's peak {peak} passes O_K {}",
            sizes.o_k
        );
        assert!(
            proof <= sizes.p,
            "{name}: its proof {proof} passes P {}",
            sizes.p
        );
    }
}
