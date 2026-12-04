//! **The release test** (`docs/spec/orchestration.md` §7.4): `#[ignore]`d
//! for the dev box, its openings' half in `crates/tree/tests/release.rs`.
//!
//! It freezes one deployment first — the standard pairs, `K`, `F` (the most
//! the join holds unless the inputs name one), both classes and their
//! identities, the sizes and the server's parameters, which pass the startup
//! check — and writes its record, `frozen.txt` and `frozen.admitted`, before
//! any guest is chosen: the inputs are the dev box's measurements (§7.1) and
//! parameters, a file `APOGEE_RELEASE` names, one `name = value` a line —
//! `k`, `threads`, `w1`, `w`, `h`, `e`, `d`, `leaf_extra`, `r_j` (a comma
//! list), `b`, `s`, `n_l`, `s_l`, `q`, `n_j`, `s_j`, `reserve`, and
//! optionally `f` and `out`, the record's directory. Nothing below enters it.
//!
//! Then its workloads, each held first to what it is for by pass 1 alone
//! (`prover::witness_block_streaming`): different family sets, changed
//! counts, a family idle on one input and not on a later one, and a long
//! block of at least four batches beside a block of one. Each is proved by
//! `host::prove_final`, through `verify_final` under the frozen admitted list
//! and through the `verifier` CLI, while a sampler holds the process's
//! resident memory in each stage to that stage's side of the startup check
//! (`tree::stage_needs`); every handoff is held to `P` by the queue, which
//! refuses one past it. Last, leaves of the long block's batches, proved one
//! at a time, each its peak live heap with its batch below `R_L(s_L)`; the
//! block's key, loaded before, lies outside the measure, and `R_L` counts the
//! largest guest key beside it.

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use emulator::GuestIo;
use prover::{BatchReady, Handover, ProverError, ProverSetup};
use tree::{
    check_fan_in, stage_needs, tables, Deployment, FinalProof, Job, Measured, Server, ServerParams,
    Sizes, LEAF_CLASS,
};
use verifier::proof_archive::write_admitted;

// -- the live heap ---------------------------------------------------------------------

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

// -- the frozen deployment -------------------------------------------------------------

/// A block's cycles at the most: far past any workload here.
const MAX_CYCLES: u64 = 1 << 40;

/// The dev box's inputs: the file `APOGEE_RELEASE` names, `name = value` a
/// line, `#` a comment.
fn inputs() -> BTreeMap<String, String> {
    let path = std::env::var("APOGEE_RELEASE")
        .expect("APOGEE_RELEASE names the frozen deployment's inputs (docs/tools.md §10)");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    text.lines()
        .map(|l| l.split('#').next().unwrap_or("").trim())
        .filter_map(|l| l.split_once('='))
        .map(|(name, value)| (name.trim().to_string(), value.trim().to_string()))
        .collect()
}

fn number(m: &BTreeMap<String, String>, name: &str) -> u64 {
    m.get(name)
        .unwrap_or_else(|| panic!("APOGEE_RELEASE names {name}"))
        .parse()
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn numbers(m: &BTreeMap<String, String>, name: &str) -> Vec<u64> {
    m.get(name)
        .unwrap_or_else(|| panic!("APOGEE_RELEASE names {name}"))
        .split(',')
        .map(|v| v.trim().parse().unwrap_or_else(|e| panic!("{name}: {e}")))
        .collect()
}

/// What §7.4 freezes, before any guest: the server over the deployment, its
/// sizes and parameters, each stage's side of the startup check, and where
/// the record and the proofs go.
struct Frozen {
    server: Server,
    k: u32,
    sizes: Sizes,
    params: ServerParams,
    needs: [u64; 2],
    out: PathBuf,
}

fn freeze() -> Frozen {
    let m = inputs();
    let out = m.get("out").map_or_else(
        || std::env::temp_dir().join("apogee-release"),
        PathBuf::from,
    );
    std::fs::create_dir_all(&out).expect("the record's directory");
    let pairs = recursion::classes::standard_pairs();
    let k = number(&m, "k") as u32;
    let (_, join) = tables(&pairs, k).unwrap_or_else(|e| panic!("the tables: {e}"));
    let most = check_fan_in(&join, 2).unwrap_or_else(|e| panic!("the join: {e}"));
    let f = m
        .get("f")
        .map_or(most as u32, |v| v.parse().expect("f is a number"));
    let measured = Measured {
        threads: number(&m, "threads") as usize,
        w1: number(&m, "w1"),
        w: number(&m, "w"),
        h: number(&m, "h"),
        e: number(&m, "e"),
        d: number(&m, "d"),
        leaf_extra: number(&m, "leaf_extra"),
        r_j: numbers(&m, "r_j"),
    };
    let sizes = Sizes::derive(&pairs, k, LEAF_CLASS, &measured)
        .unwrap_or_else(|e| panic!("the sizes: {e}"));
    let params = ServerParams {
        b: number(&m, "b") as usize,
        s: number(&m, "s") as usize,
        n_l: number(&m, "n_l") as usize,
        s_l: number(&m, "s_l") as usize,
        q: number(&m, "q"),
        n_j: number(&m, "n_j") as usize,
        s_j: number(&m, "s_j") as usize,
        reserve: number(&m, "reserve"),
    };
    let needs = stage_needs(&sizes, k, &params)
        .map(|need| need.expect("both stages measured at the parameters' s"));
    let deployment = Deployment::new(&pairs, k, f, sizes.clone())
        .unwrap_or_else(|e| panic!("the deployment: {e}"));
    let admitted = deployment.admitted();
    let record = format!(
        "K = {k}\nF = {f}, the join holding {most}\nadmitted = {admitted:?}\n\
         stage needs = {needs:?}\n{sizes:#?}\n{params:#?}\n"
    );
    std::fs::write(out.join("frozen.txt"), record).expect("the frozen record");
    write_admitted(&out.join("frozen.admitted"), &admitted).expect("the admitted list");
    let server = Server::start(deployment, params.clone())
        .unwrap_or_else(|e| panic!("the startup check: {e}"));
    Frozen {
        server,
        k,
        sizes,
        params,
        needs,
        out,
    }
}

// -- the guests, chosen after the freeze -------------------------------------------------

fn io(input: &[u8]) -> GuestIo {
    GuestIo {
        input: input.to_vec(),
        advice: Vec::new(),
    }
}

/// `guests/fib` over `n` steps.
fn fib(n: u32) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

/// `guests/amm`: a pool of a million million of each asset, and `swaps`
/// swaps of x for y, no limit.
fn amm(swaps: u32) -> Vec<u8> {
    let mut input = Vec::new();
    for x in [1_000_000_000_000u128; 3] {
        input.extend(x.to_le_bytes());
    }
    input.extend(30u32.to_le_bytes());
    input.extend(swaps.to_le_bytes());
    for _ in 0..swaps {
        input.extend(0u32.to_le_bytes());
        input.extend(1_000_000u128.to_le_bytes());
        input.extend(0u128.to_le_bytes());
    }
    input
}

/// A block of the workload: its guest's setup and its input.
struct Block {
    guest: &'static str,
    setup: Arc<ProverSetup>,
    input: Vec<u8>,
}

/// Each family's positions in `block`'s statement, from pass 1 alone.
fn counts(block: &Block) -> BTreeMap<u32, usize> {
    let w = prover::witness_block_streaming(&block.setup, &io(&block.input), 2, MAX_CYCLES, |_| {
        Ok::<(), ()>(())
    })
    .unwrap_or_else(|_| panic!("{}: pass 1", block.guest));
    let mut c = BTreeMap::new();
    for &f in &w.statement.order {
        *c.entry(f).or_default() += 1;
    }
    c
}

// -- running a workload ------------------------------------------------------------------

/// The process's resident memory, `/proc/self/status`'s `VmRSS`: the dev
/// box is Linux.
fn rss() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status")
        .expect("/proc/self/status: the release test samples a Linux dev box");
    let kb: u64 = status
        .lines()
        .find_map(|l| l.strip_prefix("VmRSS:"))
        .and_then(|v| v.split_whitespace().next())
        .and_then(|v| v.parse().ok())
        .expect("VmRSS in kB");
    kb * 1024
}

/// Resident memory sampled every 10 ms until stopped.
struct Sampler {
    stop: Arc<AtomicBool>,
    samples: Arc<Mutex<Vec<(Instant, u64)>>>,
    thread: thread::JoinHandle<()>,
}

impl Sampler {
    fn start() -> Sampler {
        let stop = Arc::new(AtomicBool::new(false));
        let samples = Arc::new(Mutex::new(Vec::new()));
        let (s, v) = (Arc::clone(&stop), Arc::clone(&samples));
        let thread = thread::spawn(move || {
            while !s.load(Relaxed) {
                v.lock().unwrap().push((Instant::now(), rss()));
                thread::sleep(Duration::from_millis(10));
            }
        });
        Sampler {
            stop,
            samples,
            thread,
        }
    }

    fn stop(self) -> Vec<(Instant, u64)> {
        self.stop.store(true, Relaxed);
        self.thread.join().expect("the sampler");
        Arc::try_unwrap(self.samples)
            .expect("the sampler's samples")
            .into_inner()
            .unwrap()
    }
}

/// The peak of `samples` within `[from, to]`, 0 where none falls there.
fn peak(samples: &[(Instant, u64)], from: Instant, to: Instant) -> u64 {
    samples
        .iter()
        .filter(|(t, _)| (from..=to).contains(t))
        .map(|&(_, r)| r)
        .max()
        .unwrap_or(0)
}

/// Stage 1, from the run's start to its last block's or leaf's end; stage
/// 2, from its first join's or `Final`'s start to its end.
fn stages(proof: &FinalProof) -> [(Instant, Instant); 2] {
    let at = |ns: u64| proof.begun + Duration::from_nanos(ns);
    let one = |j: &Job| matches!(j, Job::Block(_) | Job::Leaf { .. });
    let end1 = proof
        .report
        .iter()
        .filter(|r| one(&r.job))
        .map(|r| r.end_ns)
        .max()
        .expect("a block");
    let (start2, end2) = proof
        .report
        .iter()
        .filter(|r| !one(&r.job))
        .fold((u64::MAX, 0), |(s, e), r| {
            (s.min(r.start_ns), e.max(r.end_ns))
        });
    [(proof.begun, at(end1)), (at(start2), at(end2))]
}

/// The `verifier` CLI beside this test's binary: `cargo build --release -p
/// verifier` builds it first (docs/tools.md §10).
fn verifier_cli() -> PathBuf {
    let exe = std::env::current_exe().expect("the test's path");
    let dir = exe
        .parent()
        .and_then(Path::parent)
        .expect("target/<profile>/deps");
    let cli = dir.join("verifier");
    assert!(
        cli.exists(),
        "{}: build it first, cargo build --release -p verifier",
        cli.display()
    );
    cli
}

/// `blocks` proved as one workload under `frozen`: verified by `verify_final`
/// under the frozen admitted list and by the CLI, each stage's resident peak
/// within its side of the startup check.
fn prove(frozen: &Frozen, name: &str, blocks: &[Block]) {
    let admitted = frozen.server.deployment().admitted();
    let setups: Vec<&ProverSetup> = blocks.iter().map(|b| b.setup.as_ref()).collect();
    let ios: Vec<GuestIo> = blocks.iter().map(|b| io(&b.input)).collect();
    let sampler = Sampler::start();
    let proof = host::prove_final(&frozen.server, &setups, &ios)
        .unwrap_or_else(|e| panic!("{name}: the final proof: {e}"));
    let samples = sampler.stop();
    let count = proof
        .verify(&admitted)
        .unwrap_or_else(|e| panic!("{name}: verify_final: {e:?}"));
    assert_eq!(
        count as usize,
        blocks.len(),
        "{name}: the final proof's blocks"
    );

    let paths = proof
        .write(&frozen.out, name)
        .unwrap_or_else(|e| panic!("{name}: the archive: {e}"));
    let run = Command::new(verifier_cli())
        .arg("final")
        .arg(frozen.out.join("frozen.admitted"))
        .arg(&frozen.out)
        .arg(name)
        .output()
        .expect("the verifier CLI runs");
    assert!(
        run.status.success(),
        "{name}: the CLI refuses {paths:?}: {}",
        String::from_utf8_lossy(&run.stderr)
    );

    for (i, (from, to)) in stages(&proof).into_iter().enumerate() {
        let top = peak(&samples, from, to);
        eprintln!(
            "{name}: stage {}'s resident peak {top} of its {}",
            i + 1,
            frozen.needs[i]
        );
        assert!(
            top <= frozen.needs[i],
            "{name}: stage {}'s resident peak {top} passes its side of the startup check, {}",
            i + 1,
            frozen.needs[i]
        );
    }
    for r in &proof.report {
        eprintln!("{name}: {r:?}");
    }
}

/// The hook that keeps every batch it is handed.
struct Keep(Vec<BatchReady>);

impl Handover for Keep {
    fn handover(&mut self, batch: BatchReady) -> Result<(), ProverError> {
        self.0.push(batch);
        Ok(())
    }
}

#[test]
#[ignore = "freezes the standard deployment and proves its workloads end to end: the dev server, --release --test-threads=1, APOGEE_RELEASE set"]
fn the_frozen_deployment_proves_what_it_was_not_shaped_by() {
    let frozen = freeze();
    let k = frozen.k as usize;
    let params = frozen.server.deployment().params();
    let mut setups: BTreeMap<&'static str, Arc<ProverSetup>> = BTreeMap::new();
    let mut block = |guest: &'static str, input: Vec<u8>| -> Block {
        let setup = setups
            .entry(guest)
            .or_insert_with(|| {
                let elf = test_support::guest_elf(guest);
                Arc::new(host::setup(&elf, &params).unwrap_or_else(|e| panic!("{guest}: {e}")))
            })
            .clone();
        Block {
            guest,
            setup,
            input,
        }
    };

    // Different family sets: guests whose configs are different subsets.
    let sets = vec![
        block("addsub", Vec::new()),
        block("mem", Vec::new()),
        block("shards", Vec::new()),
        block("amm", amm(4)),
    ];
    let distinct: BTreeSet<Vec<u32>> = sets
        .iter()
        .map(|b| {
            b.setup
                .program
                .config
                .families
                .iter()
                .map(|&(f, _)| f)
                .collect()
        })
        .collect();
    assert!(distinct.len() >= 3, "the family sets differ: {distinct:?}");
    prove(&frozen, "family-sets", &sets);

    // Changed counts: one guest over inputs that move its shard counts.
    let changed = vec![block("fib", fib(1_000)), block("fib", fib(3_000_000))];
    assert_ne!(
        counts(&changed[0]),
        counts(&changed[1]),
        "fib's counts move"
    );
    prove(&frozen, "changed-counts", &changed);

    // A family idle on an earlier input and not on a later one.
    let candidates = [
        (block("amm", amm(0)), block("amm", amm(64))),
        (block("fib", fib(0)), block("fib", fib(1_000_000))),
    ];
    let (earlier, later) = candidates
        .into_iter()
        .find(|(a, b)| {
            let (ca, cb) = (counts(a), counts(b));
            a.setup
                .program
                .config
                .families
                .iter()
                .any(|&(f, _)| !ca.contains_key(&f) && cb.contains_key(&f))
        })
        .expect("a guest with a family idle on one input and not on a later one");
    prove(&frozen, "idle-family", &[earlier, later]);

    // A long block of at least four batches beside a block of one.
    let mut n = 1u32 << 20;
    let long = loop {
        let b = block("fib", fib(n));
        let positions: usize = counts(&b).values().sum();
        if positions >= 4 * k {
            break b;
        }
        n = n.checked_mul(2).expect("a long block within u32 steps");
    };
    let short = block("addsub", Vec::new());
    assert!(
        counts(&short).values().sum::<usize>() <= k,
        "addsub is one batch"
    );
    let long_input = long.input.clone();
    let long_setup = Arc::clone(&long.setup);
    prove(&frozen, "long-and-short", &[long, short]);

    // Leaves of the long block's batches, one at a time, each within R_L.
    let nodes = tree::NodeSetup::new(frozen.server.deployment())
        .unwrap_or_else(|e| panic!("the node setups: {e:?}"));
    let mut keep = Keep(Vec::new());
    prover::prove_block_streaming(
        &long_setup,
        &io(&long_input),
        frozen.k,
        frozen.params.s,
        &mut keep,
        0,
    )
    .unwrap_or_else(|e| panic!("the long block: {e:?}"));
    let r_l = frozen
        .sizes
        .leaf(frozen.params.s_l)
        .expect("R_L at s_L, the startup check's");
    let last = keep.0.len() - 1;
    for i in [0, last / 2, last] {
        let item = &keep.0[i];
        let batch = recursion::node::run::LeafBatch::of_handoff(&long_setup.vk, item);
        let base = LIVE.load(Relaxed);
        PEAK.store(base, Relaxed);
        recursion::prove_leaf(
            &nodes.leaf,
            &nodes.admitted,
            &[recursion::node::run::Item::Batch(batch)],
            frozen.params.s_l,
        )
        .unwrap_or_else(|e| panic!("the leaf of batch {i}: {e:?}"));
        let took = (PEAK.load(Relaxed) - base) as u64 + item.bytes();
        eprintln!("the leaf of batch {i}: {took} of R_L(s_L) {r_l}");
        assert!(
            took <= r_l,
            "the leaf of batch {i} takes {took}, past R_L(s_L) {r_l}"
        );
    }
}
