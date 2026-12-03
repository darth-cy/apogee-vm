//! The tree proved (`docs/spec/orchestration.md` §2–§4), `#[ignore]`d for
//! the dev server. Stage E's checks (the recursion design's §10): a block in
//! four batches closed by one join over their leaves, and 64 blocks
//! aggregated to one final proof by `host::prove_final`. The pinned policy's
//! acceptance (§1.5, §4): the reference block under `Planning::REFERENCE`
//! on workers of 64 and 96 GiB at two concurrencies, one plan and one tree
//! on every one; and a worker too small, refused with `Capacity` before and
//! after pass 1, the job then finished on a larger one under its record.
//! Each a final proof that `verify_final` accepts with every block's claim,
//! in submission order. And a measurement (§4, "What a block's estimate
//! bounds"): the reference block cut a shard a batch, 43 batches, its
//! openings delayed so that its proved shards back up under its held cap,
//! its process's resident memory held to its promise.
//!
//! **The reference block** is `guests/amazon`'s measured run of 2026-11-22,
//! as `crates/recursion/tests/leaf.rs` proves it: the guest built at the
//! release profile, the run's input and advice from the directory
//! `APOGEE_REFERENCE_RUN` names, at the run's heights:
//!
//! ```text
//! APOGEE_REFERENCE_RUN=<the run's raw/> cargo test --release -p tree --test prove \
//!   -- --ignored --test-threads=1 --nocapture worker
//! ```
//!
//! and the measurement, on Linux, by `many_batches` in place of `worker`,
//! its openings delayed 30 s each unless `APOGEE_OPEN_DELAY_MS` says
//! otherwise.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::collections::HashMap;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use constants::family;
use emulator::GuestIo;
use program::ProgramParams;
use prover::ProverSetup;
use recursion::class::{class_of, Class};
use tree::{
    Closing, Deployment, FinalProof, Job, JobId, JobRecord, JobReport, Leaf, NodeSetup, Options,
    Planning, RecordError, Route, RoutedBatch, TreeError, Unit,
};
use verifier_core::{BlockClaim, Profile, ProgramIdentity, VerifyError};

const GIB: u64 = 1 << 30;

/// `setup`'s statement over `io` as a profile: every family of its config
/// at its count (`Profile::of`).
fn profile_of(setup: &ProverSetup, io: &GuestIo) -> Profile {
    let archive = common::archive_of(&setup.program, io);
    let counts = prover::statement_inputs(setup, &archive)
        .expect("the statement")
        .shard_counts;
    Profile::of(&setup.vk.config, &counts)
}

/// The claim a final proof lists for `io` under `setup`: its identity, and
/// the digest of the input and the journal its execution leaves.
fn claim_of(setup: &ProverSetup, io: &GuestIo) -> BlockClaim {
    let e = emulator::run(&setup.program.image, io).expect("the guest runs");
    assert_eq!(e.exit_code, 0);
    BlockClaim {
        identity: setup.vk.identity,
        io: transcript::io_digest(&e.io.input, &e.io.output),
    }
}

/// What every final proof here is held to: `verify_final` under
/// `admitted`, the deployment's list, accepts it with `claims`, and so it
/// does once written and read back. A caller's list is its own: one without
/// the top's identity refuses it (F1), and the deployment's in another
/// order too (F2), whatever list the prover ran under.
fn holds_the_final_proof(
    fin: &FinalProof,
    admitted: &[ProgramIdentity],
    claims: &[BlockClaim],
    stem: &str,
) {
    assert_eq!(fin.claims, claims, "every block's claim, in order");
    assert_eq!(fin.verify(admitted).as_deref(), Ok(claims), "verify_final");
    let others: Vec<ProgramIdentity> = admitted
        .iter()
        .copied()
        .filter(|&id| id != fin.vk.identity)
        .collect();
    assert!(
        matches!(fin.verify(&others), Err(VerifyError::Statement(_))),
        "a caller's list without the top's identity (F1)"
    );
    if admitted.len() > 1 {
        let reversed: Vec<ProgramIdentity> = admitted.iter().rev().copied().collect();
        assert!(
            matches!(fin.verify(&reversed), Err(VerifyError::Statement(_))),
            "the deployment's list in another order (F2)"
        );
    }
    let dir = std::env::temp_dir().join("apogee-tree-final");
    fin.write(&dir, stem).expect("written");
    let (vk, public, block, read) =
        verifier::proof_archive::read_final(&dir, stem).expect("read back");
    let accepted = verifier::verify_final(admitted, &vk, &block, &public, &read)
        .unwrap_or_else(|e| panic!("the archive is a final proof: {e}"));
    assert_eq!(accepted, claims);
}

/// What the report says, for the measurement (E8).
fn report(what: &str, fin: &FinalProof) {
    let count = |rank: u8| {
        let ended = |r: &&JobReport| r.job.rank() == rank && !r.requeued;
        fin.report.iter().filter(ended).count()
    };
    let top = fin
        .report
        .iter()
        .filter_map(|r| r.job.layer())
        .max()
        .unwrap_or(0);
    let wall = fin.report.iter().map(|r| r.end_ns).max().unwrap_or(0) as f64 / 1e9;
    println!(
        "{what}: {wall:.1} s; {} blocks, {} leaves, {} joins, top layer {top}",
        count(3),
        count(2),
        count(1)
    );
}

/// **A block in four batches closes** (the design's §10, stage E): the
/// add/sub statement in `N20` with its own profile on the menu, cut a shard
/// a batch (`ALONE` under the profile's shape) and proved by `tree::prove`
/// under the deployment's default, pinned planning at six: one block job, a
/// leaf a batch, each starting as its batch and the ones before it have
/// opened, and one join of the four, the level's end, which opens `ctx1`
/// before the first and closes the block after the last; its final proof
/// lists the block's claim.
#[test]
#[ignore = "proves the add/sub statement (3.9 GB), sets up N20's image and proves five N20 nodes, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_block_in_four_batches_closes() {
    let setup = common::setup();
    let io = common::empty_io();
    let deployment = Deployment::new(&[Class::N20], &[(profile_of(&setup, &io), Class::N20)])
        .unwrap_or_else(|e| panic!("{e}"));
    let nodes = NodeSetup::new(&deployment).unwrap_or_else(|e| panic!("{e}"));
    let options = Options {
        cut: Some(common::ALONE),
        ..Options::machine()
    };
    let fin = tree::prove(&nodes, &[(&setup, &io)], &nodes.record(), &options)
        .unwrap_or_else(|e| panic!("{e}"));
    report("a block in four batches", &fin);

    let jobs: Vec<&Job> = fin.report.iter().map(|r| &r.job).collect();
    let leaves: Vec<&Job> = jobs
        .iter()
        .copied()
        .filter(|j| matches!(j, Job::Leaf { .. }))
        .collect();
    assert_eq!(leaves.len(), 4, "a leaf a batch");
    assert!(leaves.iter().all(|j| matches!(
        j,
        Job::Leaf {
            class: Class::N20,
            leaf: Leaf::Batch(_)
        }
    )));
    let joins: Vec<&Job> = jobs
        .iter()
        .copied()
        .filter(|j| matches!(j, Job::Join { .. }))
        .collect();
    assert_eq!(joins.len(), 1, "one join");
    let Job::Join {
        class,
        layer,
        children,
        closes,
    } = joins[0]
    else {
        unreachable!()
    };
    assert_eq!((*class, *layer, children.len()), (Class::N20, 2, 4));
    assert_eq!(
        closes,
        &[Closing {
            block: 0,
            first: 0,
            last: 3
        }]
    );
    let claims = [claim_of(&setup, &io)];
    holds_the_final_proof(&fin, &deployment.admitted(), &claims, "four-batches");
}

/// **64 blocks aggregate** (the design's §10, stage E): `guests/public-io`
/// over 64 distinct advices, each block one batch under its profile, proved
/// by `host::prove_final` in a deployment of `N20`, their profiles' leaf
/// class, and `N22`, at this machine's options and the deployment's
/// default, pinned planning: a leaf a block, joins of six over consecutive
/// proofs. Its final proof lists the 64 claims in submission order.
#[test]
#[ignore = "proves guests/public-io 64 times (a 2^20 statement each), sets up N20's and N22's images and proves about 70 nodes: the dev server, hours, --test-threads=1"]
fn sixty_four_blocks_aggregate() {
    let setup = common::public_io_setup();
    let ios: Vec<GuestIo> = (0..64u8)
        .map(|i| {
            let advice: Vec<u8> = (0..64u8)
                .map(|j| j.wrapping_mul(37).wrapping_add(i))
                .collect();
            common::public_io_io(&advice)
        })
        .collect();
    let mut profiles: Vec<(Profile, Class)> = Vec::new();
    for io in &ios {
        let p = (profile_of(&setup, io), Class::N20);
        if !profiles.contains(&p) {
            profiles.push(p);
        }
    }
    let deployment =
        Deployment::new(&[Class::N20, Class::N22], &profiles).unwrap_or_else(|e| panic!("{e}"));
    let setups: Vec<&ProverSetup> = vec![&setup; ios.len()];
    let fin =
        host::prove_final(&setups, &ios, &deployment).unwrap_or_else(|e| panic!("64 blocks: {e}"));
    report("64 blocks", &fin);
    let claims: Vec<BlockClaim> = ios.iter().map(|io| claim_of(&setup, io)).collect();
    holds_the_final_proof(&fin, &deployment.admitted(), &claims, "sixty-four");
}

// ---------------------------------------------------------------------------
// The pinned policy, on the reference block
// ---------------------------------------------------------------------------

/// The reference heights, the measured run's (`h20`): every family at
/// `2^16`, the cycle-owning ones at `2^20` and `ADD_SUB_LUI_AUIPC` at its
/// default, `2^22`; derivation pins the public windows at `2^12`. As
/// `crates/recursion/tests/leaf.rs` has them.
fn reference_params() -> ProgramParams {
    let mut heights = [1u32 << 16; family::COUNT as usize];
    for (f, h) in heights.iter_mut().enumerate() {
        if family::CYCLE_OWNING[f] {
            *h = 1 << 20;
        }
    }
    let add = family::ADD_SUB_LUI_AUIPC as usize;
    heights[add] = family::DEFAULT_HEIGHTS[add];
    ProgramParams {
        heights,
        ..ProgramParams::defaults()
    }
}

/// `guests/<name>` built at the release profile, as the measured run built
/// it: `crates/recursion/tests/leaf.rs`'s command, into `target/guests`, the
/// environment's flags cleared. `test_support::guest_elf` builds the dev
/// profile, another statement.
fn release_elf(name: &str) -> Vec<u8> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let target = root.join("target/guests");
    let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    command
        .current_dir(root.join("guests").join(name))
        .args([
            "build",
            "--release",
            "--target",
            "riscv64imac-unknown-none-elf",
        ])
        .env("CARGO_TARGET_DIR", &target);
    for key in [
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_BUILD_RUSTFLAGS",
        "CARGO_BUILD_TARGET",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
    ] {
        command.env_remove(key);
    }
    let out = command
        .output()
        .unwrap_or_else(|e| panic!("running cargo for guests/{name}: {e}"));
    assert!(
        out.status.success(),
        "guests/{name} does not build at release:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let path = target
        .join("riscv64imac-unknown-none-elf/release")
        .join(name);
    std::fs::read(&path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
}

/// The reference block: its setup and I/O, the claim a final proof lists
/// for it, and its statement's shard counts, in config order.
struct ReferenceBlock {
    setup: ProverSetup,
    io: GuestIo,
    claim: BlockClaim,
    counts: Vec<u32>,
}

/// `guests/amazon` at release over the measured run's input and advice,
/// `amazon.input` and `amazon.advice` in the directory
/// `APOGEE_REFERENCE_RUN` names, at its heights, its journal the run's
/// `amazon.journal`.
fn reference_block() -> ReferenceBlock {
    let dir = std::env::var("APOGEE_REFERENCE_RUN")
        .expect("APOGEE_REFERENCE_RUN names the reference run's directory");
    let read = |what: &str| {
        let path = Path::new(&dir).join(format!("amazon.{what}"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let io = GuestIo {
        input: read("input"),
        advice: read("advice"),
    };
    let setup = host::setup(&release_elf("amazon"), &reference_params())
        .unwrap_or_else(|e| panic!("guests/amazon: {e}"));
    let e = emulator::run(&setup.program.image, &io).expect("the guest runs");
    assert_eq!(e.exit_code, 0);
    assert_eq!(e.io.output, read("journal"), "the measured run's journal");
    let claim = BlockClaim {
        identity: setup.vk.identity,
        io: transcript::io_digest(&e.io.input, &e.io.output),
    };
    let archive = common::archive_of(&setup.program, &io);
    let counts = prover::statement_inputs(&setup, &archive)
        .expect("the statement")
        .shard_counts;
    ReferenceBlock {
        setup,
        io,
        claim,
        counts,
    }
}

/// The reference deployment under `Planning::REFERENCE`, pinned at six, and
/// its nodes, each class's key set up once.
fn pinned_reference() -> (Deployment, NodeSetup) {
    let deployment = Deployment::reference()
        .unwrap_or_else(|e| panic!("{e}"))
        .with_planning(Planning::REFERENCE);
    let nodes = NodeSetup::new(&deployment).unwrap_or_else(|e| panic!("{e}"));
    (deployment, nodes)
}

/// A worker of `memory` GiB and `cores` cores, `k_max` shards in flight.
fn worker(memory: u64, cores: usize, k_max: usize) -> Options {
    Options {
        max_in_flight: k_max,
        memory: memory * GIB,
        cores,
        cut: None,
        shape: None,
    }
}

/// A node of a run as a pinned plan fixes it (`docs/spec/orchestration.md`
/// §6): the units it covers, its layer, whether it is a leaf, its class,
/// its children's spans in order, and the blocks it closes.
type Shaped = (
    (Unit, Unit),
    u32,
    bool,
    Class,
    Vec<(Unit, Unit)>,
    Vec<Closing>,
);

/// What no worker and no timing may change in a pinned run: each block's
/// plan, its batches' ranges, shapes and masks and their leaves' classes;
/// and every node, by the units it covers, read from the report, whose job
/// ids follow the timing.
fn shaped(fin: &FinalProof) -> (Vec<Vec<RoutedBatch>>, Vec<Shaped>) {
    let mut spans: HashMap<JobId, (Unit, Unit)> = HashMap::new();
    let mut nodes: Vec<Shaped> = Vec::new();
    // In the order the jobs started: a join's children before it.
    for r in &fin.report {
        let node: Shaped = match &r.job {
            Job::Leaf { class, leaf } => {
                let unit = |block: usize| Unit { block, batch: 0 };
                let span = match leaf {
                    Leaf::Batch(u) => (*u, *u),
                    Leaf::Blocks(bs) => (unit(bs[0]), unit(bs[bs.len() - 1])),
                };
                (span, 1, true, *class, Vec::new(), Vec::new())
            }
            Job::Join {
                class,
                layer,
                children,
                closes,
            } => {
                let under: Vec<(Unit, Unit)> = children.iter().map(|c| spans[c]).collect();
                let span = (under[0].0, under[under.len() - 1].1);
                (span, *layer, false, *class, under, closes.clone())
            }
            Job::Block(_) | Job::Final(_) => continue,
        };
        spans.insert(r.id, node.0);
        nodes.push(node);
    }
    nodes.sort_by_key(|n| (n.0, n.1));
    (fin.plans.clone(), nodes)
}

/// What the reference block's plan is under `Pinned`: its promise, the
/// estimate or the whole budget; pass 1's shards in flight; pass 2's; its
/// price there; and its held floor and cap.
type Admitted = (u64, usize, usize, u64, [u64; 2]);

/// What the model gives the reference block on a worker of `options` under
/// `Pinned` (`docs/spec/orchestration.md` §4, "Admission under `Pinned`"),
/// worked out here from the prover's model alone, its routes' one `route`.
/// Submitted at its window bound, the route's opening allowance
/// (`tree::opening_allowance`) and a full batch's held bound under its
/// shape, the held total of the route's counts, the reference statement's
/// every shard, it is priced at `k` at the window beside its cap, the
/// opening allowance and the cap: its floor, every shard held, since its one
/// batch closes at its last claim, in any claim order. That is the
/// statement's total, past which no cap is kept, so the room for the other
/// `k − 1` shards in flight adds nothing; one batch behind adds nothing, so
/// no slack.
fn admitted(block: &ReferenceBlock, options: &Options, route: &Route) -> Admitted {
    let setup = &block.setup;
    let bound = |k: usize| vec![k as u32; setup.vk.config.families.len()];
    let k_max = options.max_in_flight;
    let opening = tree::opening_allowance(&route.shape);
    let batch = setup.held_bytes(&route.counts);
    let estimate = setup.window_bytes(&bound(k_max), k_max) + opening + batch;
    let promise = estimate.min(prover::usable_memory(options.memory));
    let most = |fits: &dyn Fn(usize) -> bool| (1..=k_max).rev().find(|&k| fits(k));
    let first = most(&|k| setup.pass1_window_bytes(&bound(k), k) <= promise).expect("pass 1");
    let floor = setup.held_bytes(&block.counts);
    let price = |k: usize| setup.window_beside_held(&block.counts, k) + opening + floor;
    let second = most(&|k| price(k) <= promise).expect("pass 2");
    (promise, first, second, price(second), [floor, floor])
}

/// **The reference block's pinned plan is one on every worker**
/// (`docs/spec/orchestration.md` §1.5, §4, §6): the reference block in the
/// reference deployment under `Planning::REFERENCE`, proved by
/// `tree::prove` on workers of 96 and 64 GiB, at eight and at two shards in
/// flight, of 64, 8, 18 and 64 cores. Every run makes the same plan, one
/// batch over the whole statement under the reference shape, its leaf
/// `N20`'s, and the same tree; the block runs at the shards in flight, the
/// promise and the held floor and cap the model gives: promised the whole
/// budget at eight, its estimate past it, and the estimate, 54.72 GiB, at
/// two; pass 2 below eight on 64 GiB at eight (53.06 GiB at four, against
/// 65.96 GiB at eight on 96 GiB), its cap every shard held on each; and
/// each final proof verifies with the block's claim, its record the job's.
#[test]
#[ignore = "proves the reference block four times (5.4 million cycles, 43 shards), sets up N20's and N22's images and proves four N20 leaves, an N20 node about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1; needs APOGEE_REFERENCE_RUN"]
fn the_reference_blocks_pinned_plan_is_one_on_every_worker() {
    let block = reference_block();
    let (deployment, nodes) = pinned_reference();
    let record = deployment.record();
    assert_eq!(record.planning, Planning::REFERENCE);
    let shape = Profile::reference().shape().expect("the reference shape");
    let class = class_of(&shape) as u64;
    assert_eq!(class, 1 << 30, "a 2^30 class");
    let routes = nodes.routes(&block.setup.vk.config, |_| true);
    let [route] = routes.as_slice() else {
        panic!("one route: {routes:?}");
    };
    assert_eq!(route.shape, shape, "the reference shape");
    let blocks = [(&block.setup, &block.io)];
    let mut runs = Vec::new();
    for (memory, cores, k_max) in [(96, 64, 8), (96, 8, 2), (64, 18, 8), (64, 64, 2)] {
        let what = format!("{memory} GiB, {cores} cores, {k_max} in flight");
        let options = worker(memory, cores, k_max);
        let fin = tree::prove(&nodes, &blocks, &record, &options)
            .unwrap_or_else(|e| panic!("{what}: {e}"));
        report(&what, &fin);
        assert_eq!(fin.record, record, "{what}");
        let (promise, first, second, price, held) = admitted(&block, &options, route);
        let job = fin
            .report
            .iter()
            .find(|r| r.job == Job::Block(0))
            .expect("the block's job");
        assert!(!job.requeued, "{what}: not requeued");
        assert_eq!(job.memory, promise, "{what}: its promise");
        assert_eq!(
            job.in_flight,
            [first, second],
            "{what}: its shards in flight"
        );
        assert_eq!(job.planned, price, "{what}: its plan's price");
        assert_eq!(job.held, Some(held), "{what}: its floor and cap");
        if (memory, k_max) == (64, 8) {
            assert!(second < k_max, "{what}: pass 2 below k_max");
        }
        println!(
            "{what}: promised {:.2} GiB, pass 1 at {first}, pass 2 at {second}, {:.2} GiB",
            promise as f64 / GIB as f64,
            price as f64 / GIB as f64
        );
        holds_the_final_proof(&fin, &deployment.admitted(), &[block.claim], "pinned");
        runs.push((what, shaped(&fin)));
    }

    let (plans, tree) = &runs[0].1;
    let shards: u32 = block.counts.iter().sum();
    assert_eq!(plans.len(), 1, "one block");
    let [batch] = plans[0].as_slice() else {
        panic!("one batch: {:?}", plans[0]);
    };
    assert_eq!(batch.range, [0, shards], "the whole statement");
    let opened = batch.shape.as_ref().expect("under a shape");
    assert_eq!(opened.kinds, shape, "the reference shape");
    let marked = opened.mask.iter().filter(|&&m| m).count();
    assert_eq!(marked, shards as usize, "each shard at a position");
    assert_eq!(batch.class, Some(Class::N20));
    assert_eq!(tree.len(), 1, "one leaf, the top: {tree:?}");
    assert!(tree[0].2 && tree[0].3 == Class::N20, "{tree:?}");
    for (what, run) in &runs[1..] {
        assert_eq!(run, &runs[0].1, "{what}: the same plan and tree");
    }
}

/// **A worker too small refuses the job, and a larger one finishes it**
/// (`docs/spec/orchestration.md` §4, "Capacity and unsupported", "A need
/// above the promise", "The job's record"): the reference block under
/// `Planning::REFERENCE`. On 16 GiB, 14 usable, its opening allowance, 15.09
/// GiB, alone exceeds the budget: `Capacity` before pass 1, naming both. On
/// 32 GiB, 28 usable, the allowance fits and pass 1 runs, and its plan at
/// one shard in flight, the window beside its cap, the allowance and its
/// floor, every shard held, about 36.77 GiB, does not fit the whole budget
/// it was promised: `Capacity` after pass 1, naming that price and the
/// budget. Each is the block job's. The same record on 64 GiB finishes the
/// job, its final proof verified and its record the one the job began with;
/// and `host::prove_final_as` refuses a record of another admitted list
/// before it sets up a node.
#[test]
#[ignore = "runs the reference block's pass 1 (5.4 million cycles, 43 shards) and proves it once, sets up N20's and N22's images and proves an N20 leaf: the dev server, --test-threads=1; needs APOGEE_REFERENCE_RUN"]
fn a_worker_too_small_refuses_the_job_and_a_larger_one_finishes_it() {
    let block = reference_block();
    let (deployment, nodes) = pinned_reference();
    let record = deployment.record();
    let blocks = [(&block.setup, &block.io)];
    let shape = Profile::reference().shape().expect("the reference shape");
    let opening = tree::opening_allowance(&shape);
    let refusal = |memory: u64| match tree::prove(&nodes, &blocks, &record, &worker(memory, 18, 8))
    {
        Err(TreeError::Capacity {
            job,
            required,
            available,
        }) => (job, required, available),
        Err(e) => panic!("{memory} GiB: {e}"),
        Ok(_) => panic!("{memory} GiB: proved"),
    };
    let job = JobId(0);
    assert_eq!(refusal(16), (job, opening, 14 * GIB), "before pass 1");
    let (setup, counts) = (&block.setup, &block.counts);
    let at_one = opening + setup.held_bytes(counts) + setup.window_beside_held(counts, 1);
    assert_eq!(refusal(32), (job, at_one, 28 * GIB), "after pass 1");
    println!(
        "32 GiB: refused at {:.2} GiB for one shard in flight",
        at_one as f64 / GIB as f64
    );

    let fin = tree::prove(&nodes, &blocks, &record, &worker(64, 18, 8))
        .unwrap_or_else(|e| panic!("the retry on 64 GiB: {e}"));
    report("the retry on 64 GiB", &fin);
    assert_eq!(fin.record, record, "the record the job began with");
    holds_the_final_proof(&fin, &deployment.admitted(), &[block.claim], "pinned-retry");

    let other = JobRecord {
        admitted: Vec::new(),
        ..record.clone()
    };
    let refused = host::prove_final_as(
        &[&block.setup],
        std::slice::from_ref(&block.io),
        &deployment,
        &other,
    );
    let record = TreeError::Record(RecordError::Admitted);
    assert_eq!(refused.err(), Some(host::FinalError::Tree(record)));
}

/// The process's resident memory and its peak, `VmRSS` and `VmHWM` in
/// `/proc/self/status`, in bytes: Linux's; `None` elsewhere.
fn resident() -> Option<(u64, u64)> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let field = |name: &str| -> Option<u64> {
        let value = status.lines().find_map(|line| line.strip_prefix(name))?;
        let kib: u64 = value.trim().strip_suffix("kB")?.trim().parse().ok()?;
        Some(kib << 10)
    };
    Some((field("VmRSS:")?, field("VmHWM:")?))
}

/// Lowers the process's peak resident memory, `VmHWM`, to its resident
/// memory now, `5` written to `/proc/self/clear_refs` (Linux 4.0 and
/// later), so that the peak read after a run is the run's: whether it did.
fn reset_peak() -> bool {
    std::fs::write("/proc/self/clear_refs", "5").is_ok()
}

/// Sets its flag as it drops: the sampler's stop, even where the run
/// panics, so that the scope it runs in ends.
struct Stop<'a>(&'a AtomicBool);

impl Drop for Stop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
    }
}

/// `run`'s answer, and the process's resident memory sampled every 100 ms
/// while it ran, each `(when, bytes)`: none where the memory does not read
/// ([`resident`]). A sample is placed on `tree::prove`'s own clock by
/// `FinalProof::begun`, the instant its jobs' times count from.
fn sampled<T>(run: impl FnOnce() -> T) -> (T, Vec<(Instant, u64)>) {
    let stop = AtomicBool::new(false);
    std::thread::scope(|scope| {
        let sampler = scope.spawn(|| {
            let mut samples = Vec::new();
            while !stop.load(Ordering::Relaxed) {
                if let Some((rss, _)) = resident() {
                    samples.push((Instant::now(), rss));
                }
                std::thread::sleep(Duration::from_millis(100));
            }
            samples
        });
        let answer = {
            let _stop = Stop(&stop);
            run()
        };
        (answer, sampler.join().expect("the sampler"))
    })
}

/// The prover's delay before each opening of pass 2, in milliseconds
/// (`docs/spec/streaming.md` §2, "The opening delay"), read once a proof,
/// before pass 1: the measurement's way to proved shards backed up behind
/// an opening, as they are wherever openings lag.
const OPEN_DELAY: &str = "APOGEE_OPEN_DELAY_MS";

/// The delay the measurement runs at where the caller sets none: 30 s an
/// opening, past any of the reference block's shards' proofs.
const DEFAULT_OPEN_DELAY_MS: &str = "30000";

/// What every job running at `t` was promised, `t` on `tree::prove`'s clock:
/// each its admission's promise before its plan set it, and its plan's from
/// then (`JobReport::planned_ns`).
fn promised(fin: &FinalProof, t: u64) -> u64 {
    fin.report
        .iter()
        .filter(|r| r.start_ns <= t && t <= r.end_ns)
        .map(|r| {
            if t < r.planned_ns {
                r.memory
            } else {
                r.planned
            }
        })
        .sum()
}

/// **A block of many batches: its memory, measured, its openings delayed**
/// (`docs/spec/orchestration.md` §4, "What a block's estimate bounds"): the
/// reference block under `Planning::REFERENCE` cut a shard a batch
/// (`Options::cut`, `ALONE`, under the reference shape), so 43 batches, each
/// opened under the reference shape at its `2^30` class, each opening
/// delayed (`APOGEE_OPEN_DELAY_MS`, 30 s where the caller sets none), so that
/// the shards proved while one opens back up behind it. Without a cap every
/// shard would be held at once, 8.49 GiB; the held cap bounds them, its
/// floor a shard here, 2.38 GiB, with room for the shards in flight and the
/// slack one batch behind adds, and claims wait (`JobReport::held_waits`).
/// On 64 GiB at eight, pass 2 runs at five under about 7.69 GiB, and on 96
/// GiB at two, at two under about 5.47 GiB: below every shard held, so the
/// cap binds. On 96 GiB at eight it would be every shard held, 8.49 GiB, the
/// statement's total, past which no cap is kept, and hold nothing back.
///
/// On Linux it lowers the process's peak resident memory, `VmHWM`, before
/// each run, reads the baseline, the resident memory then, and samples
/// `VmRSS` every 100 ms on `tree::prove`'s own clock (`FinalProof::begun`).
/// Each sample taken while the block's job ran is held to the baseline, the
/// promises of every job running then — the block's its admission's before
/// its plan and its estimate after, and the leaves' that may run beside it —
/// and the allowance the budget leaves, the eighth of the memory left to the
/// system, the executor's tables and the allocator. It prints the baseline,
/// the most sampled while the block ran beside what was promised then, the
/// block's promise and estimate, its floor and cap beside every shard held,
/// the claims the cap held back, and the run's peak. Asserted besides: the
/// plan, a batch a shard under the reference shape, each leaf `N20`'s; the
/// floor within the cap and the cap within the estimate; a claim held back
/// where the cap is below every shard held; and the final proof.
///
/// A floor past the full batch's held bound a submission allows the held
/// shards under the reference shape, 8.49 GiB, the reference statement's
/// every shard, where the block's need would pass its promise, needs a
/// statement larger than the reference block's. No real
/// input with the reference config is at hand, and none is invented here:
/// that case is the light tests' (`tree::prove`'s, "A need above the
/// promise").
#[test]
#[ignore = "proves the reference block twice at a shard a batch (5.4 million cycles, 43 openings of a 2^30 class each, each delayed 30 s), sets up N20's and N22's images and proves 43 N20 leaves and their joins a run, an N20 node about 1.5 billion cells (orchestration.md §1.4): the dev server, hours, --test-threads=1; needs APOGEE_REFERENCE_RUN, a prover that reads APOGEE_OPEN_DELAY_MS, Linux for the memory, and more memory than the 96 GiB it budgets, which its peak may pass"]
fn a_block_of_many_batches_reports_its_peak_memory() {
    // Set before any thread of this test reads the environment.
    if std::env::var_os(OPEN_DELAY).is_none() {
        std::env::set_var(OPEN_DELAY, DEFAULT_OPEN_DELAY_MS);
    }
    let delay = std::env::var(OPEN_DELAY).expect("the delay");
    let block = reference_block();
    let (deployment, nodes) = pinned_reference();
    let record = deployment.record();
    let blocks = [(&block.setup, &block.io)];
    let shape = Profile::reference().shape().expect("the reference shape");
    let shards: u32 = block.counts.iter().sum();
    let every = block.setup.held_bytes(&block.counts);
    let gib = |bytes: u64| bytes as f64 / GIB as f64;
    let read =
        |bytes: Option<u64>| bytes.map_or("unread".to_string(), |b| format!("{:.2}", gib(b)));
    for (memory, k_max) in [(64, 8), (96, 2)] {
        let what = format!("{memory} GiB at {k_max}, a shard a batch, openings delayed {delay} ms");
        let options = Options {
            cut: Some(common::ALONE),
            ..worker(memory, 18, k_max)
        };
        // What the budget leaves of the memory: the system's, the executor's
        // tables' and the allocator's.
        let allowance = options.memory - prover::usable_memory(options.memory);
        let reset = reset_peak();
        let baseline = resident().map(|(rss, _)| rss);
        let (fin, samples) = sampled(|| tree::prove(&nodes, &blocks, &record, &options));
        let peak = resident().map(|(_, hwm)| hwm);
        let fin = fin.unwrap_or_else(|e| panic!("{what}: {e}"));
        report(&what, &fin);

        let plan = &fin.plans[0];
        assert_eq!(plan.len(), shards as usize, "{what}: a batch a shard");
        for (p, batch) in (0..).zip(plan) {
            assert_eq!(batch.range, [p, p + 1], "{what}");
            let opened = batch.shape.as_ref().expect("under a shape");
            assert_eq!(opened.kinds, shape, "{what}: the reference shape");
            assert_eq!(opened.mask.iter().filter(|&&m| m).count(), 1, "{what}");
            assert_eq!(batch.class, Some(Class::N20), "{what}");
        }
        // The block's attempt that proved it, its last.
        let job = fin
            .report
            .iter()
            .rfind(|r| r.job == Job::Block(0))
            .expect("the block's job");
        let beside = fin
            .report
            .iter()
            .filter(|r| r.job != Job::Block(0) && r.start_ns < job.end_ns)
            .count();
        // Each sample taken while the block ran, on `tree::prove`'s clock,
        // and what every running job was promised then.
        let during: Vec<(u64, u64, u64)> = samples
            .iter()
            .filter_map(|&(when, rss)| {
                let t = when.checked_duration_since(fin.begun)?.as_nanos() as u64;
                let ran = (job.start_ns..=job.end_ns).contains(&t);
                ran.then(|| (t, rss, promised(&fin, t)))
            })
            .collect();
        if let Some(baseline) = baseline {
            for &(t, rss, promise) in &during {
                assert!(
                    rss <= baseline + promise + allowance,
                    "{what}: {:.2} GiB resident {:.1} s in, past the baseline {:.2}, the \
                     promises then {:.2} and the allowance {:.2}",
                    gib(rss),
                    t as f64 / 1e9,
                    gib(baseline),
                    gib(promise),
                    gib(allowance)
                );
            }
        }
        let most = during.iter().max_by_key(|d| d.1);
        let [floor, cap] = job.held.expect("a pinned block's plan caps it");
        assert!(floor <= cap && cap <= job.planned, "{what}: {floor} {cap}");
        if cap < every {
            assert!(job.held_waits > 0, "{what}: no claim held back");
        }
        println!(
            "{what}: {} batches; budget {:.2} GiB, allowance {:.2}; the block promised {:.2}, \
             its estimate {:.2}, pass 1 at {}, pass 2 at {}, its held cap {:.2} GiB of a \
             floor of {:.2}, against {:.2} every shard held, {} claims held back, {beside} \
             jobs beside it; resident {} GiB at the start, {} at most while the block ran \
             against {} promised then, {} at the run's peak{}",
            plan.len(),
            gib(prover::usable_memory(options.memory)),
            gib(allowance),
            gib(job.memory),
            gib(job.planned),
            job.in_flight[0],
            job.in_flight[1],
            gib(cap),
            gib(floor),
            gib(every),
            job.held_waits,
            read(baseline),
            read(most.map(|d| d.1)),
            read(most.map(|d| d.2)),
            read(peak),
            if reset {
                ""
            } else {
                " (the process's: its peak was not reset)"
            },
        );
        holds_the_final_proof(&fin, &deployment.admitted(), &[block.claim], "many-batches");
    }
}
