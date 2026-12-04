//! A workload's run under stand-in provers (`docs/spec/orchestration.md` §4,
//! §7.2, "the server under random interleavings and queue bounds from `P`
//! up"): every job runs, no slot count is passed, the queue never holds more
//! than `Q` bytes, the oldest batch finishes while later ones fill the queue,
//! the barrier holds, the tree is the same every time, each join closes the
//! blocks the fixed tree places in it with the claims chain's value before
//! each, `Final` streams the claims; and a failure — a sizing error, a job's
//! error, a panic — ends the run with every wait woken and the earliest error
//! in submission order.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use field::Fp;
use prover::ProverError;
use std::io::{self, Read, Write};
use transcript::Digest;

use tree::{
    run, BlockDone, Claims, Closing, FixedTree, Job, Join, NodeError, Out, Proof, RunParams,
    Storage, Stored, TreeError, Work, MAX_WORKLOAD_BLOCKS,
};
use verifier_core::{claim_link, BlockClaim, ProgramIdentity, ZERO_DIGEST};

/// A tiny deterministic generator, seeded.
#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn claim(b: u64) -> BlockClaim {
    let mut id = ZERO_DIGEST;
    id[0] = Fp::from_u64(b + 11);
    let mut io = ZERO_DIGEST;
    io[2] = Fp::from_u64(5 * b + 1);
    BlockClaim {
        identity: ProgramIdentity(id),
        io,
    }
}

/// A stand-in node proof: the leaves its run covers, its layer and the
/// blocks closed at or below it.
#[derive(Debug)]
struct Node {
    covers: [u64; 2],
    layer: u32,
    closed: Vec<u64>,
}

fn u64s(out: &mut dyn Write, xs: &[u64]) -> io::Result<()> {
    out.write_all(&(xs.len() as u64).to_le_bytes())?;
    xs.iter().try_for_each(|x| out.write_all(&x.to_le_bytes()))
}

fn read_u64(input: &mut dyn Read) -> io::Result<u64> {
    let mut b = [0u8; 8];
    input.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_u64s(input: &mut dyn Read) -> io::Result<Vec<u64>> {
    let n = read_u64(input)?;
    (0..n).map(|_| read_u64(input)).collect()
}

impl Stored for Node {
    fn store(&self, out: &mut dyn Write) -> io::Result<()> {
        u64s(
            out,
            &[self.covers[0], self.covers[1], u64::from(self.layer)],
        )?;
        u64s(out, &self.closed)
    }

    fn restore(input: &mut dyn Read) -> io::Result<Node> {
        let head = read_u64s(input)?;
        Ok(Node {
            covers: [head[0], head[1]],
            layer: head[2] as u32,
            closed: read_u64s(input)?,
        })
    }
}

/// A stand-in block's closing inputs: its place.
#[derive(Debug, PartialEq, Eq)]
struct BlockId(u64);

impl Stored for BlockId {
    fn store(&self, out: &mut dyn Write) -> io::Result<()> {
        out.write_all(&self.0.to_le_bytes())
    }

    fn restore(input: &mut dyn Read) -> io::Result<BlockId> {
        Ok(BlockId(read_u64(input)?))
    }
}

/// What to break.
#[derive(Clone, Default)]
struct Faults {
    /// A block whose `batch`-th batch is handed over at `P + 1` bytes.
    oversize: Option<(u64, usize)>,
    /// A block whose job fails, after a delay.
    block: Vec<(u64, u64)>,
    /// A leaf that fails.
    leaf: Option<(u64, usize)>,
    /// A join that panics, by level and index.
    join: Option<(u32, usize)>,
}

/// The stand-in provers: blocks of given batch counts and sizes, each job a
/// random sleep, every input a join or `Final` reads checked.
struct StandIn {
    batches: Vec<u64>,
    bytes: Vec<Vec<u64>>,
    p: u64,
    seed: u64,
    faults: Faults,
    /// Each block's first leaf.
    first: Vec<u64>,
    /// Jobs running at once, and the most, by kind: block, leaf, join.
    running: [AtomicUsize; 3],
    most: [AtomicUsize; 3],
    /// Leaves proved, and joins.
    proved: Mutex<BTreeSet<(u64, usize)>>,
}

impl StandIn {
    fn new(batches: Vec<u64>, bytes: Vec<Vec<u64>>, p: u64, seed: u64, faults: Faults) -> StandIn {
        let mut at = 0;
        let first = batches
            .iter()
            .map(|&n| {
                let f = at;
                at += n;
                f
            })
            .collect();
        StandIn {
            batches,
            bytes,
            p,
            seed,
            faults,
            first,
            running: Default::default(),
            most: Default::default(),
            proved: Mutex::new(BTreeSet::new()),
        }
    }

    fn nap(&self, salt: u64, most_us: u64) {
        let us = Rng(self.seed ^ salt.wrapping_mul(0x2545_F491_4F6C_DD1D)).below(most_us + 1);
        thread::sleep(Duration::from_micros(us));
    }

    fn enter(&self, kind: usize) -> Running<'_> {
        let now = self.running[kind].fetch_add(1, Ordering::SeqCst) + 1;
        self.most[kind].fetch_max(now, Ordering::SeqCst);
        Running(&self.running[kind])
    }
}

struct Running<'a>(&'a AtomicUsize);

impl Drop for Running<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Work for StandIn {
    type Batch = (u64, usize, u64);
    type Closing = BlockId;
    type Proof = Node;
    type Final = (u32, Digest);

    fn block(
        &self,
        b: u64,
        out: &mut (dyn Out<Self::Batch> + Send),
    ) -> Result<BlockDone<BlockId>, ProverError> {
        let _r = self.enter(0);
        if let Some(&(_, delay)) = self.faults.block.iter().find(|(fb, _)| *fb == b) {
            thread::sleep(Duration::from_millis(delay));
            return Err(ProverError::Trace(format!("block {b} breaks")));
        }
        self.nap(b, 300);
        for j in 0..self.batches[b as usize] as usize {
            self.nap(b << 20 | j as u64, 100);
            let bytes = match self.faults.oversize == Some((b, j)) {
                true => self.p + 1,
                false => self.bytes[b as usize][j],
            };
            out.hand_over(j, bytes, (b, j, bytes))
                .map_err(|h| ProverError::Batch(format!("{h:?}")))?;
        }
        Ok(BlockDone {
            closing: BlockId(b),
            claim: claim(b),
            batches: self.batches[b as usize],
            paused: 0,
        })
    }

    fn leaf(&self, b: u64, j: usize, item: Self::Batch) -> Result<Node, NodeError> {
        let _r = self.enter(1);
        assert_eq!((item.0, item.1), (b, j), "a leaf gets its own batch");
        assert!(item.2 <= self.p);
        self.nap(1 << 40 | b << 20 | j as u64, 400);
        if self.faults.leaf == Some((b, j)) {
            return Err(NodeError::Other(format!("leaf {b}/{j} breaks")));
        }
        assert!(
            self.proved.lock().unwrap().insert((b, j)),
            "a batch's leaf runs once"
        );
        let leaf = self.first[b as usize] + j as u64;
        Ok(Node {
            covers: [leaf, leaf + 1],
            layer: 1,
            closed: Vec::new(),
        })
    }

    fn join(
        &self,
        join: &Join,
        children: Vec<Node>,
        closings: Vec<Closing<BlockId>>,
    ) -> Result<Node, NodeError> {
        let _r = self.enter(2);
        if self.faults.join == Some((join.level, join.index)) {
            panic!("join {}/{} panics", join.level, join.index);
        }
        self.nap(
            2 << 40 | u64::from(join.level) << 20 | join.index as u64,
            300,
        );
        // Its children, consecutive, are the fixed tree's.
        let mut at = join.covers[0];
        let mut layer = 0;
        let mut closed = Vec::new();
        for c in &children {
            assert_eq!(c.covers[0], at, "children are consecutive");
            at = c.covers[1];
            layer = layer.max(c.layer);
            closed.extend_from_slice(&c.closed);
        }
        assert_eq!(at, join.covers[1]);
        assert_eq!(join.layer, layer + 1);
        // Its closings: the blocks the tree places here, each with the chain's
        // value before it, each whole within the join's run.
        let blocks: Vec<u64> = closings.iter().map(|c| c.block).collect();
        assert_eq!(blocks, join.closes);
        for c in &closings {
            assert_eq!(c.inputs, BlockId(c.block));
            let mut h = ZERO_DIGEST;
            for b in 0..c.block {
                h = claim_link(&h, &claim(b));
            }
            assert_eq!(c.chain, h, "the chain's value before block {}", c.block);
            let (lo, hi) = (
                self.first[c.block as usize],
                self.first[c.block as usize] + self.batches[c.block as usize],
            );
            assert!(join.covers[0] <= lo && hi <= join.covers[1]);
            closed.push(c.block);
        }
        Ok(Node {
            covers: join.covers,
            layer: join.layer,
            closed,
        })
    }

    fn finish(&self, top: Node, claims: &Arc<Claims>) -> Result<(u32, Digest), TreeError> {
        let leaves: u64 = self.batches.iter().sum();
        assert_eq!(top.covers, [0, leaves]);
        let mut closed = top.closed;
        closed.sort_unstable();
        assert_eq!(closed, (0..self.batches.len() as u64).collect::<Vec<_>>());
        let mut h = ZERO_DIGEST;
        let mut n = 0u32;
        for (b, c) in claims.stream()?.enumerate() {
            let c = c.map_err(|e| TreeError::Storage(e.into()))?;
            assert_eq!(c, claim(b as u64), "claims stream in submission order");
            h = claim_link(&h, &c);
            n += 1;
        }
        Ok((n, h))
    }
}

/// Run `work` on its own thread, failing the test rather than hanging.
fn run_bounded(
    work: Arc<StandIn>,
    params: RunParams,
) -> Result<tree::Run<(u32, Digest)>, TreeError> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let storage = Storage::temp().unwrap();
        let blocks = work.batches.len() as u64;
        tx.send(run(&*work, blocks, &params, &storage)).unwrap();
    });
    rx.recv_timeout(Duration::from_secs(120))
        .expect("the run ends: no wait closes a cycle")
}

fn workload(rng: &mut Rng, p: u64) -> (Vec<u64>, Vec<Vec<u64>>) {
    let blocks = 1 + rng.below(12) as usize;
    let batches: Vec<u64> = (0..blocks)
        .map(|_| match rng.below(3) {
            0 => 1,
            1 => 1 + rng.below(4),
            _ => 1 + rng.below(10),
        })
        .collect();
    let bytes = batches
        .iter()
        .map(|&n| (0..n).map(|_| 1 + rng.below(p)).collect())
        .collect();
    (batches, bytes)
}

/// **Random interleavings and queue bounds from `P` up** (§7.2): every job
/// runs once, no slot count is passed, the queue never holds more than `Q`,
/// every join starts after the barrier, joins run level by level as their
/// children exist, each closing and chain value is right, `Final` streams the
/// claims and the tree is the fixed tree of the batch counts — the same at
/// every server parameter and timing.
#[test]
fn random_runs_keep_every_rule() {
    let mut rng = Rng(2026);
    for round in 0..24 {
        let p = 1 + rng.below(1_000);
        let (batches, bytes) = workload(&mut rng, p);
        let f = 2 + rng.below(5) as u32;
        let expected = FixedTree::new(&batches, f).unwrap();
        for _ in 0..2 {
            let params = RunParams {
                b: 1 + rng.below(4) as usize,
                n_l: 1 + rng.below(4) as usize,
                q: p + rng.below(3 * p),
                p,
                n_j: 1 + rng.below(3) as usize,
                f,
                log: true,
            };
            let work = Arc::new(StandIn::new(
                batches.clone(),
                bytes.clone(),
                p,
                rng.next(),
                Faults::default(),
            ));
            let done = run_bounded(Arc::clone(&work), params.clone()).unwrap();
            let blocks = batches.len() as u64;
            let mut h = ZERO_DIGEST;
            for b in 0..blocks {
                h = claim_link(&h, &claim(b));
            }
            assert_eq!(done.output, (blocks as u32, h), "round {round}");
            assert_eq!(done.tree, expected, "the tree is fixed by the counts and F");
            assert!(done.queue_max <= params.q);
            let leaves: u64 = batches.iter().sum();
            assert_eq!(work.proved.lock().unwrap().len() as u64, leaves);
            for (kind, bound) in [params.b, params.n_l, params.n_j].into_iter().enumerate() {
                assert!(work.most[kind].load(Ordering::SeqCst) <= bound);
            }
            // Every job ran once; the barrier: every join after every leaf.
            let count = |f: &dyn Fn(&Job) -> bool| done.report.iter().filter(|r| f(&r.job)).count();
            assert_eq!(count(&|j| matches!(j, Job::Block(_))), blocks as usize);
            assert_eq!(count(&|j| matches!(j, Job::Leaf { .. })) as u64, leaves);
            assert_eq!(
                count(&|j| matches!(j, Job::Join { .. })),
                expected.joins().len()
            );
            assert_eq!(count(&|j| matches!(j, Job::Final)), 1);
            let stage1_end = done
                .report
                .iter()
                .filter(|r| matches!(r.job, Job::Block(_) | Job::Leaf { .. }))
                .map(|r| r.end_ns)
                .max()
                .unwrap();
            for r in done
                .report
                .iter()
                .filter(|r| matches!(r.job, Job::Join { .. }))
            {
                assert!(r.start_ns >= stage1_end, "a join starts past the barrier");
            }
            // Each block's batches admitted in batch order.
            let admitted = done.admissions.unwrap();
            assert_eq!(admitted.len() as u64, leaves);
            for b in 0..blocks {
                let order: Vec<usize> = admitted.iter().filter(|a| a.0 == b).map(|a| a.1).collect();
                assert_eq!(order, (0..batches[b as usize] as usize).collect::<Vec<_>>());
            }
        }
    }
}

/// **The oldest batch finishes while later ones fill the queue** (§4.2): at
/// `Q = P`, one batch at a time, many blocks at once and one slow leaf slot,
/// every hand-over ends and the run completes.
#[test]
fn the_oldest_batch_finishes_at_the_tightest_queue() {
    let p = 100;
    let batches = vec![6, 1, 5, 2, 7, 3, 1, 4];
    let bytes = batches.iter().map(|&n| vec![p; n as usize]).collect();
    let work = Arc::new(StandIn::new(
        batches.clone(),
        bytes,
        p,
        99,
        Faults::default(),
    ));
    let params = RunParams {
        b: 4,
        n_l: 1,
        q: p,
        p,
        n_j: 1,
        f: 3,
        log: true,
    };
    let done = run_bounded(work, params).unwrap();
    assert_eq!(done.queue_max, p);
    assert_eq!(done.output.0, batches.len() as u32);
}

/// **A batch over `P` is a sizing error that ends the run** (§4.5, §4.6):
/// with other blocks waiting on a full queue, the run returns
/// `TreeError::Sizing` naming the batch, its size and its bound, every wait
/// woken, and no join runs.
#[test]
fn a_batch_over_p_ends_the_run_with_every_wait_woken() {
    let p = 50;
    let batches = vec![3, 4, 2, 5, 3];
    let bytes = batches.iter().map(|&n| vec![p; n as usize]).collect();
    let faults = Faults {
        oversize: Some((2, 1)),
        ..Faults::default()
    };
    let work = Arc::new(StandIn::new(batches, bytes, p, 5, faults));
    let params = RunParams {
        b: 3,
        n_l: 1,
        q: p,
        p,
        n_j: 2,
        f: 2,
        log: false,
    };
    let err = run_bounded(work, params).err().unwrap();
    assert_eq!(
        err,
        TreeError::Sizing {
            block: 2,
            batch: 1,
            size: p + 1,
            bound: p
        }
    );
}

/// **The earliest error in submission order** (§4.6): block 1 fails at once
/// and stops the run; block 0, running beside it, fails later; the run
/// returns block 0's.
#[test]
fn the_earliest_failure_in_submission_order_is_returned() {
    let p = 10;
    let batches = vec![2, 2, 2];
    let bytes = batches.iter().map(|&n| vec![1; n as usize]).collect();
    let faults = Faults {
        block: vec![(0, 300), (1, 0)],
        ..Faults::default()
    };
    let work = Arc::new(StandIn::new(batches, bytes, p, 1, faults));
    let params = RunParams {
        b: 2,
        n_l: 2,
        q: 100,
        p,
        n_j: 1,
        f: 2,
        log: false,
    };
    match run_bounded(work, params).err().unwrap() {
        TreeError::Block { block, .. } => assert_eq!(block, 0),
        e => panic!("{e:?}"),
    }
}

/// **A leaf's error and a join's panic end the run** with the job named
/// (§4.6).
#[test]
fn a_leaf_error_and_a_join_panic_are_named() {
    let p = 10;
    let batches = vec![3, 1, 2, 4];
    let bytes: Vec<Vec<u64>> = batches.iter().map(|&n| vec![4; n as usize]).collect();
    let params = RunParams {
        b: 2,
        n_l: 2,
        q: 20,
        p,
        n_j: 2,
        f: 2,
        log: false,
    };
    let leaf = Faults {
        leaf: Some((3, 2)),
        ..Faults::default()
    };
    let work = Arc::new(StandIn::new(batches.clone(), bytes.clone(), p, 3, leaf));
    assert!(matches!(
        run_bounded(work, params.clone()).err().unwrap(),
        TreeError::Leaf {
            block: 3,
            batch: 2,
            ..
        }
    ));
    let join = Faults {
        join: Some((2, 0)),
        ..Faults::default()
    };
    let work = Arc::new(StandIn::new(batches, bytes, p, 3, join));
    assert_eq!(
        run_bounded(work, params).err().unwrap(),
        TreeError::Panic {
            job: Job::Join { level: 2, index: 0 }
        }
    );
}

/// **A workload's length** (§4.6): none refused, `TreeError::Empty`, and one
/// past `2^32 − 1` blocks, `TreeError::Workload`, before any job; one block
/// of one batch is one leaf and one join of it alone.
#[test]
fn a_workloads_length() {
    let work = StandIn::new(vec![1], vec![vec![1]], 8, 0, Faults::default());
    let params = RunParams {
        b: 1,
        n_l: 1,
        q: 8,
        p: 8,
        n_j: 1,
        f: 4,
        log: false,
    };
    let storage = Storage::temp().unwrap();
    assert_eq!(
        run(&work, 0, &params, &storage).err(),
        Some(TreeError::Empty)
    );
    assert_eq!(
        run(&work, MAX_WORKLOAD_BLOCKS + 1, &params, &storage).err(),
        Some(TreeError::Workload {
            blocks: MAX_WORKLOAD_BLOCKS + 1
        })
    );
    let done = run(&work, 1, &params, &storage).unwrap();
    assert_eq!(done.tree.joins().len(), 1);
    assert_eq!(done.tree.joins()[0].children, vec![Proof::Leaf(0)]);
    assert_eq!(done.output.0, 1);
}
