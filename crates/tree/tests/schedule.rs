//! The scheduler on a simulated clock (`docs/spec/orchestration.md` §3,
//! §3.1, §4, §6): stub blocks, each opening its batches and ending at set
//! times after it starts, and stub node jobs of set lengths, driven through
//! `tree::Scheduler` exactly as `tree::prove` drives it, every event of one
//! instant applied before the scheduler is asked what to start, until
//! `Final` has run or the scheduler refuses the tree. Nothing is proved.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

use recursion::class::Class;
use tree::{
    ClassPolicy, Closing, Edge, Fit, Job, JobId, Leaf, Policy, ScheduleError, Scheduler, Unbounded,
    Unit,
};

/// A stub block: its job's memory, its batch count and leaf class, and,
/// from its start, when each batch opens and when it ends.
#[derive(Clone, Debug)]
struct Stub {
    memory: u64,
    batches: usize,
    class: Class,
    /// `(after, batch)`, each batch once.
    opens: Vec<(u64, usize)>,
    end: u64,
}

/// A block of one batch that ends `end` after it starts.
fn one(memory: u64, end: u64) -> Stub {
    Stub {
        memory,
        batches: 1,
        class: Class::N20,
        opens: vec![(end - 1, 0)],
        end,
    }
}

/// The stub node jobs' lengths.
#[derive(Clone, Copy)]
struct Lengths {
    leaf: u64,
    join: u64,
}

const LENGTHS: Lengths = Lengths { leaf: 10, join: 10 };

/// What a simulated run did: each job's start, in the order started, and
/// its end; and the scheduler as it ended, its graph whole.
struct Trace {
    starts: Vec<(u64, JobId, Job)>,
    ends: BTreeMap<JobId, u64>,
    s: Scheduler,
}

impl Trace {
    fn start(&self, id: JobId) -> u64 {
        self.starts.iter().find(|s| s.1 == id).expect("started").0
    }

    /// The jobs started that `pick` picks, with their starts.
    fn picked(&self, pick: impl Fn(&Job) -> bool) -> Vec<(u64, JobId, Job)> {
        self.starts.iter().filter(|s| pick(&s.2)).cloned().collect()
    }

    /// The leaf of `unit`, a batch's or a block of one's.
    fn leaf(&self, unit: Unit) -> JobId {
        self.picked(|j| match j {
            Job::Leaf {
                leaf: Leaf::Batch(u),
                ..
            } => *u == unit,
            Job::Leaf {
                leaf: Leaf::Blocks(bs),
                ..
            } => unit.batch == 0 && bs.contains(&unit.block),
            _ => false,
        })[0]
            .1
    }

    fn joins(&self) -> Vec<(u64, JobId, Job)> {
        self.picked(|j| matches!(j, Job::Join { .. }))
    }

    /// The top proof `Final` ran on.
    fn top(&self) -> JobId {
        self.s.finished().expect("Final ran")
    }
}

/// A capacity of at most `leaf` blocks a leaf, and of every join.
struct Most {
    leaf: usize,
}

impl Fit for Most {
    fn leaf(&mut self, _: Class, leaf: &Leaf) -> bool {
        matches!(leaf, Leaf::Blocks(bs) if bs.len() <= self.leaf)
    }

    fn join(&mut self, _: Class, _: u32, _: &[JobId], _: &[Closing]) -> bool {
        true
    }
}

/// Run `blocks`, submitted in order, under `s` to `Final`, every candidate
/// held by [`Unbounded`].
fn simulate(s: Scheduler, blocks: &[Stub], lengths: Lengths) -> Trace {
    simulate_with(s, blocks, lengths, &mut Unbounded)
}

/// [`simulate`], the capacity `fit`'s.
fn simulate_with(s: Scheduler, blocks: &[Stub], lengths: Lengths, fit: &mut dyn Fit) -> Trace {
    run(s, blocks, lengths, fit).unwrap_or_else(|(at, e)| panic!("refused at {at}: {e}"))
}

/// [`simulate_with`], or the scheduler's refusal and the time it came.
fn run(
    mut s: Scheduler,
    blocks: &[Stub],
    lengths: Lengths,
    fit: &mut dyn Fit,
) -> Result<Trace, (u64, ScheduleError)> {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    enum Ev {
        Open(usize, usize),
        Done(JobId),
    }
    for b in blocks {
        s.submit(b.memory);
    }
    s.close();
    let mut queue: BinaryHeap<Reverse<(u64, u64, Ev)>> = BinaryHeap::new();
    let mut seq = 0;
    let mut push = |queue: &mut BinaryHeap<_>, at: u64, ev: Ev| {
        seq += 1;
        queue.push(Reverse((at, seq, ev)));
    };
    let mut trace = Trace {
        starts: Vec::new(),
        ends: BTreeMap::new(),
        s: Scheduler::new(Policy {
            memory: 0,
            classes: Vec::new(),
        }),
    };
    let mut now = 0;
    loop {
        for st in s.start(fit).map_err(|e| (now, e))? {
            trace.starts.push((now, st.id, st.job.clone()));
            let after = match st.job {
                Job::Block(b) => {
                    for &(t, k) in &blocks[b].opens {
                        push(&mut queue, now + t, Ev::Open(b, k));
                    }
                    blocks[b].end
                }
                Job::Leaf { .. } => lengths.leaf,
                Job::Join { .. } => lengths.join,
                Job::Final(_) => 1,
            };
            push(&mut queue, now + after, Ev::Done(st.id));
        }
        if s.finished().is_some() {
            break;
        }
        let Some(Reverse((at, _, _))) = queue.peek().copied() else {
            panic!("stuck at {now}: nothing runs and nothing starts");
        };
        now = at;
        while let Some(Reverse((t, _, ev))) = queue.peek().copied() {
            if t != now {
                break;
            }
            queue.pop();
            match ev {
                Ev::Open(b, k) => s.opened(b, k, blocks[b].batches, blocks[b].class),
                Ev::Done(id) => {
                    s.done(id);
                    trace.ends.insert(id, now);
                }
            }
        }
    }
    trace.s = s;
    Ok(trace)
}

/// One class, `N20`, at `memory` a node job and fan-in `fan_in`, on a
/// machine of `machine`.
fn policy(machine: u64, memory: u64, fan_in: usize) -> Policy {
    Policy {
        memory: machine,
        classes: vec![ClassPolicy {
            class: Class::N20,
            memory,
            fan_in,
        }],
    }
}

/// What every run ends with: a top that claims every block in submission
/// order, no open block, `Final` over it, and every join's children
/// consecutive, its layer one above its highest child's.
fn holds_the_tree(t: &Trace, blocks: usize) {
    let g = t.s.graph();
    let top = g.node(t.top()).expect("the top is a node");
    assert_eq!(
        top.content.claims,
        (0..blocks).collect::<Vec<_>>(),
        "the claims in order"
    );
    assert_eq!(top.content.open, None, "no open block");
    let finals = t.picked(|j| matches!(j, Job::Final(_)));
    assert_eq!(finals.len(), 1);
    assert!(g.edges().contains(&(t.top(), finals[0].1, Edge::E5)));
    for (_, id, job) in t.joins() {
        let Job::Join {
            layer, children, ..
        } = job
        else {
            unreachable!()
        };
        for pair in children.windows(2) {
            let (a, b) = (g.node(pair[0]).unwrap(), g.node(pair[1]).unwrap());
            assert_eq!(
                g.next(a.span.1),
                b.span.0,
                "join {id:?}'s children are consecutive"
            );
        }
        let highest = children
            .iter()
            .map(|&c| g.node(c).unwrap().layer)
            .max()
            .unwrap();
        assert_eq!(layer, highest + 1);
        for &c in &children {
            assert!(g.edges().contains(&(c, id, Edge::E4)));
            assert!(
                t.ends[&c] <= t.start(id),
                "a join starts after its children"
            );
        }
    }
}

/// **A batch's leaf starts at its event** (`docs/spec/orchestration.md` §3,
/// E1): a block whose batches open in batch order has each leaf start at
/// its batch's event; one whose batch 0 opens last, as a multi-batch
/// statement's does (its leading window shards fill at exit), has batch 0's
/// leaf start at its event and the others with it, when their chain `h_a`
/// exists. Never at the block's end; each leaf an E1 from its block.
#[test]
fn a_batchs_leaf_starts_at_its_event() {
    let stub = |opens: Vec<(u64, usize)>| Stub {
        memory: 10,
        batches: 3,
        class: Class::N20,
        opens,
        end: 20,
    };
    let blocks = [
        stub(vec![(5, 1), (7, 2), (9, 0)]),
        stub(vec![(3, 0), (6, 1), (8, 2)]),
    ];
    let t = simulate(Scheduler::new(policy(1000, 10, 7)), &blocks, LENGTHS);
    let g = t.s.graph();
    let unit = |block, batch| Unit { block, batch };
    for (k, at) in [(0, 9), (1, 9), (2, 9)] {
        assert_eq!(t.start(t.leaf(unit(0, k))), at, "block 0's batch {k}");
    }
    for (k, at) in [(0, 3), (1, 6), (2, 8)] {
        assert_eq!(t.start(t.leaf(unit(1, k))), at, "block 1's batch {k}");
    }
    for b in 0..2 {
        for k in 0..3 {
            let leaf = t.leaf(unit(b, k));
            assert!(g.edges().contains(&(g.block_job(b), leaf, Edge::E1)));
            assert!(t.start(leaf) < 20, "before the block ends");
        }
    }
    holds_the_tree(&t, 2);
}

/// **Joins over consecutive runs, padded, not delayed**
/// (`docs/spec/orchestration.md` §3.1): five blocks of one batch, a leaf
/// each, the third ending late. When the other four leaves exist, the run
/// on either side of the gap is joined at once — the last because nothing
/// follows it, the first by an idle worker — and never across the gap; when
/// the third's leaf exists, the three proofs left are one run that nothing
/// follows, joined then although `F` is four: a join that is not full is
/// not delayed.
#[test]
fn joins_over_consecutive_runs_are_padded_not_delayed() {
    let blocks: Vec<Stub> = (0..5)
        .map(|b| one(10, if b == 2 { 200 } else { 10 }))
        .collect();
    let t = simulate_with(
        Scheduler::new(policy(1000, 10, 4)),
        &blocks,
        LENGTHS,
        &mut Most { leaf: 1 },
    );
    let g = t.s.graph();
    let leaf = |b| t.leaf(Unit { block: b, batch: 0 });
    let joins = t.joins();
    let children = |j: &Job| match j {
        Job::Join { children, .. } => children.clone(),
        _ => unreachable!(),
    };
    // At 20, the two runs about the gap, each joined.
    let mut early: Vec<Vec<JobId>> = joins
        .iter()
        .filter(|j| j.0 == 20)
        .map(|j| children(&j.2))
        .collect();
    early.sort();
    assert_eq!(early, [vec![leaf(0), leaf(1)], vec![leaf(3), leaf(4)]]);
    // At 210, the third block's leaf done, the three proofs left, joined.
    let last = joins.last().expect("a join");
    assert_eq!(last.0, 210, "the moment its last child exists");
    assert_eq!(children(&last.2).len(), 3, "fewer than F");
    assert_eq!(children(&last.2)[1], leaf(2));
    assert_eq!(last.1, t.top());
    assert!(joins
        .iter()
        .all(|j| !children(&j.2).windows(2).any(|w| w == [leaf(1), leaf(3)])));
    assert_eq!(g.node(t.top()).unwrap().layer, 3);
    holds_the_tree(&t, 5);
}

/// **A closing join starts when every segment exists**
/// (`docs/spec/orchestration.md` §3.1, E3): a block in four batches, batch
/// 0 opening last; its four leaves start with batch 0 and end together, and
/// the join over them starts then, in the block's leaf class, opening
/// `ctx1` before the first and closing it after the last: an E3 from the
/// block, an E4 from each leaf, the block's claim the top's. Under
/// `with_shape`, whose groups wait, a block that ends after its leaves is
/// closed when it ends.
#[test]
fn a_closing_join_starts_when_every_segment_exists() {
    let block = Stub {
        memory: 10,
        batches: 4,
        class: Class::N20,
        opens: vec![(2, 1), (3, 2), (4, 3), (6, 0)],
        end: 7,
    };
    let t = simulate(
        Scheduler::new(policy(1000, 10, 7)),
        std::slice::from_ref(&block),
        LENGTHS,
    );
    let g = t.s.graph();
    let joins = t.joins();
    assert_eq!(joins.len(), 1, "one join");
    let (at, id, job) = &joins[0];
    let leaves: Vec<JobId> = (0..4)
        .map(|k| t.leaf(Unit { block: 0, batch: k }))
        .collect();
    assert_eq!(*at, 16, "when the last segment's leaf ends");
    assert_eq!(
        *job,
        Job::Join {
            class: Class::N20,
            layer: 2,
            children: leaves.clone(),
            closes: vec![Closing {
                block: 0,
                first: 0,
                last: 3
            }],
        }
    );
    assert!(g.edges().contains(&(g.block_job(0), *id, Edge::E3)));
    assert_eq!(t.top(), *id);
    holds_the_tree(&t, 1);

    // The block ends after its leaves: under with_shape the join waits
    // for it.
    let late = Stub {
        opens: vec![(1, 0), (2, 1), (3, 2), (4, 3)],
        end: 50,
        ..block
    };
    let t = simulate(
        Scheduler::with_shape(policy(1000, 10, 7), 4),
        &[late],
        LENGTHS,
    );
    let joins = t.joins();
    assert_eq!(joins.len(), 1);
    assert_eq!(joins[0].0, 50, "at the block's end, E3");
    holds_the_tree(&t, 1);
}

/// **Priorities and memory admission** (`docs/spec/orchestration.md` §4): a
/// machine of 100, blocks of 50, node jobs of 40, fan-in 2, a leaf a block.
/// Two blocks start at once; when they end, their leaves start and no third
/// block, which no longer fits beside them; when the leaves end, their join
/// starts before the third block, which then fits, and the fourth does
/// not; blocks start in submission order. A job above the machine's memory
/// starts only when nothing runs, and nothing starts beside it.
#[test]
fn priorities_and_memory_admission() {
    let blocks: Vec<Stub> = (0..4).map(|_| one(50, 10)).collect();
    let t = simulate_with(
        Scheduler::new(policy(100, 40, 2)),
        &blocks,
        LENGTHS,
        &mut Most { leaf: 1 },
    );
    let at = |time: u64| -> Vec<Job> {
        t.starts
            .iter()
            .filter(|s| s.0 == time)
            .map(|s| s.2.clone())
            .collect()
    };
    assert_eq!(at(0), [Job::Block(0), Job::Block(1)]);
    let ten = at(10);
    assert_eq!(ten.len(), 2);
    assert!(
        ten.iter().all(|j| matches!(j, Job::Leaf { .. })),
        "leaves, no block"
    );
    let twenty = at(20);
    assert!(matches!(twenty[0], Job::Join { .. }), "the join first");
    assert_eq!(
        twenty[1..],
        [Job::Block(2)],
        "then the third block, not the fourth"
    );
    let block_starts: Vec<u64> = (0..4).map(|b| t.start(t.s.graph().block_job(b))).collect();
    assert!(
        block_starts.windows(2).all(|w| w[0] <= w[1]),
        "in submission order"
    );
    for s in &t.starts {
        assert!(s.2.rank() < 3 || t.s.graph().memory(s.1) == 50);
    }
    holds_the_tree(&t, 4);

    // A block of 150 on a machine of 100: alone.
    let blocks = [one(150, 10), one(30, 10)];
    let t = simulate(Scheduler::new(policy(100, 40, 2)), &blocks, LENGTHS);
    assert_eq!(t.start(t.s.graph().block_job(0)), 0);
    assert_eq!(
        t.s.graph().memory(t.s.graph().block_job(0)),
        100,
        "all of it promised"
    );
    assert_eq!(
        t.start(t.s.graph().block_job(1)),
        10,
        "once the first has ended"
    );
    holds_the_tree(&t, 2);
}

/// **A block's plan lowers its promise** (`docs/spec/orchestration.md` §4):
/// on a machine of 100, a block of 150 starts alone, all of it promised,
/// and a block of 30 waits. Once the first has planned 60, as a block does
/// once pass 1 has fixed its statement, its promise is 60 and the second
/// starts beside it; the first's end frees the 60. A plan above the promise
/// changes nothing, nor one for a job that does not run.
#[test]
fn a_blocks_plan_lowers_its_promise() {
    let mut s = Scheduler::new(policy(100, 40, 2));
    let (first, second) = (s.submit(150), s.submit(30));
    s.close();
    let ids =
        |started: Vec<tree::Started>| -> Vec<JobId> { started.iter().map(|x| x.id).collect() };
    assert_eq!(ids(s.start(&mut Unbounded).expect("admits")), [first]);
    assert_eq!(s.graph().memory(first), 100, "all of it promised");
    assert!(
        s.start(&mut Unbounded).expect("admits").is_empty(),
        "the second waits"
    );

    s.planned(second, 10);
    assert_eq!(s.graph().memory(second), 30, "a job that does not run");
    s.planned(first, 120);
    assert_eq!(s.free(), 0, "a plan above the promise");
    s.planned(first, 60);
    assert_eq!((s.graph().memory(first), s.free()), (60, 40));
    assert_eq!(ids(s.start(&mut Unbounded).expect("admits")), [second]);
    assert_eq!(s.free(), 10);
    s.done(first);
    assert_eq!(s.free(), 70, "its lowered promise freed");
}

/// **Claims keep the submission order** (`docs/spec/orchestration.md`
/// §3.1): blocks `A`, `X` in three batches and `B`. `A`'s leaf and `X`'s
/// first two are joined by an idle worker, carrying `X` open; while that
/// join runs, `X`'s last leaf and `B`'s exist side by side, and no join
/// takes the two alone, which would carry `X` open before `B`'s claim. The
/// join that takes `X`'s last segment closes `X` after it and before
/// `B`'s claim; the top claims `A`, `X`, `B`.
#[test]
fn claims_keep_the_submission_order() {
    let x = Stub {
        memory: 10,
        batches: 3,
        class: Class::N20,
        opens: vec![(5, 0), (5, 1), (10, 2)],
        end: 10,
    };
    let t = simulate(
        Scheduler::new(policy(1000, 10, 7)),
        &[one(10, 5), x, one(10, 10)],
        LENGTHS,
    );
    let unit = |block, batch| Unit { block, batch };
    let x2 = t.leaf(unit(1, 2));
    let lb = t.leaf(unit(2, 0));
    let taking = |leaf: JobId| {
        t.joins()
            .into_iter()
            .find(|j| matches!(&j.2, Job::Join { children, .. } if children.contains(&leaf)))
            .expect("a join takes it")
    };
    let (start, open, first) = taking(t.leaf(unit(0, 0)));
    let Job::Join { children, .. } = &first else {
        unreachable!()
    };
    assert_eq!(
        children,
        &[t.leaf(unit(0, 0)), t.leaf(unit(1, 0)), t.leaf(unit(1, 1))]
    );
    for leaf in [x2, lb] {
        assert!(
            start < t.ends[&leaf] && t.ends[&leaf] < t.ends[&open],
            "X's tail and B side by side while the join before them runs"
        );
    }
    let (at, _, last) = taking(x2);
    assert!(
        at >= t.ends[&open],
        "X's tail is taken only with the proof before it"
    );
    let Job::Join {
        children, closes, ..
    } = &last
    else {
        unreachable!()
    };
    let i = children.iter().position(|&c| c == x2).expect("X's tail");
    assert_eq!(children.get(i + 1), Some(&lb), "B after X's tail");
    assert!(
        closes.iter().any(|c| c.block == 1 && c.last == i),
        "X closes after its last segment, before B's claim"
    );
    holds_the_tree(&t, 3);
}

/// **Blocks too small to fill a leaf share one** (`docs/spec/orchestration.md`
/// §3.1): three blocks of one batch ending together share the first one's
/// leaf, an E2 from each, which is the top; a capacity of two blocks a leaf
/// cuts it in two, joined; and `with_shape` gives each its own leaf.
#[test]
fn blocks_ending_together_share_a_leaf() {
    let blocks: Vec<Stub> = (0..3).map(|_| one(10, 10)).collect();
    let leaves = |t: &Trace| -> Vec<Job> {
        t.picked(|j| matches!(j, Job::Leaf { .. }))
            .into_iter()
            .map(|s| s.2)
            .collect()
    };
    let leaf = |bs: Vec<usize>| Job::Leaf {
        class: Class::N20,
        leaf: Leaf::Blocks(bs),
    };
    let t = simulate(Scheduler::new(policy(1000, 10, 7)), &blocks, LENGTHS);
    assert_eq!(leaves(&t), [leaf(vec![0, 1, 2])]);
    assert!(t.joins().is_empty());
    let g = t.s.graph();
    for b in 0..3 {
        assert!(g.edges().contains(&(g.block_job(b), t.top(), Edge::E2)));
    }
    holds_the_tree(&t, 3);

    let t = simulate_with(
        Scheduler::new(policy(1000, 10, 7)),
        &blocks,
        LENGTHS,
        &mut Most { leaf: 2 },
    );
    assert_eq!(leaves(&t), [leaf(vec![0, 1]), leaf(vec![2])]);
    assert_eq!(t.joins().len(), 1);
    holds_the_tree(&t, 3);

    let t = simulate(
        Scheduler::with_shape(policy(1000, 10, 7), 2),
        &blocks,
        LENGTHS,
    );
    assert_eq!(leaves(&t), [leaf(vec![0]), leaf(vec![1]), leaf(vec![2])]);
    holds_the_tree(&t, 3);
}

/// **`with_shape` trees** (`docs/spec/orchestration.md` §6): seven blocks
/// of one batch at fan-in 2 make the same tree whatever order their leaves
/// end in — four joins at layer 2, the seventh leaf passed up, two at layer
/// 3, the top at layer 4 — and blocks `A`, `X` in three batches, `B` at
/// fan-in 2 close `X` in the join of `[A, X0]` and `[X1, X2]`, `B`'s leaf
/// passed up twice to the top.
#[test]
fn with_shape_trees() {
    /// A join as spans: its own, its layer, its children's.
    type Spanned = ((Unit, Unit), u32, Vec<(Unit, Unit)>);
    /// The tree as spans, each join's.
    fn shape(t: &Trace) -> Vec<Spanned> {
        let g = t.s.graph();
        let mut out: Vec<_> = t
            .joins()
            .into_iter()
            .map(|(_, id, job)| {
                let Job::Join {
                    layer, children, ..
                } = job
                else {
                    unreachable!()
                };
                let spans = children.iter().map(|&c| g.node(c).unwrap().span).collect();
                (g.node(id).unwrap().span, layer, spans)
            })
            .collect();
        out.sort();
        out
    }
    let ends = |order: &[u64]| -> Vec<Stub> { order.iter().map(|&e| one(10, e)).collect() };
    let forward = simulate(
        Scheduler::with_shape(policy(1000, 10, 7), 2),
        &ends(&[10, 20, 30, 40, 50, 60, 70]),
        LENGTHS,
    );
    let backward = simulate(
        Scheduler::with_shape(policy(1000, 10, 7), 2),
        &ends(&[70, 60, 50, 40, 30, 20, 10]),
        LENGTHS,
    );
    assert_eq!(shape(&forward), shape(&backward), "one tree at any timing");
    let layers: Vec<u32> = shape(&forward).iter().map(|j| j.1).collect();
    let count = |l: u32| layers.iter().filter(|&&x| x == l).count();
    assert_eq!((count(2), count(3), count(4)), (3, 2, 1));
    assert_eq!(forward.s.graph().node(forward.top()).unwrap().layer, 4);
    holds_the_tree(&forward, 7);
    holds_the_tree(&backward, 7);

    let x = Stub {
        memory: 10,
        batches: 3,
        class: Class::N20,
        opens: vec![(1, 1), (2, 2), (3, 0)],
        end: 4,
    };
    let t = simulate(
        Scheduler::with_shape(policy(1000, 10, 7), 2),
        &[one(10, 5), x, one(10, 5)],
        LENGTHS,
    );
    let unit = |block, batch| Unit { block, batch };
    let closing: Vec<_> = t
        .joins()
        .into_iter()
        .filter(|j| matches!(&j.2, Job::Join { closes, .. } if !closes.is_empty()))
        .collect();
    assert_eq!(closing.len(), 1, "X closes once");
    let Job::Join {
        layer,
        children,
        closes,
        ..
    } = &closing[0].2
    else {
        unreachable!()
    };
    assert_eq!(*layer, 3);
    assert_eq!(
        closes,
        &[Closing {
            block: 1,
            first: 0,
            last: 1
        }]
    );
    let g = t.s.graph();
    let spans: Vec<_> = children.iter().map(|&c| g.node(c).unwrap().span).collect();
    assert_eq!(
        spans,
        [(unit(0, 0), unit(1, 0)), (unit(1, 1), unit(1, 2))],
        "[A, X0] and [X1, X2]"
    );
    let top = g.node(t.top()).unwrap();
    assert_eq!(top.layer, 4);
    holds_the_tree(&t, 3);
}

/// A capacity of a join below layer `.0`, and of every leaf.
struct Below(u32);

impl Fit for Below {
    fn leaf(&mut self, _: Class, _: &Leaf) -> bool {
        true
    }

    fn join(&mut self, _: Class, layer: u32, _: &[JobId], _: &[Closing]) -> bool {
        layer < self.0
    }
}

/// **A fixed tree that cannot progress is refused** (`docs/spec/orchestration.md`
/// §6): under `with_shape(2)`, four blocks' leaves joined in pairs, and a
/// capacity that holds no join of the pairs. Passing them up changes
/// nothing a join of them holds, so the scheduler refuses, `NoProgress`,
/// once the pairs have ended, where it passed them up level after level
/// without returning. Two blocks and no join at all, the same at level 2.
#[test]
fn a_fixed_tree_that_cannot_progress_is_refused() {
    let blocks: Vec<Stub> = (0..4).map(|_| one(10, 10)).collect();
    let shape = || Scheduler::with_shape(policy(1000, 10, 7), 2);
    let refused = run(shape(), &blocks, LENGTHS, &mut Below(3)).err();
    assert_eq!(
        refused,
        Some((30, ScheduleError::NoProgress { level: 3 })),
        "when the pairs have ended"
    );
    let refused = run(shape(), &blocks[..2], LENGTHS, &mut Below(2)).err();
    assert_eq!(refused, Some((20, ScheduleError::NoProgress { level: 2 })));
}

/// The top's layer at most, for `m` leaves (`docs/spec/orchestration.md`
/// §3.1, "Depth"): `1 + ⌊log₂ m⌋` for a balanced join, every join before
/// the end, and one more for each round at the end, `⌈log₂ m⌉` at most.
fn depth_bound(m: u64) -> u32 {
    1 + m.ilog2() + m.next_power_of_two().ilog2()
}

/// What the depth rule leaves of a run of `m` blocks, a leaf each: every
/// join started before the last leaf ended balanced, its weight at least
/// `2^(ℓ−1)` at its layer `ℓ`; the top's weight every leaf and its layer
/// within [`depth_bound`]; the tree whole. Answers the top's layer.
fn holds_the_depth(t: &Trace, m: usize) -> u32 {
    let g = t.s.graph();
    let leaves = t.picked(|j| matches!(j, Job::Leaf { .. }));
    assert_eq!(leaves.len(), m, "a leaf a block");
    let last = leaves.iter().map(|l| t.ends[&l.1]).max().expect("leaves");
    for (at, id, _) in t.joins() {
        let n = g.node(id).expect("a node");
        assert!(
            at >= last || n.layer <= 1 + n.leaves.ilog2(),
            "join {id:?} at {at}, before the end, is balanced"
        );
    }
    let top = g.node(t.top()).expect("the top");
    assert_eq!(top.leaves, m as u64, "the top's weight");
    assert!(
        top.layer <= depth_bound(m as u64),
        "{m} leaves: layer {} above {}",
        top.layer,
        depth_bound(m as u64)
    );
    holds_the_tree(t, m);
    top.layer
}

/// **Depth grows with the log of the leaves** (`docs/spec/orchestration.md`
/// §3.1, "Depth"): 1,526 blocks of one batch, a leaf each, fan-in 7 and
/// memory for one job at a time, where a full join of a node and six leaves
/// once added a layer every six leaves, layer 256 at the 1,526th leaf; and
/// 600 blocks ending one by one with memory for all, where an idle worker
/// once joined each leaf to the proof before it, a layer a leaf. Both stay
/// within `1 + ⌊log₂ M⌋ + ⌈log₂ M⌉`, 22 and 20, every join before the end
/// balanced; the first ends at layer 13 in as many joins, 255, as before.
#[test]
fn depth_grows_with_the_log_of_the_leaves() {
    let blocks: Vec<Stub> = (0..1526).map(|_| one(10, 10)).collect();
    let t = simulate(Scheduler::new(policy(10, 10, 7)), &blocks, LENGTHS);
    assert_eq!(depth_bound(1526), 22);
    assert_eq!(holds_the_depth(&t, 1526), 13);
    assert_eq!(t.joins().len(), 255, "full joins of seven, as before");

    let blocks: Vec<Stub> = (0..600).map(|b| one(10, 10 * (b + 1))).collect();
    let t = simulate(Scheduler::new(policy(1 << 40, 10, 7)), &blocks, LENGTHS);
    assert_eq!(depth_bound(600), 20);
    holds_the_depth(&t, 600);
}

/// A capacity under which the only tree is a chain, a join of two, the
/// first the leaf of block 0 (`first`) or a join, the second a leaf: a
/// join of two leaves at layer 2 only if the first is `first`, every join
/// above it of two; a leaf of one block.
struct Chain {
    first: JobId,
}

impl Fit for Chain {
    fn leaf(&mut self, _: Class, leaf: &Leaf) -> bool {
        matches!(leaf, Leaf::Blocks(bs) if bs.len() == 1)
    }

    fn join(&mut self, _: Class, layer: u32, children: &[JobId], _: &[Closing]) -> bool {
        children.len() == 2 && (layer > 2 || children[0] == self.first)
    }
}

/// **A join above layer 255 is refused** (`docs/spec/orchestration.md`
/// §3.1, "Depth"): blocks of one batch ending together, under a capacity
/// that holds only a chain. Only `[A, B]` is balanced, so the chain forms
/// at the end, a join a round: 255 blocks end in a top at layer 255, which
/// a node takes, and 256 need a join at layer 256, which the scheduler
/// refuses, `Layer`.
#[test]
fn a_join_above_layer_255_is_refused() {
    let blocks = |n: usize| -> Vec<Stub> { (0..n).map(|_| one(10, 10)).collect() };
    // The blocks are the first jobs, and block 0's leaf the next.
    let chain = |n: usize| Chain { first: JobId(n) };
    let s = || Scheduler::new(policy(1000, 10, 7));
    let t = simulate_with(s(), &blocks(255), LENGTHS, &mut chain(255));
    assert_eq!(t.s.graph().node(t.top()).expect("the top").layer, 255);
    holds_the_tree(&t, 255);
    let refused = run(s(), &blocks(256), LENGTHS, &mut chain(256)).err();
    assert_eq!(
        refused.map(|r| r.1),
        Some(ScheduleError::Layer { layer: 256 })
    );
}
