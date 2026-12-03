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
    ClassPolicy, Closing, Edge, Fit, Job, JobId, Leaf, Policy, ScheduleError, Scheduler, State,
    Unbounded, Unit,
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

/// **A refused job's promise is freed** (`docs/spec/orchestration.md` §4,
/// "Failure"): under `pinned(6)` on a budget of 100, `N20`'s node job at
/// 150, a block of 150 starts alone, all 100 promised, and a block of 30
/// waits. Refused as it starts, `Capacity`, the first ends at once, as
/// `tree::prove` ends it: nothing is promised and nothing runs, so no
/// reservation outlives it, and the second would start whole. The second's
/// leaf, of `N20`, starts alone in the same way, all 100 promised, and its
/// refusal frees all of it too.
#[test]
fn a_refused_jobs_promise_is_freed() {
    let mut s = Scheduler::pinned(costly_n20(100), 6);
    let (first, second) = (s.submit(150), s.submit(30));
    s.close();
    let ids =
        |started: Vec<tree::Started>| -> Vec<JobId> { started.iter().map(|x| x.id).collect() };
    assert_eq!(ids(s.start(&mut Unbounded).expect("admits")), [first]);
    assert_eq!((s.graph().memory(first), s.free()), (100, 0), "alone");
    assert!(s.start(&mut Unbounded).expect("admits").is_empty());

    s.done(first);
    assert_eq!((s.free(), s.running()), (100, 0), "nothing promised");
    assert_eq!(ids(s.start(&mut Unbounded).expect("admits")), [second]);
    s.opened(1, 0, 1, Class::N20);
    s.done(second);
    let started = s.start(&mut Unbounded).expect("admits");
    let leaf = started[0].id;
    assert!(matches!(started[0].job, Job::Leaf { .. }));
    assert_eq!((s.graph().memory(leaf), s.free()), (100, 0), "alone");
    s.done(leaf);
    assert_eq!((s.free(), s.running()), (100, 0), "nothing promised");
}

/// The ids of the jobs `start` admitted, in order.
fn ids(started: Vec<tree::Started>) -> Vec<JobId> {
    started.iter().map(|x| x.id).collect()
}

/// **A block's promise grows from the memory not yet promised**
/// (`docs/spec/orchestration.md` §4, "A need above the promise"): under
/// `pinned(6)` on a budget of 100, blocks of 40 and 30 start together, 30
/// free, and a block of 150 waits. The first grows to 60, taking 20 of it;
/// to 75 would take 15 of the 10 left, and changes nothing; to 50, within
/// its promise already, holds and lowers nothing. A job that does not run
/// never grows. Its end frees the 60 it grew to. The third, past the
/// budget, starts alone once nothing runs, all 100 promised it, and grows no
/// further: what is promised never passes the budget.
#[test]
fn a_blocks_promise_grows_from_the_memory_not_yet_promised() {
    let mut s = Scheduler::pinned(costly_n20(100), 6);
    let (first, second, third) = (s.submit(40), s.submit(30), s.submit(150));
    s.close();
    assert_eq!(
        ids(s.start(&mut Unbounded).expect("admits")),
        [first, second]
    );
    assert_eq!(s.free(), 30);

    assert!(s.grow(first, 60));
    assert_eq!((s.graph().memory(first), s.free()), (60, 10));
    assert!(!s.grow(first, 75), "15 more, past the 10 free");
    assert_eq!((s.graph().memory(first), s.free()), (60, 10), "unchanged");
    assert!(s.grow(first, 50), "held already");
    assert_eq!(s.graph().memory(first), 60, "never lowered");
    assert!(!s.grow(third, 40), "a job that does not run");
    assert_eq!(s.graph().memory(third), 150);

    s.done(first);
    assert_eq!(s.free(), 70, "the 60 it grew to freed");
    assert!(s.start(&mut Unbounded).expect("admits").is_empty());
    s.done(second);
    assert_eq!(ids(s.start(&mut Unbounded).expect("admits")), [third]);
    assert_eq!((s.graph().memory(third), s.free()), (100, 0), "alone");
    assert!(!s.grow(third, 101), "never past the budget");
    assert!(s.grow(third, 100));
    s.done(third);
    assert_eq!((s.free(), s.running()), (100, 0), "nothing promised");
}

/// **A requeued block is admitted again under its new estimate**
/// (`docs/spec/orchestration.md` §4, "A need above the promise"): under
/// `pinned(6)` on a budget of 100, blocks of 40 and 30 start, and a third of
/// 50 waits. The second, its plan needing more than the 30 free beside its
/// own, is requeued at 65: its 30 freed and itself ready, it is not admitted
/// beside the first, 65 past the 60 free, and the third, which fits, starts.
/// Once the first ends, 50 are free, and it still waits; once the third
/// ends, it starts again, all 65 promised. Requeued again at 150, past the
/// budget, it starts only when nothing runs, all 100 promised, as any block
/// does.
#[test]
fn a_requeued_block_is_admitted_again_under_its_new_estimate() {
    let mut s = Scheduler::pinned(costly_n20(100), 6);
    let (first, second, third) = (s.submit(40), s.submit(30), s.submit(50));
    s.close();
    assert_eq!(
        ids(s.start(&mut Unbounded).expect("admits")),
        [first, second]
    );

    s.requeue(second, 65);
    assert_eq!(s.graph().state(second), State::Ready);
    assert_eq!(s.graph().memory(second), 65, "its new estimate");
    assert_eq!((s.free(), s.running()), (60, 1), "its promise freed");
    let started = s.start(&mut Unbounded).expect("admits");
    assert_eq!(ids(started), [third], "the third fits, the second does not");
    s.done(first);
    assert!(
        s.start(&mut Unbounded).expect("admits").is_empty(),
        "65 of 50"
    );
    s.done(third);
    let again = tree::Started {
        id: second,
        job: Job::Block(1),
        memory: 65,
    };
    assert_eq!(s.start(&mut Unbounded).expect("admits"), [again]);
    assert_eq!(s.free(), 35);

    s.requeue(second, 150);
    let alone = tree::Started {
        id: second,
        job: Job::Block(1),
        memory: 100,
    };
    assert_eq!(s.start(&mut Unbounded).expect("admits"), [alone], "alone");
    s.done(second);
    assert_eq!((s.free(), s.running()), (100, 0));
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

// ---------------------------------------------------------------------------
// The pinned tree (`docs/spec/orchestration.md` §6)
// ---------------------------------------------------------------------------

/// A node job as a plan names it, which a `JobId`, made in the order a
/// run's timing gives, cannot: a leaf's class and what it verifies, or a
/// join's class, layer, its children's spans in order and its closings.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Planned {
    Leaf(Class, Leaf),
    Join {
        class: Class,
        layer: u32,
        children: Vec<(Unit, Unit)>,
        closes: Vec<Closing>,
    },
}

/// The tree a run made, each node job at its span, in order: what `pinned`
/// fixes. A span names one node job of a tree, a join's covering two units
/// or more.
fn plan(t: &Trace) -> Vec<((Unit, Unit), Planned)> {
    let g = t.s.graph();
    let span = |id: JobId| g.node(id).expect("a node").span;
    let mut out: Vec<_> = g
        .jobs()
        .filter_map(|(id, job)| {
            let planned = match job {
                Job::Leaf { class, leaf } => Planned::Leaf(*class, leaf.clone()),
                Job::Join {
                    class,
                    layer,
                    children,
                    closes,
                } => Planned::Join {
                    class: *class,
                    layer: *layer,
                    children: children.iter().map(|&c| span(c)).collect(),
                    closes: closes.clone(),
                },
                Job::Block(_) | Job::Final(_) => return None,
            };
            Some((span(id), planned))
        })
        .collect();
    out.sort_by_key(|(span, _)| *span);
    out
}

/// A plan's joins, in order: each one's class, layer, number of children
/// and closings.
fn plan_joins(plan: &[((Unit, Unit), Planned)]) -> Vec<(Class, u32, usize, Vec<Closing>)> {
    plan.iter()
        .filter_map(|(_, p)| match p {
            Planned::Join {
                class,
                layer,
                children,
                closes,
            } => Some((*class, *layer, children.len(), closes.clone())),
            Planned::Leaf(..) => None,
        })
        .collect()
}

/// When a block's batches open, from its start: in batch order, batch 0
/// last as a statement of several batches opens it, or all at its end.
#[derive(Clone, Copy, Debug)]
enum Opens {
    InOrder,
    ZeroLast,
    Together,
}

/// The mixed workload's blocks, each its batch count: blocks of one batch,
/// and blocks of two or three, each closed by a join.
const MIXED: [usize; 12] = [3, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2];

/// The mixed workload: block `b` of [`MIXED`]`[b]` batches, at 10 a block
/// job, ending `ends[b]` after it starts, its batches opening by `opens`;
/// block 7's leaves `N22`'s, which it closes in, every other's `N20`'s.
fn mixed(ends: &[u64], opens: Opens) -> Vec<Stub> {
    MIXED
        .iter()
        .zip(ends)
        .enumerate()
        .map(|(b, (&n, &end))| {
            let n64 = n as u64;
            let opens = (0..n)
                .map(|k| {
                    let k64 = k as u64;
                    let at = match opens {
                        Opens::InOrder => end * (k64 + 1) / n64,
                        Opens::ZeroLast if k == 0 => end,
                        Opens::ZeroLast => end * k64 / n64,
                        Opens::Together => end,
                    };
                    (at, k)
                })
                .collect();
            Stub {
                memory: 10,
                batches: n,
                class: if b == 7 { Class::N22 } else { Class::N20 },
                opens,
                end,
            }
        })
        .collect()
}

/// `N20` at 40 a node job and fan-in 4, `N22` at 60 and fan-in 6, on a
/// machine of `machine`.
fn two_classes(machine: u64) -> Policy {
    Policy {
        memory: machine,
        classes: vec![
            ClassPolicy {
                class: Class::N20,
                memory: 40,
                fan_in: 4,
            },
            ClassPolicy {
                class: Class::N22,
                memory: 60,
                fan_in: 6,
            },
        ],
    }
}

/// **A pinned tree is the same at any timing, on any machine**
/// (`docs/spec/orchestration.md` §6): the mixed workload, twelve blocks of
/// which four are closed by joins, under `pinned(6)`, `N20`'s fan-in 4 and
/// `N22`'s 6. Its blocks ending in order, reversed, shuffled or all at
/// once, their batches opening in order, batch 0 last or together, on
/// machines of 1000, 100, 50 (below `N22`'s node job) and 30 (below every
/// class's), at five pairs of node job lengths: one plan, a leaf a unit and
/// five joins. `N20` closes block 0 in a join of four, its own fan-in; the
/// six proofs after it, which close no block, are `N22`'s, `N20`'s fan-in
/// short of them; block 7's last segment, cut from the claims after
/// it, is passed up and closed with the rest in `N22`, its leaves' class,
/// at the top. The eager scheduler on the same inputs, where the machine
/// affords both classes, makes a tree of its own at each timing, sharing a
/// leaf where blocks end together.
#[test]
fn a_pinned_tree_is_the_same_at_any_timing_on_any_machine() {
    let forward: Vec<u64> = (1..=12).map(|b| 10 * b).collect();
    let reversed: Vec<u64> = forward.iter().rev().copied().collect();
    let together = vec![10; 12];
    let shuffled = vec![70, 20, 110, 40, 10, 90, 30, 120, 60, 100, 50, 80];
    let runs: [(&[u64], Opens, u64, Lengths); 7] = [
        (&forward, Opens::InOrder, 1000, LENGTHS),
        (&reversed, Opens::ZeroLast, 1000, LENGTHS),
        (&together, Opens::Together, 1000, LENGTHS),
        (
            &shuffled,
            Opens::ZeroLast,
            100,
            Lengths { leaf: 3, join: 25 },
        ),
        (
            &reversed,
            Opens::Together,
            1000,
            Lengths { leaf: 40, join: 1 },
        ),
        (&shuffled, Opens::InOrder, 50, Lengths { leaf: 17, join: 2 }),
        (&forward, Opens::ZeroLast, 30, Lengths { leaf: 1, join: 40 }),
    ];
    let plans: Vec<_> = runs
        .iter()
        .map(|&(ends, opens, machine, lengths)| {
            let s = Scheduler::pinned(two_classes(machine), 6);
            let t = simulate(s, &mixed(ends, opens), lengths);
            holds_the_tree(&t, 12);
            plan(&t)
        })
        .collect();
    for (i, p) in plans.iter().enumerate() {
        assert_eq!(*p, plans[0], "run {i}: the plan of run 0");
    }

    let u = |block, batch| Unit { block, batch };
    let at = |block, batch| (u(block, batch), u(block, batch));
    let leaves: Vec<_> = MIXED
        .iter()
        .enumerate()
        .flat_map(|(b, &n)| {
            (0..n).map(move |k| {
                let class = if b == 7 { Class::N22 } else { Class::N20 };
                let leaf = match n {
                    1 => Leaf::Blocks(vec![b]),
                    _ => Leaf::Batch(u(b, k)),
                };
                (at(b, k), Planned::Leaf(class, leaf))
            })
        })
        .collect();
    let (found, joins): (Vec<_>, Vec<_>) = plans[0]
        .iter()
        .cloned()
        .partition(|(_, p)| matches!(p, Planned::Leaf(..)));
    assert_eq!(
        found, leaves,
        "a leaf a unit, of its route's class, never shared"
    );
    let join = |class, layer, children, closes| Planned::Join {
        class,
        layer,
        children,
        closes,
    };
    let closing = |block, first, last| vec![Closing { block, first, last }];
    let (n20, n22) = (Class::N20, Class::N22);
    assert_eq!(
        joins,
        [
            (
                (u(0, 0), u(1, 0)),
                join(
                    n20,
                    2,
                    vec![at(0, 0), at(0, 1), at(0, 2), at(1, 0)],
                    closing(0, 0, 2)
                ),
            ),
            (
                (u(0, 0), u(11, 1)),
                join(
                    n22,
                    3,
                    vec![
                        (u(0, 0), u(1, 0)),
                        (u(2, 0), u(7, 0)),
                        at(7, 1),
                        (u(8, 0), u(9, 2)),
                        (u(10, 0), u(11, 1)),
                    ],
                    closing(7, 1, 2),
                ),
            ),
            (
                (u(2, 0), u(7, 0)),
                join(n22, 2, (2..=7).map(|b| at(b, 0)).collect(), Vec::new()),
            ),
            (
                (u(8, 0), u(9, 2)),
                join(
                    n20,
                    2,
                    vec![at(8, 0), at(9, 0), at(9, 1), at(9, 2)],
                    closing(9, 1, 3)
                ),
            ),
            (
                (u(10, 0), u(11, 1)),
                join(
                    n20,
                    2,
                    vec![at(10, 0), at(11, 0), at(11, 1)],
                    closing(11, 1, 2)
                ),
            ),
        ],
        "the joins, the top among them"
    );

    // The eager scheduler where the machine affords both classes: its tree
    // follows the timing, and blocks ending together share a leaf.
    let eager: Vec<_> = runs
        .iter()
        .filter(|r| r.2 >= 60)
        .map(|&(ends, opens, machine, lengths)| {
            let t = simulate(
                Scheduler::new(two_classes(machine)),
                &mixed(ends, opens),
                lengths,
            );
            holds_the_tree(&t, 12);
            plan(&t)
        })
        .collect();
    assert_eq!(eager.len(), 5);
    for (i, p) in eager.iter().enumerate() {
        assert_ne!(*p, plans[0], "eager run {i}: not the pinned plan");
        for q in &eager[..i] {
            assert_ne!(p, q, "eager run {i}: a tree of its own");
        }
    }
    assert!(
        eager[2]
            .iter()
            .any(|(_, p)| matches!(p, Planned::Leaf(_, Leaf::Blocks(bs)) if bs.len() > 1)),
        "a leaf shared by blocks ending together"
    );
}

/// A capacity of at most `n20` children an `N20` join, and of every other
/// join and every leaf.
struct N20Most {
    n20: usize,
}

impl Fit for N20Most {
    fn leaf(&mut self, _: Class, _: &Leaf) -> bool {
        true
    }

    fn join(&mut self, class: Class, _: u32, children: &[JobId], _: &[Closing]) -> bool {
        class != Class::N20 || children.len() <= self.n20
    }
}

/// `N20` at 150 a node job and `N22` at 50, each of fan-in 6, on a machine
/// of `machine`.
fn costly_n20(machine: u64) -> Policy {
    Policy {
        memory: machine,
        classes: vec![
            ClassPolicy {
                class: Class::N20,
                memory: 150,
                fan_in: 6,
            },
            ClassPolicy {
                class: Class::N22,
                memory: 50,
                fan_in: 6,
            },
        ],
    }
}

/// Whether job `id` ran alone: no other job ran while it did.
fn ran_alone(t: &Trace, id: JobId) -> bool {
    let (start, end) = (t.start(id), t.ends[&id]);
    t.starts
        .iter()
        .all(|s| s.1 == id || t.ends[&s.1] <= start || end <= s.0)
}

/// **`pinned` asks no class to be affordable** (`docs/spec/orchestration.md`
/// §3.1, §6): `N20`'s node job at 150 on a machine of 100, `N22`'s at 50,
/// each of fan-in 6; blocks `A`, `X` in three batches and six of one batch.
/// Under `pinned(6)` every join is `N20`'s, the smallest class, `X`'s
/// closing among them, and every `N20` job starts when nothing runs, all
/// 100 promised it; where `N20`'s capacity holds four children, `X` closes
/// in an `N20` join of four and the six proofs after it, which `N20` does
/// not hold, are `N22`'s. `with_shape(6)`, whose classes are the ones the
/// machine affords, makes `pinned`'s tree on a machine of 1000, and on this
/// one cannot close `X`: it refuses, `NoProgress`.
#[test]
fn pinned_asks_no_class_to_be_affordable() {
    let x = Stub {
        memory: 10,
        batches: 3,
        class: Class::N20,
        opens: vec![(3, 0), (6, 1), (9, 2)],
        end: 10,
    };
    let mut blocks = vec![one(10, 10), x];
    blocks.extend((0..6).map(|_| one(10, 10)));
    let closing = |block, first, last| vec![Closing { block, first, last }];

    let t = simulate(Scheduler::pinned(costly_n20(100), 6), &blocks, LENGTHS);
    holds_the_tree(&t, 8);
    let pinned = plan(&t);
    assert_eq!(
        plan_joins(&pinned),
        [
            (Class::N20, 2, 6, closing(1, 1, 3)),
            (Class::N20, 3, 2, Vec::new()),
            (Class::N20, 2, 4, Vec::new()),
        ],
        "[A, X, B, C], the top and [D … G], all N20's"
    );
    let g = t.s.graph();
    for (_, id, job) in &t.starts {
        if job.class() == Some(Class::N20) {
            assert!(ran_alone(&t, *id), "{job:?} alone");
            assert_eq!(g.memory(*id), 100, "{job:?}: all of it promised");
        }
    }

    let t = simulate_with(
        Scheduler::pinned(costly_n20(100), 6),
        &blocks,
        LENGTHS,
        &mut N20Most { n20: 4 },
    );
    holds_the_tree(&t, 8);
    assert_eq!(
        plan_joins(&plan(&t)),
        [
            (Class::N20, 2, 4, closing(1, 1, 3)),
            (Class::N20, 3, 2, Vec::new()),
            (Class::N22, 2, 6, Vec::new()),
        ],
        "[A, X] and the top in N20, [B … G] in N22"
    );

    let t = simulate(Scheduler::with_shape(costly_n20(1000), 6), &blocks, LENGTHS);
    assert_eq!(plan(&t), pinned, "with_shape where the machine affords N20");
    let refused = run(
        Scheduler::with_shape(costly_n20(100), 6),
        &blocks,
        LENGTHS,
        &mut Unbounded,
    )
    .err();
    assert!(
        matches!(refused, Some((_, ScheduleError::NoProgress { .. }))),
        "with_shape where it does not: {refused:?}"
    );
}

/// **No join above `max_children`, nor above its class's fan-in**
/// (`docs/spec/orchestration.md` §6): sixteen blocks of one batch and one
/// class of fan-in 9 under `pinned(4)`: four joins of four and the top over
/// them, at layer 3. `N20` of fan-in 3 beside `N22` of 9 under `pinned(6)`,
/// a block `X` in four batches, then thirteen of one batch: `N22`'s joins
/// take six, its fan-in past `max_children`, and `N20`'s three at most. `X`
/// closes in `N20`, so its first three segments are joined there, the
/// fourth, cut from the claims after it, is passed up, and `N20` closes `X`
/// over those two and the next six blocks' join.
#[test]
fn no_join_above_max_children_nor_its_class_fan_in() {
    let blocks: Vec<Stub> = (0..16).map(|b| one(10, 10 * (b + 1))).collect();
    let t = simulate(Scheduler::pinned(policy(1000, 10, 9), 4), &blocks, LENGTHS);
    holds_the_tree(&t, 16);
    let joins = plan_joins(&plan(&t));
    assert_eq!(joins.len(), 5);
    assert!(joins.iter().all(|j| j.2 == 4), "four children each");
    assert_eq!(t.s.graph().node(t.top()).expect("the top").layer, 3);

    let x = Stub {
        memory: 10,
        batches: 4,
        class: Class::N20,
        opens: vec![(2, 0), (4, 1), (6, 2), (8, 3)],
        end: 10,
    };
    let mut blocks = vec![x];
    blocks.extend((0..13).map(|b| one(10, 10 + b)));
    let policy = Policy {
        memory: 1000,
        classes: vec![
            ClassPolicy {
                class: Class::N20,
                memory: 10,
                fan_in: 3,
            },
            ClassPolicy {
                class: Class::N22,
                memory: 10,
                fan_in: 9,
            },
        ],
    };
    let t = simulate(Scheduler::pinned(policy, 6), &blocks, LENGTHS);
    holds_the_tree(&t, 14);
    let closing = |block, first, last| vec![Closing { block, first, last }];
    assert_eq!(
        plan_joins(&plan(&t)),
        [
            (Class::N20, 2, 3, Vec::new()),
            (Class::N20, 3, 3, closing(0, 0, 1)),
            (Class::N20, 4, 2, Vec::new()),
            (Class::N22, 2, 6, Vec::new()),
            (Class::N22, 2, 6, Vec::new()),
            (Class::N20, 3, 2, Vec::new()),
        ],
        "[X0 … X2], [X, B … G], the top, [B … G], [H … M], [H … N]"
    );
}

/// `⌈log_f m⌉`: the levels a fixed tree at fan-in `f` stacks over `m`
/// leaves, a level's proofs joined `f` at a time.
fn levels_over(f: usize, m: usize) -> u32 {
    let (mut levels, mut covered) = (0, 1);
    while covered < m {
        covered *= f;
        levels += 1;
    }
    levels
}

/// **A pinned tree's depth is `1 + ⌈log_F M⌉`** (`docs/spec/orchestration.md`
/// §3.1, "The top", §6): `M` blocks of one batch, a leaf each, at
/// `max_children` `F` of 2, 3 and 6, the class's fan-in 6 or more, reach a
/// top at layer `1 + ⌈log_F M⌉`; 1,526 at 6 on a machine of one job at a
/// time at layer 6, where the eager tree's top is at 13. Where the order
/// cuts a group it can be more: `A`, `X` in two batches and `B` at 2, four
/// leaves, reach layer 4, `X`'s last segment cut from `B`'s claim and passed
/// up.
#[test]
fn a_pinned_trees_depth_is_the_log_of_its_leaves() {
    for f in [2, 3, 6] {
        for m in [1, 2, 3, 5, 6, 7, 36, 37, 100] {
            let blocks: Vec<Stub> = (0..m).map(|b| one(10, 10 + b as u64 % 7)).collect();
            let t = simulate(
                Scheduler::pinned(policy(1 << 40, 10, 6), f),
                &blocks,
                LENGTHS,
            );
            holds_the_tree(&t, m);
            let top = t.s.graph().node(t.top()).expect("the top").layer;
            assert_eq!(top, 1 + levels_over(f, m), "{m} leaves at {f}");
        }
    }
    let blocks: Vec<Stub> = (0..1526).map(|_| one(10, 10)).collect();
    let t = simulate(Scheduler::pinned(policy(10, 10, 7), 6), &blocks, LENGTHS);
    holds_the_tree(&t, 1526);
    assert_eq!(t.s.graph().node(t.top()).expect("the top").layer, 6);

    let x = Stub {
        memory: 10,
        batches: 2,
        class: Class::N20,
        opens: vec![(1, 0), (2, 1)],
        end: 3,
    };
    let t = simulate(
        Scheduler::pinned(policy(1000, 10, 7), 2),
        &[one(10, 5), x, one(10, 5)],
        LENGTHS,
    );
    holds_the_tree(&t, 3);
    let g = t.s.graph();
    let x1 = t.leaf(Unit { block: 1, batch: 1 });
    assert!(
        t.joins().iter().all(|j| !matches!(
            &j.2,
            Job::Join { children, .. } if children.len() == 2 && children[0] == x1
        )),
        "[X1, B] never joined"
    );
    assert_eq!(
        g.node(t.top()).expect("the top").layer,
        4,
        "1 + ⌈log₂ 4⌉ + 1"
    );
}

/// **A pinned tree that cannot progress is refused**
/// (`docs/spec/orchestration.md` §6): as under `with_shape`, four blocks'
/// leaves joined in pairs under `pinned(2)` and a capacity that holds no
/// join of the pairs are refused, `NoProgress`, once the pairs have ended;
/// two blocks and no join at all, at level 2.
#[test]
fn a_pinned_tree_that_cannot_progress_is_refused() {
    let blocks: Vec<Stub> = (0..4).map(|_| one(10, 10)).collect();
    let pinned = || Scheduler::pinned(policy(1000, 10, 7), 2);
    let refused = run(pinned(), &blocks, LENGTHS, &mut Below(3)).err();
    assert_eq!(refused, Some((30, ScheduleError::NoProgress { level: 3 })));
    let refused = run(pinned(), &blocks[..2], LENGTHS, &mut Below(2)).err();
    assert_eq!(refused, Some((20, ScheduleError::NoProgress { level: 2 })));
}

/// **A pinned join above layer 255 is refused** (`docs/spec/orchestration.md`
/// §3.1, "Depth", §6): blocks of one batch under `pinned(2)` and a capacity
/// that holds only a chain ([`Chain`]): the chain forms a level a join, 255
/// blocks end in a top at layer 255, and 256 need a join at layer 256,
/// which the scheduler refuses, `Layer`.
#[test]
fn a_pinned_join_above_layer_255_is_refused() {
    let blocks = |n: usize| -> Vec<Stub> { (0..n).map(|_| one(10, 10)).collect() };
    // The blocks are the first jobs, and block 0's leaf the next.
    let chain = |n: usize| Chain { first: JobId(n) };
    let s = || Scheduler::pinned(policy(1000, 10, 7), 2);
    let t = simulate_with(s(), &blocks(255), LENGTHS, &mut chain(255));
    assert_eq!(t.s.graph().node(t.top()).expect("the top").layer, 255);
    holds_the_tree(&t, 255);
    let refused = run(s(), &blocks(256), LENGTHS, &mut chain(256)).err();
    assert_eq!(
        refused.map(|r| r.1),
        Some(ScheduleError::Layer { layer: 256 })
    );
}

/// **A pinned group waits for no more than a class joins**
/// (`docs/spec/orchestration.md` §6): eight blocks of one batch ending one
/// by one under `pinned(6)`, every class's fan-in 4. A group is four
/// proofs, the most a class joins, so the first join, of the first four
/// leaves, starts as the fourth ends, not once a sixth exists; joins of
/// four, then the top over two. `with_shape(6)`, whose group is six, starts
/// the same join as the sixth leaf ends.
#[test]
fn a_pinned_group_waits_for_no_more_than_a_class_joins() {
    let policy = Policy {
        memory: 1000,
        classes: vec![
            ClassPolicy {
                class: Class::N20,
                memory: 10,
                fan_in: 4,
            },
            ClassPolicy {
                class: Class::N22,
                memory: 10,
                fan_in: 4,
            },
        ],
    };
    let blocks: Vec<Stub> = (0..8).map(|b| one(10, 10 * (b + 1))).collect();
    let first = |t: &Trace| -> (u64, Vec<JobId>, Vec<JobId>) {
        let leaf = |b| t.leaf(Unit { block: b, batch: 0 });
        let joins = t.joins();
        let Job::Join { children, .. } = &joins[0].2 else {
            unreachable!()
        };
        (joins[0].0, children.clone(), (0..8).map(leaf).collect())
    };

    let t = simulate(Scheduler::pinned(policy.clone(), 6), &blocks, LENGTHS);
    holds_the_tree(&t, 8);
    let (at, children, leaves) = first(&t);
    assert_eq!(children, leaves[..4], "the first four leaves");
    assert_eq!(at, t.ends[&leaves[3]], "as the fourth leaf ends");
    assert!(at < t.ends[&leaves[5]], "before the sixth does");
    let sizes: Vec<usize> = plan_joins(&plan(&t)).iter().map(|j| j.2).collect();
    assert_eq!(sizes, [4, 2, 4], "[A … D], the top, [E … H]");

    let t = simulate(Scheduler::with_shape(policy, 6), &blocks, LENGTHS);
    let (at, children, leaves) = first(&t);
    assert_eq!(children, leaves[..4]);
    assert_eq!(at, t.ends[&leaves[5]], "with_shape: as the sixth leaf ends");
}
