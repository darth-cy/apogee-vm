//! **Eager openings**: an opening batch is opened as soon as its own shards
//! are proved, beside the shards still being proved, one opening at a time.
//! `docs/spec/streaming.md` §2, §5, §6.
//!
//! Both paths prove shards out of statement order — the streaming path in
//! fill order, the archived one as rayon schedules it — and a batch is a range
//! of statement order, so a batch closes when the last of its shards is
//! placed, whichever that is. [`Eager`] counts each batch's shards down. The
//! caller that places a batch's last shard opens it, unless another opening
//! is running; then the caller running that one opens it next, lowest batch
//! first. So no placing waits for an opening, and at most one runs: the
//! memory is the shards in flight, the held shards and one batch's tables.
//!
//! Nothing a proof reads depends on when a batch is opened: its transcript is
//! its own (`docs/spec/proof.md` §5.2), and [`Eager::finish`] gives the
//! openings in batch order, which is all the wire asks.
//!
//! **Under a held cap** it is also what admits pass 2's claims
//! (`docs/spec/streaming.md` §2, "The held cap"): each claimed shard is
//! reserved at its held bound until its batch's opening ends, and
//! [`Eager::reserve`] refuses a claim the cap does not hold while a batch is
//! **closing** — every shard of it claimed, its opening not ended — which
//! is released without another claim, so [`Eager::wait`] ends. With no batch
//! closing every claim is admitted: a wait then would never end, and the cap
//! at least the floor ([`crate::held_floor_of`]) holds that claim anyway.
//!
//! Its lock guards the counts alone. It is never held while an opening runs or
//! a shard is proved, and never held while another lock is taken: the
//! streaming pipeline takes it inside its own to reserve a claim, and nothing
//! takes the two the other way, so they cannot deadlock
//! (`docs/spec/streaming.md` §5). A wait waits under it alone.

use std::collections::BTreeSet;
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Instant;

/// What the openings measured.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Measured {
    /// The most bytes held at once: placed shards whose batch's opening had
    /// not ended.
    pub(crate) held_peak: u64,
    /// How many claims the held cap refused ([`Eager::reserve`]).
    pub(crate) waits: u64,
    /// Every opening's wall clock, summed.
    pub(crate) open_ns: u64,
    /// The openings' wall clock after the last shard was placed: from then to
    /// the end of the last opening, the tail no shard's proof overlaps.
    pub(crate) tail_ns: u64,
    /// When the last shard was placed.
    pub(crate) all_placed: Option<Instant>,
}

/// A statement's opening batches as their shards are proved, each opened as
/// soon as it closes: the one rule both paths open by. `T` is a proved shard
/// as its path holds it, `R` an opening as its path makes it.
pub(crate) struct Eager<T, R> {
    state: Mutex<State<T, R>>,
    /// Signalled when an opening ends under a cap, or the pipeline stops:
    /// what a refused claim waits for.
    released: Condvar,
}

struct State<T, R> {
    batches: Vec<[u32; 2]>,
    /// Per statement position: its batch.
    batch_of: Vec<usize>,
    /// Per position: its shard, from its placing to its batch's opening.
    shards: Vec<Option<T>>,
    /// Per position: whether it was placed, and the bytes it holds.
    placed: Vec<bool>,
    bytes: Vec<u64>,
    /// Per batch: its shards not yet placed.
    left: Vec<u32>,
    /// Closed batches whose opening has not begun.
    ready: BTreeSet<usize>,
    /// Whether an opening is running.
    running: bool,
    /// Per batch: its opening.
    opened: Vec<Option<R>>,
    /// Shards placed so far, and the bytes held now.
    count: usize,
    held: u64,
    /// The held cap, if any (`docs/spec/streaming.md` §2, "The held cap").
    /// The rest is the cap's: without one nothing is reserved.
    cap: Option<u64>,
    /// Per position: the bound reserved for it, from its claim to its
    /// batch's opening's end.
    reserved: Vec<Option<u64>>,
    /// Per batch: its shards not yet claimed.
    unclaimed: Vec<u32>,
    /// What is reserved now, and the batches closing: every shard claimed,
    /// the opening not ended.
    committed: u64,
    closing: usize,
    /// Openings ended so far under the cap: a refused claim's ticket.
    ended: u64,
    /// The pipeline has stopped: no claim waits.
    stopped: bool,
    measured: Measured,
    /// When the last opening ended.
    last_end: Option<Instant>,
}

impl<T, R> Eager<T, R> {
    /// The batches `batches`, a partition of `shards` statement positions in
    /// order (`docs/spec/proof.md` §5.1), none closed yet, under no cap.
    pub(crate) fn new(batches: Vec<[u32; 2]>, shards: usize) -> Eager<T, R> {
        Eager::capped(batches, shards, None)
    }

    /// [`Eager::new`] under the held cap `cap`
    /// (`docs/spec/streaming.md` §2, "The held cap"). `None` is no cap:
    /// [`Eager::reserve`] admits every claim and counts nothing, and the
    /// rest is as without it.
    pub(crate) fn capped(batches: Vec<[u32; 2]>, shards: usize, cap: Option<u64>) -> Eager<T, R> {
        Eager {
            state: Mutex::new(State::new(batches, shards, cap)),
            released: Condvar::new(),
        }
    }

    /// Reserve `bound` bytes for the shard at statement position `at`,
    /// which the caller claims next: admitted where the reservations with it
    /// stay within the cap, where no batch is closing, and always without a
    /// cap or once the pipeline has stopped; otherwise refused, `Err` the
    /// ticket [`Eager::wait`] takes, and nothing reserved
    /// (`docs/spec/streaming.md` §2, "The held cap").
    pub(crate) fn reserve(&self, at: usize, bound: u64) -> Result<(), u64> {
        self.lock().reserve(at, bound)
    }

    /// Wait until an opening has ended since the refusal that gave `ticket`,
    /// or the pipeline has stopped. A refusal needs a closing batch, which
    /// is released without another claim, so this ends.
    pub(crate) fn wait(&self, ticket: u64) {
        let mut state = self.lock();
        while !state.stopped && state.ended == ticket {
            state = self
                .released
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// The pipeline has stopped, on a failure or a panic: no claim waits
    /// from now on, and every wait ends, so its worker finds the stop.
    pub(crate) fn stop(&self) {
        self.lock().stopped = true;
        self.released.notify_all();
    }

    /// Place the proved shard at statement position `at`, holding `bytes`
    /// until its batch's opening ends; then, while no other opening runs,
    /// open every closed batch with `open`, lowest first, until none is left.
    /// `open` takes a batch's first position and its shards in statement
    /// order. A batch that closes while another caller's opening runs is that
    /// caller's to open, so this returns without waiting for it.
    pub(crate) fn place(&self, at: usize, shard: T, bytes: u64, open: &impl Fn(u32, Vec<T>) -> R) {
        let mut next = {
            let mut state = self.lock();
            state.put(at, shard, bytes);
            state.take()
        };
        while let Some((b, start, shards)) = next {
            let began = Instant::now();
            let opening = open(start, shards);
            let ended = Instant::now();
            let capped;
            next = {
                let mut state = self.lock();
                state.done(b, opening, began, ended);
                capped = state.cap.is_some();
                state.take()
            };
            // Under a cap the opening's end is what a refused claim waits
            // for (`docs/spec/streaming.md` §2, "The held cap").
            if capped {
                self.released.notify_all();
            }
        }
    }

    /// The first statement position no shard was placed at, if any: a shard
    /// that never reached its pass, whose batch never closed.
    pub(crate) fn unplaced(&self) -> Option<usize> {
        self.lock().placed.iter().position(|placed| !placed)
    }

    /// Every batch's opening, in batch order, and what the openings measured.
    /// Every shard must have been placed, so that every batch closed and was
    /// opened by the call that placed its last shard or by the opening that
    /// call found running.
    pub(crate) fn finish(self) -> (Vec<R>, Measured) {
        let state = self
            .state
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        assert!(
            !state.running && state.ready.is_empty(),
            "eager: a closed batch was left unopened"
        );
        let opened = state
            .opened
            .into_iter()
            .enumerate()
            .map(|(b, opening)| opening.unwrap_or_else(|| panic!("eager: batch {b} never closed")))
            .collect();
        let mut measured = state.measured;
        measured.tail_ns = match (state.last_end, measured.all_placed) {
            (Some(end), Some(all)) => end.saturating_duration_since(all).as_nanos() as u64,
            _ => 0,
        };
        (opened, measured)
    }

    /// The counts. A lock poisoned by a panic while it was held is read as it
    /// is: that panic is what the caller re-raises, and a second one here
    /// would only hide it.
    fn lock(&self) -> MutexGuard<'_, State<T, R>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl<T, R> State<T, R> {
    /// The batches `batches`, a partition of `shards` statement positions in
    /// order, none closed and nothing claimed, under the cap `cap`.
    fn new(batches: Vec<[u32; 2]>, shards: usize, cap: Option<u64>) -> State<T, R> {
        let mut batch_of = vec![0; shards];
        let mut next = 0;
        for (b, &[start, end]) in batches.iter().enumerate() {
            assert!(
                start == next && start < end && end as usize <= shards,
                "eager: the batches do not partition the shards at [{start}, {end})"
            );
            batch_of[start as usize..end as usize].fill(b);
            next = end;
        }
        assert_eq!(
            next as usize, shards,
            "eager: the batches do not end at the last shard"
        );
        let left: Vec<u32> = batches.iter().map(|[start, end]| end - start).collect();
        State {
            opened: batches.iter().map(|_| None).collect(),
            batches,
            batch_of,
            shards: (0..shards).map(|_| None).collect(),
            placed: vec![false; shards],
            bytes: vec![0; shards],
            unclaimed: left.clone(),
            left,
            ready: BTreeSet::new(),
            running: false,
            count: 0,
            held: 0,
            cap,
            reserved: vec![None; shards],
            committed: 0,
            closing: 0,
            ended: 0,
            stopped: false,
            measured: Measured::default(),
            last_end: None,
        }
    }

    /// Reserve `bound` for the claim of the shard at `at`, or refuse it:
    /// [`Eager::reserve`].
    fn reserve(&mut self, at: usize, bound: u64) -> Result<(), u64> {
        let Some(cap) = self.cap else {
            return Ok(());
        };
        if self.committed.saturating_add(bound) > cap && self.closing > 0 && !self.stopped {
            self.measured.waits += 1;
            return Err(self.ended);
        }
        assert!(
            self.reserved[at].is_none() && !self.placed[at],
            "eager: the shard at statement position {at} was claimed twice"
        );
        self.reserved[at] = Some(bound);
        self.committed += bound;
        let b = self.batch_of[at];
        self.unclaimed[b] -= 1;
        if self.unclaimed[b] == 0 {
            self.closing += 1;
        }
        Ok(())
    }

    /// Hold the shard at `at`; close its batch if it was the batch's last.
    /// Under a cap it was reserved as it was claimed.
    fn put(&mut self, at: usize, shard: T, bytes: u64) {
        assert!(
            !self.placed[at],
            "eager: the shard at statement position {at} was proved twice"
        );
        assert!(
            self.cap.is_none() || self.reserved[at].is_some(),
            "eager: the shard at statement position {at} was proved unclaimed under a held cap"
        );
        self.placed[at] = true;
        self.shards[at] = Some(shard);
        self.bytes[at] = bytes;
        self.held += bytes;
        self.measured.held_peak = self.measured.held_peak.max(self.held);
        let b = self.batch_of[at];
        self.left[b] -= 1;
        if self.left[b] == 0 {
            self.ready.insert(b);
        }
        self.count += 1;
        if self.count == self.placed.len() {
            self.measured.all_placed = Some(Instant::now());
        }
    }

    /// The lowest closed batch, its first position and its shards, marked
    /// running; `None` if an opening runs or no batch is closed.
    fn take(&mut self) -> Option<(usize, u32, Vec<T>)> {
        if self.running {
            return None;
        }
        let b = self.ready.pop_first()?;
        self.running = true;
        let [start, end] = self.batches[b];
        let shards = (start as usize..end as usize)
            .map(|at| {
                self.shards[at]
                    .take()
                    .expect("a closed batch's shards are placed")
            })
            .collect();
        Some((b, start, shards))
    }

    /// Batch `b`'s opening, which ran from `began` to `ended`: its shards'
    /// bytes are no longer held, and the next opening may run. Under a cap
    /// its reservations are released, it is no longer closing, and a
    /// refused claim may try again.
    fn done(&mut self, b: usize, opening: R, began: Instant, ended: Instant) {
        let [start, end] = self.batches[b];
        self.held -= self.bytes[start as usize..end as usize].iter().sum::<u64>();
        self.opened[b] = Some(opening);
        self.running = false;
        self.measured.open_ns += ended.duration_since(began).as_nanos() as u64;
        self.last_end = Some(ended);
        if self.cap.is_some() {
            let freed: u64 = self.reserved[start as usize..end as usize]
                .iter_mut()
                .map(|r| r.take().expect("a placed shard was reserved"))
                .sum();
            self.committed -= freed;
            self.closing -= 1;
            self.ended += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    //! The rule, over stand-ins for shards and openings: no proof.

    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Barrier, Mutex};
    use std::time::Duration;

    use super::*;

    /// A stand-in opening: the batch's first position and the shards it was
    /// given, in the order given.
    type Opening = (u32, Vec<usize>);

    fn opening(start: u32, shards: Vec<usize>) -> Opening {
        (start, shards)
    }

    /// The opening each batch must get: its positions, in order.
    fn expected(batches: &[[u32; 2]]) -> Vec<Opening> {
        batches
            .iter()
            .map(|&[start, end]| (start, (start as usize..end as usize).collect()))
            .collect()
    }

    /// **A batch opens when its last shard is placed, whichever that is**, and
    /// gets its shards in statement order: one thread, so each opening runs
    /// inside the placing that closed it, and the bytes held rise and fall
    /// with the placings and the openings.
    #[test]
    fn a_batch_opens_when_its_last_shard_is_placed() {
        let batches = vec![[0, 2], [2, 3], [3, 6]];
        let eager: Eager<usize, Opening> = Eager::new(batches.clone(), 6);
        let order = Mutex::new(Vec::new());
        let open = |start: u32, shards: Vec<usize>| {
            order.lock().unwrap().push(start);
            opening(start, shards)
        };
        let mut opened_after = Vec::new();
        for at in [2, 5, 0, 3, 4, 1] {
            eager.place(at, at, at as u64 + 1, &open);
            opened_after.push(order.lock().unwrap().len());
        }
        assert_eq!(
            opened_after,
            [1, 1, 1, 1, 2, 3],
            "the batch closes with its last shard"
        );
        assert_eq!(
            *order.lock().unwrap(),
            [2, 3, 0],
            "in the order the batches closed"
        );
        assert_eq!(eager.unplaced(), None);
        let (opened, measured) = eager.finish();
        assert_eq!(
            opened,
            expected(&batches),
            "in batch order, each its shards in order"
        );
        // Held: 3, opened; 6, 7, 11, 16, opened to 1; 3, opened.
        assert_eq!(measured.held_peak, 16);
        assert!(measured.all_placed.is_some());
    }

    /// **Batches that close while another is opened wait for it, and then
    /// open lowest first.** Thread A places the last shard of batch 2 and
    /// opens it; while it runs, thread B closes batch 1 and then batch 0,
    /// which wait; A's caller opens 0, then 1, before it returns. B never
    /// waits for an opening.
    #[test]
    fn batches_closed_during_an_opening_open_after_it_lowest_first() {
        let batches = vec![[0, 1], [1, 2], [2, 3]];
        let eager: Eager<usize, Opening> = Eager::new(batches.clone(), 3);
        let started = Barrier::new(2);
        let queued = Barrier::new(2);
        let order = Mutex::new(Vec::new());
        let open = |start: u32, shards: Vec<usize>| {
            if start == 2 {
                started.wait();
                queued.wait();
            }
            order.lock().unwrap().push(start);
            opening(start, shards)
        };
        let nothing_opened_meanwhile = std::thread::scope(|scope| {
            scope.spawn(|| eager.place(2, 2, 0, &open));
            let b = scope.spawn(|| {
                started.wait();
                eager.place(1, 1, 0, &open);
                eager.place(0, 0, 0, &open);
                let nothing = order.lock().unwrap().is_empty();
                queued.wait();
                nothing
            });
            b.join().expect("B places without waiting")
        });
        assert!(
            nothing_opened_meanwhile,
            "B opened nothing, and waited for nothing, while A's opening ran"
        );
        assert_eq!(*order.lock().unwrap(), [2, 0, 1]);
        let (opened, _) = eager.finish();
        assert_eq!(opened, expected(&batches));
    }

    /// SplitMix64, for the placing orders.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
    }

    /// **Every batch opens once, one at a time, whatever the order and the
    /// threads.** Eight threads place a shuffled statement of 300 shards cut
    /// into batches of 1 to 40; an opening that finds another running fails,
    /// as one that is given a shard twice or out of order does; every batch
    /// gets its own shards, the held bytes fall back to none, and the peak is
    /// at least the largest batch's and at most every shard's.
    #[test]
    fn every_batch_opens_once_and_one_at_a_time() {
        for seed in 0..4 {
            let mut rng = Rng(seed);
            let n = 300;
            let mut batches = Vec::new();
            let mut start = 0;
            while start < n {
                let end = (start + 1 + (rng.next() % 40) as u32).min(n);
                batches.push([start, end]);
                start = end;
            }
            let mut shuffled: Vec<usize> = (0..n as usize).collect();
            for i in (1..shuffled.len()).rev() {
                shuffled.swap(i, (rng.next() % (i as u64 + 1)) as usize);
            }
            let eager: Eager<usize, Opening> = Eager::new(batches.clone(), n as usize);
            let running = AtomicBool::new(false);
            let open = |start: u32, shards: Vec<usize>| {
                assert!(
                    !running.swap(true, Ordering::SeqCst),
                    "two openings ran at once"
                );
                std::thread::sleep(Duration::from_micros(50));
                running.store(false, Ordering::SeqCst);
                opening(start, shards)
            };
            std::thread::scope(|scope| {
                for part in shuffled.chunks(shuffled.len().div_ceil(8)) {
                    let (eager, open) = (&eager, &open);
                    scope.spawn(move || {
                        for &at in part {
                            eager.place(at, at, 1, open);
                        }
                    });
                }
            });
            assert_eq!(eager.unplaced(), None);
            let (opened, measured) = eager.finish();
            assert_eq!(opened, expected(&batches), "seed {seed}");
            let largest = batches.iter().map(|[a, b]| u64::from(b - a)).max().unwrap();
            assert!(
                (largest..=u64::from(n)).contains(&measured.held_peak),
                "seed {seed}: {measured:?}"
            );
            assert!(measured.open_ns > 0);
        }
    }

    /// A statement whose shard never arrives names it, and has a batch that
    /// never closed.
    #[test]
    fn a_shard_never_placed_is_named() {
        let eager: Eager<usize, Opening> = Eager::new(vec![[0, 2], [2, 3]], 3);
        let open = |start: u32, shards: Vec<usize>| opening(start, shards);
        eager.place(0, 0, 0, &open);
        eager.place(2, 2, 0, &open);
        assert_eq!(eager.unplaced(), Some(1));
    }

    /// A shard placed twice is the prover's own fault, and a panic.
    #[test]
    #[should_panic(expected = "the shard at statement position 1 was proved twice")]
    fn a_shard_placed_twice_panics() {
        let eager: Eager<usize, Opening> = Eager::new(vec![[0, 3]], 3);
        let open = |start: u32, shards: Vec<usize>| opening(start, shards);
        eager.place(1, 1, 0, &open);
        eager.place(1, 1, 0, &open);
    }

    /// Batches that are not a partition of the shards are refused up front.
    #[test]
    #[should_panic(expected = "do not partition the shards")]
    fn batches_that_do_not_partition_are_refused() {
        let _: Eager<usize, Opening> = Eager::new(vec![[0, 2], [3, 4]], 4);
    }

    // -----------------------------------------------------------------------
    // The held cap (`docs/spec/streaming.md` §2, "The held cap")
    // -----------------------------------------------------------------------

    /// **A refused claim waits for the opening that frees it, and a stop
    /// ends any wait.** Two batches of a shard each under a cap of one byte:
    /// the first claim is admitted, and closes its batch; the second, over
    /// the cap while that batch is closing, is refused, and its wait ends
    /// only once the batch's opening has, when it is admitted. Refused
    /// again, a stop ends the wait, and nothing is refused after it. Without
    /// a cap nothing is refused or counted.
    #[test]
    fn a_refused_claim_waits_for_an_opening_and_a_stop_ends_a_wait() {
        let eager: Eager<usize, Opening> = Eager::capped(vec![[0, 1], [1, 2]], 2, Some(1));
        assert_eq!(eager.reserve(0, 1), Ok(()));
        let ticket = eager
            .reserve(1, 1)
            .expect_err("over the cap, a batch closing");
        let opened = AtomicBool::new(false);
        std::thread::scope(|scope| {
            let waiter = scope.spawn(|| {
                eager.wait(ticket);
                assert!(opened.load(Ordering::SeqCst), "it waited for the opening");
                eager.reserve(1, 1)
            });
            std::thread::sleep(Duration::from_millis(20));
            let open = |start: u32, shards: Vec<usize>| {
                opened.store(true, Ordering::SeqCst);
                opening(start, shards)
            };
            eager.place(0, 0, 1, &open);
            assert_eq!(waiter.join().expect("the waiter"), Ok(()));
        });

        let eager: Eager<usize, Opening> = Eager::capped(vec![[0, 1], [1, 2]], 2, Some(1));
        assert_eq!(eager.reserve(0, 1), Ok(()));
        let ticket = eager
            .reserve(1, 1)
            .expect_err("over the cap, a batch closing");
        std::thread::scope(|scope| {
            let waiter = scope.spawn(|| eager.wait(ticket));
            std::thread::sleep(Duration::from_millis(20));
            eager.stop();
            waiter.join().expect("the stop ended the wait");
        });
        assert_eq!(
            eager.reserve(1, 1),
            Ok(()),
            "nothing is refused after a stop"
        );

        let eager: Eager<usize, Opening> = Eager::new(vec![[0, 1], [1, 2]], 2);
        assert_eq!(eager.reserve(0, u64::MAX), Ok(()));
        assert_eq!(eager.reserve(1, u64::MAX), Ok(()));
        let state = eager.lock();
        assert_eq!(
            (state.committed, state.closing),
            (0, 0),
            "no cap counts nothing"
        );
    }

    /// What a worker of the simulated pass 2, or a window round's task, does.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Doing {
        /// Free to claim the next shard.
        Idle,
        /// Proving the shard at a position, until a time.
        Proving(usize, u64),
        /// Opening a batch, until a time.
        Opening(usize, u64),
        /// Its claim refused: waiting on the ticket.
        Waiting(u64),
        /// Nothing left to claim.
        Done,
    }

    /// A statement as the simulation proves it.
    struct Case {
        batches: Vec<[u32; 2]>,
        /// Every position once, in claim order: the first `pipeline` the
        /// pipeline's, in fill order, the rest the window rounds'.
        order: Vec<u32>,
        pipeline: usize,
        /// Per position: its held bound, what it holds, at most that, and
        /// how long it takes to prove.
        bound: Vec<u64>,
        bytes: Vec<u64>,
        prove: Vec<u64>,
        /// Per batch: how long its opening takes.
        open: Vec<u64>,
    }

    /// What a simulated pass 2 measured.
    #[derive(Debug, Default, PartialEq, Eq)]
    struct Simulated {
        /// The most reserved at once, and the most held.
        reserved: u64,
        held: u64,
        /// Claims refused.
        waits: u64,
        /// Every claim (`c`), placing (`p`) and opening's end (`o`), in
        /// order: its time, who, and its position or batch.
        trace: Vec<(u64, usize, char, usize)>,
    }

    /// The worker or task that ends what it does, `doing`, at `t`: a proved
    /// shard placed, or an opening ended; then the next closed batch it
    /// opens, as [`Eager::place`]'s caller does, or nothing.
    fn end(
        case: &Case,
        state: &mut State<usize, usize>,
        sim: &mut Simulated,
        t: u64,
        who: usize,
        doing: Doing,
    ) -> Doing {
        match doing {
            Doing::Proving(at, _) => {
                state.put(at, at, case.bytes[at]);
                sim.trace.push((t, who, 'p', at));
            }
            Doing::Opening(b, _) => {
                let now = Instant::now();
                state.done(b, b, now, now);
                sim.trace.push((t, who, 'o', b));
            }
            other => unreachable!("{other:?} ends nothing"),
        }
        match state.take() {
            Some((b, start, shards)) => {
                let [a, z] = case.batches[b];
                assert_eq!((start, shards), (a, (a as usize..z as usize).collect()));
                Doing::Opening(b, t + case.open[b])
            }
            None => Doing::Idle,
        }
    }

    /// Who ends what it does first, and when: the lowest of those at the
    /// earliest time.
    fn earliest(doing: &[Doing]) -> Option<(usize, u64)> {
        doing
            .iter()
            .enumerate()
            .filter_map(|(w, d)| match *d {
                Doing::Proving(_, until) | Doing::Opening(_, until) => Some((w, until)),
                _ => None,
            })
            .min_by_key(|&(w, until)| (until, w))
    }

    /// **Pass 2 over `case` at `k` workers under `cap`, simulated**, as
    /// `pipeline` and `pass2` drive [`Eager`], with no thread: the workers
    /// claim the pipeline's shards in fill order, each reserved as it is
    /// claimed, a refused claim waiting until an opening has ended since;
    /// a worker that places a batch's last shard opens it, and each batch
    /// closed meanwhile, before it claims again; then the window rounds,
    /// each of the next at most `k` shards the cap admits, the first always,
    /// its tasks opening as the workers do. Time is a count, and events at
    /// one time come lowest worker first. A wait while no one proves or
    /// opens is a deadlock, and panics, as does a shard or batch left over.
    fn simulate(case: &Case, k: usize, cap: Option<u64>) -> Simulated {
        let n = case.bound.len();
        let mut state: State<usize, usize> = State::new(case.batches.clone(), n, cap);
        let mut sim = Simulated::default();
        let mut t = 0;
        let mut workers = vec![Doing::Idle; k];
        let mut next = 0;
        loop {
            for (w, doing) in workers.iter_mut().enumerate() {
                let free = match *doing {
                    Doing::Idle => true,
                    Doing::Waiting(ticket) => state.ended != ticket,
                    _ => false,
                };
                if !free {
                    continue;
                }
                let Some(&at) = case.order[..case.pipeline].get(next) else {
                    *doing = Doing::Done;
                    continue;
                };
                let at = at as usize;
                *doing = match state.reserve(at, case.bound[at]) {
                    Ok(()) => {
                        next += 1;
                        sim.trace.push((t, w, 'c', at));
                        Doing::Proving(at, t + case.prove[at])
                    }
                    Err(ticket) => Doing::Waiting(ticket),
                };
                sim.reserved = sim.reserved.max(state.committed);
            }
            let Some((w, until)) = earliest(&workers) else {
                assert!(
                    workers.iter().all(|&d| d == Doing::Done),
                    "a deadlock at {t}: {workers:?}"
                );
                break;
            };
            t = until;
            workers[w] = end(case, &mut state, &mut sim, t, w, workers[w]);
        }
        let mut rest = case.pipeline;
        while rest < n {
            let mut tasks = Vec::new();
            for &at in &case.order[rest..n.min(rest + k)] {
                let at = at as usize;
                if state.reserve(at, case.bound[at]).is_err() {
                    break;
                }
                sim.trace.push((t, k + tasks.len(), 'c', at));
                tasks.push(Doing::Proving(at, t + case.prove[at]));
            }
            sim.reserved = sim.reserved.max(state.committed);
            assert!(
                !tasks.is_empty(),
                "a window round's first shard was refused"
            );
            rest += tasks.len();
            while let Some((w, until)) = earliest(&tasks) {
                t = until;
                tasks[w] = end(case, &mut state, &mut sim, t, k + w, tasks[w]);
            }
        }
        assert_eq!(state.count, n, "every shard placed");
        assert!(!state.running && state.ready.is_empty());
        assert!(
            state.opened.iter().all(Option::is_some),
            "every batch opened"
        );
        assert_eq!((state.committed, state.closing), (0, 0), "all released");
        sim.held = state.measured.held_peak;
        sim.waits = state.measured.waits;
        sim
    }

    /// A random statement: 1 to 40 positions in batches of 1 to 8, a random
    /// claim order of which a random prefix is the pipeline's, bounds of 1
    /// to 100 bytes, each shard holding its bound or less, and from 1 to 20
    /// to prove a shard, from 1 to 60 to open a batch.
    fn random_case(rng: &mut Rng) -> Case {
        let mut below = |n: u64| rng.next() % n;
        let n = 1 + below(40) as u32;
        let mut batches = Vec::new();
        let mut start = 0;
        while start < n {
            let end = (start + 1 + below(8) as u32).min(n);
            batches.push([start, end]);
            start = end;
        }
        let mut order: Vec<u32> = (0..n).collect();
        for i in (1..order.len()).rev() {
            order.swap(i, below(i as u64 + 1) as usize);
        }
        let pipeline = below(u64::from(n) + 1) as usize;
        let bound: Vec<u64> = (0..n).map(|_| 1 + below(100)).collect();
        let bytes = bound.iter().map(|&b| b - below(b)).collect();
        let prove = (0..n).map(|_| 1 + below(20)).collect();
        let open = batches.iter().map(|_| 1 + below(60)).collect();
        Case {
            batches,
            order,
            pipeline,
            bound,
            bytes,
            prove,
            open,
        }
    }

    /// **A claim waits while a batch is closing and the cap does not hold
    /// it** (`docs/spec/streaming.md` §2, "The held cap"). Batches `[0, 2)`
    /// and `[2, 4)` of a byte a shard, claimed in order by two workers, the
    /// second shard slow to prove and each opening 10 long; the floor is 2.
    /// Without a cap the first worker proves the second batch while the
    /// first waits for its slow shard, and all four are held at once. Under
    /// the floor its claim of shard 2 is refused at 1, the first batch
    /// closing, and admitted at 15, when that batch's opening has ended: two
    /// held at most.
    #[test]
    fn a_claim_waits_while_a_batch_is_closing() {
        let case = Case {
            batches: vec![[0, 2], [2, 4]],
            order: vec![0, 1, 2, 3],
            pipeline: 4,
            bound: vec![1; 4],
            bytes: vec![1; 4],
            prove: vec![1, 5, 1, 1],
            open: vec![10, 10],
        };
        let floor = crate::floor_of(&case.bound, &case.order, &case.batches, 0);
        assert_eq!(floor, 2);
        let free = simulate(&case, 2, None);
        assert_eq!((free.held, free.waits), (4, 0), "every shard at once");
        let capped = simulate(&case, 2, Some(floor));
        assert_eq!((capped.reserved, capped.held, capped.waits), (2, 2, 1));
        let claims: Vec<(u64, usize, usize)> = capped
            .trace
            .iter()
            .filter(|e| e.2 == 'c')
            .map(|&(t, w, _, at)| (t, w, at))
            .collect();
        assert_eq!(claims, [(0, 0, 0), (0, 1, 1), (15, 0, 2), (15, 1, 3)]);
    }

    /// **Under a cap at the floor pass 2 never reserves more, and every
    /// claim it refuses is taken** (`docs/spec/streaming.md` §2, "The
    /// floor"): 3,000 random statements, each at one to six workers, under
    /// their floor. Every run ends, every shard placed and every batch
    /// opened; the reservations, and so the bytes held, stay within the
    /// floor. At one worker no claim waits and the reservations reach the
    /// floor, so no smaller cap is kept. Some runs wait, and in some the
    /// same statement without a cap holds more than its floor. Under half
    /// the floor, and none, every run ends all the same: a claim waits only
    /// while a batch is closing.
    #[test]
    fn under_the_floor_the_reservations_stay_within_it_and_every_wait_ends() {
        let mut rng = Rng(11);
        let (mut waited, mut over) = (0, 0);
        for i in 0..3000 {
            let case = random_case(&mut rng);
            let k = 1 + (rng.next() % 6) as usize;
            let floor = crate::floor_of(&case.bound, &case.order, &case.batches, 0);
            let capped = simulate(&case, k, Some(floor));
            assert!(
                capped.reserved <= floor && capped.held <= capped.reserved,
                "case {i} at {k}: {capped:?} over a floor of {floor}"
            );
            if k == 1 {
                assert_eq!((capped.reserved, capped.waits), (floor, 0), "case {i}");
            }
            let free = simulate(&case, k, None);
            waited += usize::from(capped.waits > 0);
            over += usize::from(free.held > floor);
            for below in [floor / 2, 0] {
                simulate(&case, k, Some(below));
            }
        }
        assert!(
            waited > 0 && over > 0,
            "{waited} runs waited, {over} held more uncapped"
        );
        println!("3000 runs: {waited} waited under the floor, {over} held more without it");
    }

    /// **No cap, or one no reservation reaches, is the pass without a cap**:
    /// over 1,000 random statements at one to six workers, `None`, a cap of
    /// every bound and the largest cap refuse nothing and make the same
    /// claims, placings and openings at the same times.
    #[test]
    fn no_cap_is_the_schedule_without_one() {
        let mut rng = Rng(5);
        for i in 0..1000 {
            let case = random_case(&mut rng);
            let k = 1 + (rng.next() % 6) as usize;
            let free = simulate(&case, k, None);
            assert_eq!(
                (free.waits, free.reserved),
                (0, 0),
                "case {i}: nothing counted"
            );
            for cap in [case.bound.iter().sum(), u64::MAX] {
                let capped = simulate(&case, k, Some(cap));
                assert_eq!(capped.waits, 0, "case {i}");
                assert_eq!(capped.trace, free.trace, "case {i} under {cap}");
                assert_eq!(capped.held, free.held, "case {i} under {cap}");
            }
        }
    }
}
