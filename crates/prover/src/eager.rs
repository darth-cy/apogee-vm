//! **Eager openings**: an opening batch is opened as soon as its own shards
//! are proved and every batch before it has been opened, beside the shards
//! still being proved, one opening at a time and in batch order.
//! `docs/spec/streaming.md` §2, §5, §6.
//!
//! Both paths prove shards out of statement order — the streaming path in
//! fill order, the archived one as rayon schedules it — and a batch is a range
//! of statement order, so a batch is **complete** when the last of its shards
//! is placed, whichever that is. [`Eager`] counts each batch's shards down.
//! The caller that places a batch's last shard opens it once every batch
//! before it has been opened and handed over; a batch completed meanwhile
//! waits, and the caller that hands the one before it over opens it next. So
//! no placing waits for an opening, at most one runs, and the batches open in
//! batch order: the memory is the shards in flight, the held shards and one
//! batch's tables.
//!
//! It also keeps the **pause rule**'s count (`docs/spec/streaming.md` §2): a
//! claim of a shard in batch `m` waits until batch `m − 2` has been opened and
//! handed over, which [`Eager::admits`] reads and [`Eager::wait_admitted`]
//! waits for, and a stop ([`Eager::stop`]) ends.
//!
//! Nothing a proof reads depends on when a batch is opened: its transcript is
//! its own (`docs/spec/proof.md` §5.2), and [`Eager::finish`] gives the
//! openings in batch order, which is all the wire asks.
//!
//! Its lock guards the counts alone. It is never held while an opening runs or
//! a shard is proved, and never held while another lock is taken; a claim
//! takes it inside the streaming pipeline's to read the pause rule, and
//! nothing takes the two the other way, so it cannot deadlock with it
//! (`docs/spec/streaming.md` §5).

use std::convert::Infallible;
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Instant;

/// What the openings measured.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Measured {
    /// The most bytes held at once: placed shards whose batch's opening had
    /// not ended.
    pub(crate) held_peak: u64,
    /// The most placed shards held at once, likewise.
    pub(crate) held_shards: usize,
    /// The claims the pause rule held back, each counted once.
    pub(crate) paused: u64,
    /// Every opening's wall clock, summed.
    pub(crate) open_ns: u64,
    /// The openings' wall clock after the last shard was placed: from then to
    /// the end of the last opening, the tail no shard's proof overlaps.
    pub(crate) tail_ns: u64,
    /// When the last shard was placed.
    pub(crate) all_placed: Option<Instant>,
}

/// A statement's opening batches as their shards are proved, each opened as
/// soon as it is complete and every batch before it opened: the one rule both
/// paths open by. `T` is a proved shard as its path holds it, `R` an opening
/// as its path makes it.
pub(crate) struct Eager<T, R> {
    state: Mutex<State<T, R>>,
    /// Signalled when a batch is handed over, or the openings stop: what a
    /// claim the pause rule holds back waits on.
    handed: Condvar,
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
    /// The next batch to open: every batch below it is opened and handed
    /// over.
    next: usize,
    /// Whether an opening runs.
    running: bool,
    /// Per batch: its opening.
    opened: Vec<Option<R>>,
    /// Shards placed so far; the bytes and shards held now.
    count: usize,
    held: u64,
    held_shards: usize,
    /// The most shards that may be held at once, where the pause rule bounds
    /// them: `2K` (`docs/spec/streaming.md` §2).
    bound: Option<usize>,
    /// The last position a claim was held back at, so each claim counts once.
    paused_at: Option<usize>,
    /// A failure or a panic: no opening begins, and every wait ends.
    stopped: bool,
    measured: Measured,
    /// When the last opening ended.
    last_end: Option<Instant>,
}

impl<T, R> Eager<T, R> {
    /// The batches `batches`, a partition of `shards` statement positions in
    /// order (`docs/spec/proof.md` §5.1), none complete yet.
    pub(crate) fn new(batches: Vec<[u32; 2]>, shards: usize) -> Eager<T, R> {
        Eager::bounded(batches, shards, None)
    }

    /// [`Eager::new`], the shards held at once asserted to be at most
    /// `bound`, which the pause rule makes `2K` (`docs/spec/streaming.md`
    /// §2, §5).
    pub(crate) fn bounded(
        batches: Vec<[u32; 2]>,
        shards: usize,
        bound: Option<usize>,
    ) -> Eager<T, R> {
        Eager {
            state: Mutex::new(State::new(batches, shards, bound)),
            handed: Condvar::new(),
        }
    }

    /// Place the proved shard at statement position `at`, holding `bytes`
    /// until its batch's opening ends; then, while no other opening runs,
    /// open every complete batch whose turn it is with `open`, in batch
    /// order, until none is left. `open` takes a batch's first position and
    /// its shards in statement order. A batch that completes while another
    /// caller's opening runs, or before an earlier batch completes, is that
    /// caller's or the earlier batch's opener's to open, so this returns
    /// without waiting for it.
    pub(crate) fn place(&self, at: usize, shard: T, bytes: u64, open: &impl Fn(u32, Vec<T>) -> R) {
        let open = |start: u32, shards: Vec<T>| Ok::<R, Infallible>(open(start, shards));
        match self.place_or(at, shard, bytes, &open) {
            Ok(()) => {}
            Err(never) => match never {},
        }
    }

    /// [`Eager::place`] with an opening that can fail: its error stops the
    /// openings, ends every wait and is returned, and no opening begins after
    /// it (`docs/spec/streaming.md` §2, §5).
    pub(crate) fn place_or<E>(
        &self,
        at: usize,
        shard: T,
        bytes: u64,
        open: &impl Fn(u32, Vec<T>) -> Result<R, E>,
    ) -> Result<(), E> {
        self.lock().put(at, shard, bytes);
        self.open_ready(open)
    }

    /// Place the proved shard at `at` and open nothing: a window round's
    /// task, whose round's thread opens what the round completes once its
    /// tasks have ended ([`Eager::open_ready`]), so no task of rayon's pool
    /// opens a batch or waits on a hand-over (`docs/spec/streaming.md` §2).
    pub(crate) fn place_held(&self, at: usize, shard: T, bytes: u64) {
        self.lock().put(at, shard, bytes);
    }

    /// While no other opening runs, open every complete batch whose turn it
    /// is with `open`, in batch order, until none is left, or the first error.
    pub(crate) fn open_ready<E>(
        &self,
        open: &impl Fn(u32, Vec<T>) -> Result<R, E>,
    ) -> Result<(), E> {
        let mut next = self.lock().take();
        while let Some((b, start, shards)) = next {
            let began = Instant::now();
            match open(start, shards) {
                Ok(opening) => {
                    let ended = Instant::now();
                    next = {
                        let mut state = self.lock();
                        state.done(b, opening, began, ended);
                        self.handed.notify_all();
                        state.take()
                    };
                }
                Err(error) => {
                    self.stop();
                    return Err(error);
                }
            }
        }
        Ok(())
    }

    /// Whether a claim of the shard at statement position `at`, of batch `m`,
    /// is admitted by the pause rule: batch `m − 2` opened and handed over,
    /// or `m < 2`. After a stop nothing is admitted, and no wait lasts
    /// ([`Eager::wait_admitted`]): the claim's pipeline sees the stop and
    /// claims nothing more, so no shard is held past the bound. A claim held
    /// back is counted, once.
    pub(crate) fn admits(&self, at: usize) -> bool {
        let mut state = self.lock();
        let m = state.batch_of[at];
        if state.stopped {
            return false;
        }
        if m < state.next + 2 {
            return true;
        }
        if state.paused_at != Some(at) {
            state.paused_at = Some(at);
            state.measured.paused += 1;
        }
        false
    }

    /// Wait, holding no other lock, until the pause rule admits a claim of
    /// the shard at `at`, or the openings stop, which ends it at once.
    pub(crate) fn wait_admitted(&self, at: usize) {
        let mut state = self.lock();
        let m = state.batch_of[at];
        while !state.stopped && m >= state.next + 2 {
            state = self
                .handed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// A failure or a panic: no opening begins after the one running, and
    /// every wait ends.
    pub(crate) fn stop(&self) {
        self.lock().stopped = true;
        self.handed.notify_all();
    }

    /// Whether the openings have stopped.
    pub(crate) fn stopped(&self) -> bool {
        self.lock().stopped
    }

    /// The batches opened and handed over so far: a prefix, in batch order.
    #[cfg(test)]
    pub(crate) fn handed_over(&self) -> usize {
        self.lock().next
    }

    /// The first statement position no shard was placed at, if any: a shard
    /// that never reached its pass, whose batch never completed.
    pub(crate) fn unplaced(&self) -> Option<usize> {
        self.lock().placed.iter().position(|placed| !placed)
    }

    /// Every batch's opening, in batch order, and what the openings measured.
    /// Every shard must have been placed and every batch opened, by the call
    /// that placed its last shard, by the opening that call found running or
    /// by the round that completed it.
    pub(crate) fn finish(self) -> (Vec<R>, Measured) {
        let state = self
            .state
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        assert!(
            !state.running && state.next == state.batches.len(),
            "eager: a complete batch was left unopened"
        );
        let opened = state
            .opened
            .into_iter()
            .enumerate()
            .map(|(b, opening)| opening.unwrap_or_else(|| panic!("eager: batch {b} never opened")))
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
    /// order, none complete.
    fn new(batches: Vec<[u32; 2]>, shards: usize, bound: Option<usize>) -> State<T, R> {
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
            left,
            next: 0,
            running: false,
            count: 0,
            held: 0,
            held_shards: 0,
            bound,
            paused_at: None,
            stopped: false,
            measured: Measured::default(),
            last_end: None,
        }
    }

    /// Hold the shard at `at`; its batch is complete if it was the batch's
    /// last.
    fn put(&mut self, at: usize, shard: T, bytes: u64) {
        assert!(
            !self.placed[at],
            "eager: the shard at statement position {at} was proved twice"
        );
        self.placed[at] = true;
        self.shards[at] = Some(shard);
        self.bytes[at] = bytes;
        self.held += bytes;
        self.held_shards += 1;
        if let Some(bound) = self.bound {
            assert!(
                self.held_shards <= bound,
                "streaming: {} proved shards held, past the pause rule's {bound} \
                 (docs/spec/streaming.md §2)",
                self.held_shards
            );
        }
        self.measured.held_peak = self.measured.held_peak.max(self.held);
        self.measured.held_shards = self.measured.held_shards.max(self.held_shards);
        let b = self.batch_of[at];
        self.left[b] -= 1;
        self.count += 1;
        if self.count == self.placed.len() {
            self.measured.all_placed = Some(Instant::now());
        }
    }

    /// The next batch in batch order, its first position and its shards,
    /// marked running, if it is complete; `None` if an opening runs, the
    /// openings have stopped or the next batch is not complete.
    fn take(&mut self) -> Option<(usize, u32, Vec<T>)> {
        if self.running || self.stopped {
            return None;
        }
        let b = self.next;
        if b == self.batches.len() || self.left[b] != 0 {
            return None;
        }
        self.running = true;
        let [start, end] = self.batches[b];
        let shards = (start as usize..end as usize)
            .map(|at| {
                self.shards[at]
                    .take()
                    .expect("a complete batch's shards are placed")
            })
            .collect();
        Some((b, start, shards))
    }

    /// Batch `b`'s opening, which ran, its hand-over with it, from `began` to
    /// `ended`: its shards are no longer held, it is handed over, and the next
    /// opening may run.
    fn done(&mut self, b: usize, opening: R, began: Instant, ended: Instant) {
        assert_eq!(b, self.next, "eager: batches open in batch order");
        let [start, end] = self.batches[b];
        self.held -= self.bytes[start as usize..end as usize].iter().sum::<u64>();
        self.held_shards -= (end - start) as usize;
        self.opened[b] = Some(opening);
        self.next += 1;
        self.running = false;
        self.measured.open_ns += ended.duration_since(began).as_nanos() as u64;
        self.last_end = Some(ended);
    }
}

#[cfg(test)]
mod tests {
    //! The rule, over stand-ins for shards and openings: no proof.

    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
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

    /// **A batch opens once it is complete and every batch before it is
    /// opened**, and gets its shards in statement order: one thread, so each
    /// opening runs inside the placing that let it, and a batch completed
    /// before the one ahead of it waits for that one.
    #[test]
    fn a_batch_opens_once_complete_and_after_every_batch_before_it() {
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
            [0, 0, 0, 0, 0, 3],
            "batches 1 and 2 complete first and wait for batch 0"
        );
        assert_eq!(*order.lock().unwrap(), [0, 2, 3], "in batch order");
        assert_eq!(eager.unplaced(), None);
        let (opened, measured) = eager.finish();
        assert_eq!(
            opened,
            expected(&batches),
            "in batch order, each its shards in order"
        );
        // Held: 3, 9, 10, 14, 19, 21, then the three openings.
        assert_eq!(measured.held_peak, 21);
        assert_eq!(measured.held_shards, 6);
        assert!(measured.all_placed.is_some());
    }

    /// **A batch completed while an earlier one is opened waits for it, and
    /// the caller that hands the earlier one over opens it.** Thread A
    /// completes batch 0 and opens it; while it runs, thread B completes
    /// batches 2 and 1, which wait; A's caller opens 1, then 2, before it
    /// returns. B never waits for an opening.
    #[test]
    fn batches_completed_during_an_opening_open_after_it_in_order() {
        let batches = vec![[0, 1], [1, 2], [2, 3]];
        let eager: Eager<usize, Opening> = Eager::new(batches.clone(), 3);
        let started = Barrier::new(2);
        let queued = Barrier::new(2);
        let order = Mutex::new(Vec::new());
        let open = |start: u32, shards: Vec<usize>| {
            if start == 0 {
                started.wait();
                queued.wait();
            }
            order.lock().unwrap().push(start);
            opening(start, shards)
        };
        let nothing_opened_meanwhile = std::thread::scope(|scope| {
            scope.spawn(|| eager.place(0, 0, 0, &open));
            let b = scope.spawn(|| {
                started.wait();
                eager.place(2, 2, 0, &open);
                eager.place(1, 1, 0, &open);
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
        assert_eq!(*order.lock().unwrap(), [0, 1, 2]);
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

    /// **Every batch opens once, one at a time and in batch order, whatever
    /// the order and the threads.** Eight threads place a shuffled statement
    /// of 300 shards cut into batches of 1 to 40; an opening that finds
    /// another running fails, as one out of batch order does; every batch
    /// gets its own shards, and the peak is at least the largest batch's and
    /// at most every shard's.
    #[test]
    fn every_batch_opens_once_one_at_a_time_in_batch_order() {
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
            let starts = Mutex::new(Vec::new());
            let open = |start: u32, shards: Vec<usize>| {
                assert!(
                    !running.swap(true, Ordering::SeqCst),
                    "two openings ran at once"
                );
                starts.lock().unwrap().push(start);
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
            let starts = starts.into_inner().unwrap();
            let want: Vec<u32> = batches.iter().map(|[a, _]| *a).collect();
            assert_eq!(starts, want, "seed {seed}: batch order");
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

    /// A pipeline of `workers` claiming `n` positions in order under the
    /// pause rule, as the streaming prover's do (`docs/spec/streaming.md`
    /// §2, §5): a claim the rule refuses waits outside the claim lock and
    /// tries again; a claimed shard is proved for a random while and placed,
    /// its placer opening what it lets open, each opening a random while
    /// too, its hand-over recorded. `fail` is the batch whose opening fails,
    /// if any. Returns the batches handed over, in order, the opening's
    /// error, and what was measured.
    fn simulate(
        n: usize,
        k: u32,
        workers: usize,
        seed: u64,
        fail: Option<u32>,
    ) -> (Vec<u32>, Option<u32>, Measured) {
        let batches = verifier_core::runs_of(n as u32, k);
        let eager: Eager<usize, Opening> = Eager::bounded(batches, n, Some(2 * k as usize));
        let claims = Mutex::new((0usize, Rng(seed)));
        let handed = Mutex::new(Vec::new());
        let error = Mutex::new(None);
        let open = |start: u32, shards: Vec<usize>| {
            let wait = claims.lock().unwrap().1.next() % 200;
            std::thread::sleep(Duration::from_micros(wait));
            if Some(start / k) == fail {
                return Err(start / k);
            }
            handed.lock().unwrap().push(start / k);
            Ok(opening(start, shards))
        };
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let (at, wait) = {
                        let mut claims = claims.lock().unwrap();
                        let at = claims.0;
                        if at == n || eager.stopped() {
                            return;
                        }
                        if !eager.admits(at) {
                            drop(claims);
                            eager.wait_admitted(at);
                            continue;
                        }
                        claims.0 += 1;
                        (at, claims.1.next() % 300)
                    };
                    std::thread::sleep(Duration::from_micros(wait));
                    if let Err(batch) = eager.place_or(at, at, 1, &open) {
                        *error.lock().unwrap() = Some(batch);
                        return;
                    }
                });
            }
        });
        let error = error.into_inner().unwrap();
        let handed = handed.into_inner().unwrap();
        let measured = match error {
            None => eager.finish().1,
            Some(_) => Measured::default(),
        };
        (handed, error, measured)
    }

    /// `run` on a thread of its own, its result within a minute, or a hang
    /// named.
    fn within_a_minute<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
            let _ = send.send(outcome);
        });
        match receive.recv_timeout(Duration::from_secs(60)) {
            Ok(Ok(value)) => value,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(_) => panic!("the pipeline hung on the pause rule"),
        }
    }

    /// **Under the pause rule the oldest batch always finishes, and at most
    /// `2K` proved shards are held** (`docs/spec/streaming.md` §2). Eight
    /// workers over statements of every length about `K` — the last batch
    /// short among them — at `K` from 1 to 7, the proofs and openings random
    /// whiles: every batch is handed over once, in batch order, no run hangs,
    /// the held bound is asserted at every placing, and claims were held back.
    #[test]
    fn under_the_pause_rule_every_batch_is_handed_over_and_at_most_2k_held() {
        let paused = within_a_minute(|| {
            let mut paused = 0;
            for k in 1..=7u32 {
                for n in [1, k as usize, k as usize + 1, 5 * k as usize + 2] {
                    let (handed, error, measured) =
                        simulate(n, k, 8, k as u64 * 31 + n as u64, None);
                    let batches = n.div_ceil(k as usize) as u32;
                    assert_eq!(error, None);
                    assert_eq!(handed, (0..batches).collect::<Vec<_>>(), "K {k}, n {n}");
                    assert!(measured.held_shards <= 2 * k as usize, "K {k}, n {n}");
                    paused += measured.paused;
                }
            }
            paused
        });
        assert!(
            paused > 0,
            "eight workers over short batches ran ahead of the rule"
        );
    }

    /// **A failed opening ends every wait.** A batch's opening fails while
    /// workers wait on the pause rule for it: the stop wakes them, they claim
    /// nothing more, no batch after it is handed over, and the run ends with
    /// the error.
    #[test]
    fn a_failed_opening_wakes_every_claim_the_pause_rule_holds_back() {
        let (handed, error) = within_a_minute(|| {
            let (handed, error, _) = simulate(60, 3, 8, 7, Some(4));
            (handed, error)
        });
        assert_eq!(error, Some(4));
        assert_eq!(handed, [0, 1, 2, 3], "nothing past the failed batch");
    }

    /// **A stop ends every wait and admits nothing.** A claim the rule holds
    /// back is woken by the stop and admitted no more, so a failure never
    /// leaves a worker waiting, nor lets one claim past the bound.
    #[test]
    fn a_stop_ends_every_wait_and_admits_nothing() {
        let eager: Eager<usize, Opening> = Eager::new(verifier_core::runs_of(9, 2), 9);
        assert!(eager.admits(3), "batch 1 needs nothing handed over");
        assert!(!eager.admits(4), "batch 2 waits for batch 0");
        let woken = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                eager.wait_admitted(4);
                woken.fetch_add(1, Ordering::SeqCst);
            });
            std::thread::sleep(Duration::from_millis(20));
            assert_eq!(woken.load(Ordering::SeqCst), 0, "the claim waits");
            eager.stop();
        });
        assert_eq!(woken.load(Ordering::SeqCst), 1, "the stop woke it");
        assert!(!eager.admits(3), "nothing is admitted after a stop");
        eager.wait_admitted(8);
        assert_eq!(eager.handed_over(), 0);
    }

    /// A statement whose shard never arrives names it, and has a batch that
    /// never completed.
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
}
