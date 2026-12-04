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
//! Its lock guards the counts alone. It is never held while an opening runs or
//! a shard is proved, and never held while another lock is taken, so it
//! cannot deadlock with the streaming pipeline's (`docs/spec/streaming.md`
//! §5).

use std::collections::BTreeSet;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Instant;

/// What the openings measured.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Measured {
    /// The most bytes held at once: placed shards whose batch's opening had
    /// not ended.
    pub(crate) held_peak: u64,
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
    measured: Measured,
    /// When the last opening ended.
    last_end: Option<Instant>,
}

impl<T, R> Eager<T, R> {
    /// The batches `batches`, a partition of `shards` statement positions in
    /// order (`docs/spec/proof.md` §5.1), none closed yet.
    pub(crate) fn new(batches: Vec<[u32; 2]>, shards: usize) -> Eager<T, R> {
        Eager {
            state: Mutex::new(State::new(batches, shards)),
        }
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
            next = {
                let mut state = self.lock();
                state.done(b, opening, began, ended);
                state.take()
            };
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
    /// order, none closed.
    fn new(batches: Vec<[u32; 2]>, shards: usize) -> State<T, R> {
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
            ready: BTreeSet::new(),
            running: false,
            count: 0,
            held: 0,
            measured: Measured::default(),
            last_end: None,
        }
    }

    /// Hold the shard at `at`; close its batch if it was the batch's last.
    fn put(&mut self, at: usize, shard: T, bytes: u64) {
        assert!(
            !self.placed[at],
            "eager: the shard at statement position {at} was proved twice"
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
    /// bytes are no longer held, and the next opening may run.
    fn done(&mut self, b: usize, opening: R, began: Instant, ended: Instant) {
        let [start, end] = self.batches[b];
        self.held -= self.bytes[start as usize..end as usize].iter().sum::<u64>();
        self.opened[b] = Some(opening);
        self.running = false;
        self.measured.open_ns += ended.duration_since(began).as_nanos() as u64;
        self.last_end = Some(ended);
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
}
