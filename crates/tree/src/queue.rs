//! The handover queue (`docs/spec/orchestration.md` §4.2): one queue between
//! a server's block slots and its leaf slots, bounded in bytes.
//!
//! - **Hand-over.** An opened batch is admitted when no older batch waits to
//!   be and its bytes fit beside the queue's; otherwise it waits, and its
//!   slot with it. While any hand-over waits, no block slot takes a new block
//!   ([`Queue::next_block`]).
//! - **Leaves.** A free leaf slot takes the oldest batch in the queue
//!   ([`Queue::take`]), whose bytes then leave the queue's count.
//! - **Freed bytes go to the oldest waiting batch first**: a younger batch is
//!   never admitted past an older one that waits, though it would fit.
//! - **`Q ≥ P`**: a batch over `P` is refused as it is handed over, a
//!   sizing-invariant error, and never waits for room it cannot have.
//!
//! A stop ([`Queue::stop`]) ends every wait at once: a hand-over's, a take's
//! and a block slot's.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Condvar, Mutex, MutexGuard};

/// A batch's **age**: its block's place in submission order, then its own in
/// batch order. The lower, the older.
pub type Age = (u64, usize);

/// Why a wait in the queue ended without its batch admitted or taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halt {
    /// The run stopped: another job failed.
    Stopped,
    /// The batch holds `size` bytes, past the queue's `P`, `bound`: a defect
    /// of the derivation, refused as it is handed over.
    Sizing { size: u64, bound: u64 },
}

struct State<T> {
    /// The batches admitted, by age, each with its bytes.
    queued: BTreeMap<Age, (u64, T)>,
    /// Their bytes.
    used: u64,
    /// The batches waiting to be admitted, by age.
    waiting: BTreeSet<Age>,
    /// The next block a block slot takes, and the workload's blocks.
    next: u64,
    blocks: u64,
    /// Block jobs that have ended: once every block's has, no batch is
    /// handed over again.
    ended: u64,
    stopped: bool,
    /// The most bytes the queue held at once.
    max_used: u64,
    /// Every admission's age, in admission order, where kept.
    log: Option<Vec<Age>>,
}

/// The handover queue of a run: `Q` bytes at most, `P` the most one batch may
/// hold.
pub struct Queue<T> {
    q: u64,
    p: u64,
    state: Mutex<State<T>>,
    changed: Condvar,
}

impl<T> Queue<T> {
    /// A queue of `q` bytes for a workload of `blocks` blocks, each batch at
    /// most `p` bytes, keeping every admission's age where `log`.
    pub fn new(q: u64, p: u64, blocks: u64, log: bool) -> Queue<T> {
        Queue {
            q,
            p,
            state: Mutex::new(State {
                queued: BTreeMap::new(),
                used: 0,
                waiting: BTreeSet::new(),
                next: 0,
                blocks,
                ended: 0,
                stopped: false,
                max_used: 0,
                log: log.then(Vec::new),
            }),
            changed: Condvar::new(),
        }
    }

    fn lock(&self) -> MutexGuard<'_, State<T>> {
        // A job that panicked holding the lock leaves the state as it was:
        // every change below is made whole before the guard drops.
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn wait<'a>(&self, guard: MutexGuard<'a, State<T>>) -> MutexGuard<'a, State<T>> {
        self.changed.wait(guard).unwrap_or_else(|e| e.into_inner())
    }

    /// The next block a free block slot takes, in submission order: none
    /// while a hand-over waits; `None` once every block is taken or the run
    /// has stopped.
    pub fn next_block(&self) -> Option<u64> {
        let mut s = self.lock();
        loop {
            if s.stopped || s.next == s.blocks {
                return None;
            }
            if s.waiting.is_empty() {
                let b = s.next;
                s.next += 1;
                return Some(b);
            }
            s = self.wait(s);
        }
    }

    /// A block job has ended, whatever its result: once every block's has, a
    /// leaf slot that finds the queue empty ends.
    pub fn block_ended(&self) {
        let mut s = self.lock();
        s.ended += 1;
        drop(s);
        self.changed.notify_all();
    }

    /// Hand `item` over at `age`, of `bytes`, returning once it is admitted:
    /// when no older batch waits and it fits beside the queue's bytes.
    /// Refused at once past `P`, [`Halt::Sizing`], and ended by a stop,
    /// [`Halt::Stopped`].
    pub fn hand_over(&self, age: Age, bytes: u64, item: T) -> Result<(), Halt> {
        if bytes > self.p {
            return Err(Halt::Sizing {
                size: bytes,
                bound: self.p,
            });
        }
        let mut s = self.lock();
        s.waiting.insert(age);
        loop {
            if s.stopped {
                s.waiting.remove(&age);
                drop(s);
                self.changed.notify_all();
                return Err(Halt::Stopped);
            }
            let oldest = s.waiting.first() == Some(&age);
            if oldest && s.used + bytes <= self.q {
                s.waiting.remove(&age);
                s.used += bytes;
                s.max_used = s.max_used.max(s.used);
                s.queued.insert(age, (bytes, item));
                if let Some(log) = s.log.as_mut() {
                    log.push(age);
                }
                drop(s);
                self.changed.notify_all();
                return Ok(());
            }
            s = self.wait(s);
        }
    }

    /// The oldest batch in the queue, for a free leaf slot, its bytes leaving
    /// the queue's count and going to the oldest waiting batch first; `None`
    /// once every block job has ended and the queue is empty, or the run has
    /// stopped.
    pub fn take(&self) -> Option<(Age, T)> {
        let mut s = self.lock();
        loop {
            if s.stopped {
                return None;
            }
            if let Some((age, (bytes, item))) = s.queued.pop_first() {
                s.used -= bytes;
                drop(s);
                self.changed.notify_all();
                return Some((age, item));
            }
            if s.ended == s.blocks && s.waiting.is_empty() {
                return None;
            }
            s = self.wait(s);
        }
    }

    /// Stop the run: every wait ends, and nothing is admitted or taken again.
    pub fn stop(&self) {
        let mut s = self.lock();
        s.stopped = true;
        drop(s);
        self.changed.notify_all();
    }

    /// Whether the run has stopped.
    pub fn stopped(&self) -> bool {
        self.lock().stopped
    }

    /// The most bytes it held at once.
    pub fn max_used(&self) -> u64 {
        self.lock().max_used
    }

    /// Its admissions' ages in order, where kept.
    pub fn log(&self) -> Option<Vec<Age>> {
        self.lock().log.clone()
    }

    /// Its bound, `Q`.
    pub fn bound(&self) -> u64 {
        self.q
    }
}
