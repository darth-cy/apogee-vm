//! The **streaming prover**: one execution proved as a block without the whole
//! trace ever being live. `docs/spec/streaming.md` specifies it.
//!
//! ```text
//! PASS 1 -- EXECUTE                      PASS 2 -- REEXECUTE + PROVE
//!   max_in_flight workers, one executor    the same, over the same execution,
//!                                          under the cut pass 1 fixed
//!   a worker with no shard claims one:     a worker with no shard claims one:
//!     it steps the guest until a buffer      it steps the guest until a buffer
//!     fills, and drops the shard             fills, fills that shard's
//!                                            columns, proves it, holds its
//!                                            columns for its batch, and opens
//!                                            the batch if the shard closed it
//!                                          at exit: the window shards, each
//!                                            opening the batch it closes
//!   the statement, then G1-G9              the block
//! ```
//!
//! Pass 1 fills each shard's `M` columns and commits them as the shard fills —
//! the window families' after the execution ends — so that the global
//! transcript absorbs every commitment before the memory challenges exist.
//! Pass 2 fills every column again and commits the `M` columns again, which a
//! shard's opening holds to pass 1's commitment: a pass that built different
//! columns makes a proof that fails.
//!
//! What differs from the archived path (`docs/spec/streaming.md` §6) is
//! **when** a column exists. Every absorption, every challenge and every proof
//! byte is what [`crate::prove_block`] produces over the same execution under
//! the same cut, by construction; `crates/prover/tests/block.rs` holds the
//! block it makes from an archive to the streamed block's bytes.
//!
//! What it buys is a working set that does not grow with the shard or cycle
//! count. `emulator::trace_run`'s output, about 300 bytes a cycle between the
//! memory event log and the family buffers, does not exist here: the executor
//! is [`emulator::StreamingRun`], which holds one partial buffer per family and
//! the last-access tables, and this module works at most `max_in_flight` shards
//! at a time, holding beside them what the proved shards' openings read
//! (`docs/spec/streaming.md` §1).
//!
//! **The work is pulled, never pushed** (`docs/spec/streaming.md` §5). There
//! is no producer running ahead of the workers: a worker that has finished its
//! shard claims the next one, and only then — and only if no shard the executor
//! already filled is waiting — does it step the guest, under the pipeline's one
//! lock, until a buffer fills. Everything a shard grows into —
//! its columns, its forward pass and its proof — is built by the worker that
//! claimed it, after it claimed it, so `max_in_flight` bounds every shard
//! heavier than rows. What outlives the worker is what its opening batch
//! reads, the shard's committed columns and openers, held until the batch's
//! last shard is proved: a batch is a range of statement order and the shards
//! are proved in fill order (`docs/spec/streaming.md` §2). The worker that
//! proves it opens the batch then, one opening at a time ([`crate::eager`]),
//! and under [`prove_block_streaming_events`] hands it to the caller, a
//! [`BatchReady`], before the next opening begins. Under a plan's **held
//! cap** ([`Pass2::held`]) each claimed shard is reserved until its batch's
//! opening ends, and a claim the cap does not hold waits while a batch is
//! closing, so what pass 2 holds stays within a cap at least its floor
//! ([`ProverSetup::held_floor`]; `docs/spec/streaming.md` §2).
//! And no worker waits on another, but for a claim a held cap refuses: there
//! is no fork-join round, so no barrier for the slowest shard of one to hold
//! the rest behind, and a batch closed while another is opened is left to the
//! worker opening that one.

use std::collections::VecDeque;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use emulator::{EmuError, GuestIo, ShardChunk, StreamedExecution, StreamingRun};
use rayon::prelude::*;
use trace::{build_boundary_finals, init_windows, plan_shards, FrameSlice, RowSlice};
use verifier_core::{
    statement_shards, window_height, BlockProof, BoundaryFinals, Commitment, GlobalChallenges,
    OpeningBatch, PublicInputs, ShardProof, VerifyingKey,
};

use constraints::PolyAddress;
use poly::MultilinearPoly;

use program::FamilyId;

#[cfg(feature = "debug-info")]
use crate::debug;
use crate::eager::Eager;
use crate::{
    check_rows, global_commit_of, memory_commitment, open_batch, public_inputs, shard_counts,
    window_of, BatchCut, GlobalCommitState, HeldShard, PlannedBatch, ProverError, ProverSetup,
    ProvingContext, ShardRows, ShardSource,
};

/// What a streaming run measured about itself.
///
/// It is a measurement and never an input: the block is byte-identical whatever
/// this says, and nothing in a proof reads it. Each pass has one wall clock,
/// and the executor's time is a **part** of it and not a slice beside it: the
/// guest is stepped by whichever worker needs the next shard while the others
/// work on theirs, so the two overlap (`docs/spec/streaming.md` §5).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StreamingReport {
    /// The execution's cycle count.
    pub cycles: u64,
    /// How many shards the statement holds.
    pub shards: usize,
    /// The most shards held at once in either pass, each claimed by a worker —
    /// or in one of the window families' rounds — and not yet finished: its
    /// rows, and whatever columns, forward pass and proof it had grown into
    /// so far. At most the larger of `pass1_max_in_flight` and
    /// `pass2_max_in_flight`, which are what the peak is a function of; each
    /// pass's own is its `pass 1 done` or `pass 2 done` debug line's.
    ///
    /// It does not count a shard the executor has filled and no worker has
    /// claimed yet. That is rows and nothing else, at most one shard of them
    /// per family — the executor's own buffers, under a new owner. Nor a
    /// proved shard held for its opening batch, which is `held_bytes`. A
    /// worker that opens the batch its shard closed counts that shard until
    /// the opening ends.
    pub peak_in_flight: usize,
    /// The shards pass 1 works at once, at most: its workers, and its window
    /// rounds' bound. Every entry point's `max_in_flight`, and
    /// [`prove_block_streaming_planned`]'s `pass1_in_flight`.
    pub pass1_max_in_flight: usize,
    /// The shards pass 2 works at once, at most: the plan's
    /// ([`Pass2::max_in_flight`]) under [`prove_block_streaming_planned`],
    /// `max_in_flight` at every other entry point; 0 where no pass 2 ran
    /// ([`witness_block_streaming`]). The two bounds are a report's two
    /// passes' concurrency, and the block depends on neither
    /// (`docs/spec/streaming.md` §5).
    pub pass2_max_in_flight: usize,
    /// The cut the statement's shards were opened under: the caller's, or the
    /// machine's, derived once pass 1 had fixed the statement
    /// (`docs/spec/streaming.md` §2).
    pub cut: BatchCut,
    /// How many opening batches the statement's shards were cut into.
    pub batches: usize,
    /// The most bytes pass 2 held for the openings at once: proved shards'
    /// committed columns and `M` and `W` openers ([`HeldShard::bytes`]), each
    /// from its GKR pass to the end of its batch's opening, which begins as
    /// soon as the batch's last shard is proved (`docs/spec/streaming.md` §2).
    /// It depends on the schedule, as the moments batches close do: a cut of
    /// one batch holds every shard at its peak at any schedule. Under a held
    /// cap at least its floor it is at most the cap
    /// (`docs/spec/streaming.md` §2, "The held cap").
    pub held_bytes: u64,
    /// The held cap pass 2 ran under, its plan's ([`Pass2::held`]): what it
    /// reserves for the openings at once, each claimed shard at its family's
    /// held bound until its batch's opening ends; `None` for none, at every
    /// entry point but [`prove_block_streaming_planned`].
    pub held_cap: Option<u64>,
    /// How many claims the held cap refused: a worker's, which waited for an
    /// opening to end, or a window round's next shard, which went to the
    /// round after. 0 without a cap.
    pub held_waits: u64,
    /// The openings' wall clock, every batch's summed: they run one at a time,
    /// beside the shards in flight. A part of `pass2_ns`.
    pub open_ns: u64,
    /// The openings' wall clock after the last shard was proved: from then to
    /// the end of the last opening, the tail no shard's proof overlaps. A part
    /// of `pass2_ns`.
    pub open_tail_ns: u64,
    /// Pass 1's wall clock: the execution, the statement and G1-G9.
    pub pass1_ns: u64,
    /// The executor's time in pass 1, summed over every step any worker took.
    /// A part of `pass1_ns`.
    pub pass1_execute_ns: u64,
    /// Pass 2's wall clock: the second execution, every shard's proof and
    /// every batch's opening.
    pub pass2_ns: u64,
    /// The executor's time in pass 2. A part of `pass2_ns`.
    pub pass2_execute_ns: u64,
}

/// One opening batch as the streaming prover opens it: what a recursion leaf
/// verifies of batch `[a, b)` (`docs/spec/orchestration.md` §2).
/// [`prove_block_streaming_events`] hands one over a batch, at the batch's
/// eager opening, before the block is done.
///
/// What every batch of a block shares, pass 1's statement and the key, is
/// shared and not copied; the shard proofs and the opening are copies of the
/// block's own.
#[derive(Clone, Debug)]
pub struct BatchReady {
    /// The batch's place in batch order.
    pub batch: usize,
    /// The block's batch count: a block of one batch is a leaf over the whole
    /// block, one of several a leaf a batch (`docs/spec/orchestration.md`
    /// §3).
    pub batches: usize,
    /// The batch's shard proofs, statement positions `opening.start` to
    /// `opening.end`, in order.
    pub shards: Vec<ShardProof>,
    /// Its opening: its range, the shape and mask it is opened under if the
    /// cut had a menu (`docs/spec/proof.md` §5.3), and the one Akita proof of
    /// its shards' claims and its padding shards'.
    pub opening: OpeningBatch,
    /// `glob`: the five memory challenges and the global state digest every
    /// shard of the block and its opening were proved under
    /// (`docs/spec/proof.md` §2, G8–G9).
    pub glob: GlobalChallenges,
    /// The statement as pass 1 fixed it: the strings, the shard counts, the
    /// window list, the boundary and the memory commitments. Its
    /// `memory_roots` is empty: each shard proof carries its roots, and the
    /// block's statement gathers them once every shard is proved.
    pub statement: Arc<PublicInputs>,
    /// The key the block is proved under.
    pub vk: Arc<VerifyingKey>,
    /// The layer it is proved at (`docs/spec/proof.md` §2).
    pub layer: u32,
}

/// What pass 1 fixed that a plan for pass 2 is made of
/// ([`prove_block_streaming_planned`]): the statement's shard counts, and the
/// order pass 2 claims its shards in, from which the held cap's floor is
/// computed ([`ProverSetup::held_floor`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pass1 {
    /// The statement's shard counts, one a family of its config, in the
    /// config's order (`docs/spec/proof.md` §1).
    pub counts: Vec<u32>,
    /// Every statement position once, in the order pass 2 claims its shard
    /// (`docs/spec/streaming.md` §2, "The floor"): the shards the execution
    /// fills, in the order it fills them, which pass 1 recorded and pass 2's
    /// execution repeats, then the window families' shards, in statement
    /// order.
    pub order: Vec<u32>,
}

/// What pass 2 runs under, as a plan made once pass 1 has fixed the
/// statement gives it ([`prove_block_streaming_planned`]): the cut the
/// statement's shards are opened in, the shards pass 2 works at once, and
/// its held cap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pass2 {
    /// The cut the statement's shards are opened in
    /// (`docs/spec/streaming.md` §2): it alone moves the block's bytes.
    pub cut: BatchCut,
    /// The shards pass 2 works at once, its workers and its window rounds'
    /// bound, at least 1. Pass 1's need not be it: what a worker holds in
    /// pass 1 is less (`docs/spec/streaming.md` §1).
    pub max_in_flight: usize,
    /// Its **held cap**, in bytes, or `None` for none
    /// (`docs/spec/streaming.md` §2, "The held cap"): each claimed shard is
    /// reserved at its family's held bound until its batch's opening ends,
    /// and a claim the cap does not hold waits while a batch is closing. At
    /// least the floor ([`ProverSetup::held_floor`]), what pass 2 holds for
    /// the openings never passes it, and no claim waits forever; below it a
    /// claim no opening can make room for passes it. `None` holds every
    /// shard until its batch's opening, however many batches close behind
    /// it, as every other entry point does. It moves no byte of the block.
    pub held: Option<u64>,
}

/// The hook a proof hands its batches to: called one batch at a time, so a
/// `FnMut` behind a lock no opening contends for.
type Hook<'h> = Mutex<dyn FnMut(BatchReady) + Send + 'h>;

/// A proof's hook and what every batch it hands over shares, built once the
/// cut is known.
struct Events<'h> {
    on_batch: &'h Hook<'h>,
    /// Every batch's first position, in batch order.
    starts: Vec<u32>,
    glob: GlobalChallenges,
    statement: Arc<PublicInputs>,
    vk: Arc<VerifyingKey>,
    layer: u32,
}

impl Events<'_> {
    /// Hand over the batch just opened, `shards` its proofs and `opening` its
    /// opening. The caller is the batch's opener, before the next opening
    /// begins (`crate::eager`), so the calls come one at a time, in the order
    /// the batches open.
    fn raise(&self, shards: &[ShardProof], opening: &OpeningBatch) {
        let batch = self
            .starts
            .binary_search(&opening.start)
            .expect("an opened batch is one of the cut's");
        let ready = BatchReady {
            batch,
            batches: self.starts.len(),
            shards: shards.to_vec(),
            opening: opening.clone(),
            glob: self.glob,
            statement: Arc::clone(&self.statement),
            vk: Arc::clone(&self.vk),
            layer: self.layer,
        };
        // A poisoned hook is one that panicked in another opener, and that
        // panic is what the caller re-raises.
        let mut on_batch = self.on_batch.lock().unwrap_or_else(PoisonError::into_inner);
        (*on_batch)(ready);
    }
}

/// The shards in flight every proving path in this repository uses: 8, the
/// owner's default since 2026-11-16, until a caller knows its machine better.
///
/// Measured that day on an r8i.8xlarge (32 threads) over the three business
/// guests at `2^20` execution shards:
/// - 4 → 8 cut prove time by 16–25%, for 10–13 GiB more peak, with the
///   CPU-seconds unchanged: the extra shards fill idle threads;
/// - 16 added nothing for an 11-shard statement, whose pipeline held at most
///   7 at once, and 4% for an 18-shard one.
pub const DEFAULT_MAX_IN_FLIGHT: usize = 8;

/// Prove one execution of `setup`'s program over `io` as a block, streaming.
///
/// `max_in_flight` is the backpressure: the number of workers, each holding at
/// most one shard at a time, and therefore what bounds the work in flight; the
/// columns held for the openings, and an opening's own tables, which the cut's
/// budget bounds, are beside it (`docs/spec/streaming.md` §1). It is an
/// argument and not a constant because the caller is the only one that knows
/// the machine, [`DEFAULT_MAX_IN_FLIGHT`] the default — a `2^20` `BITWISE` shard's forward pass alone is
/// 4.2 GiB (`docs/spec/streaming.md` §1). The work inside each shard runs on
/// rayon's pool, so
/// `RAYON_NUM_THREADS` is the cores the shards share and `max_in_flight` is
/// how many shards share them. It must be at least 1.
///
/// A worker claims a shard **before** anything heavier than its rows exists: it
/// steps the executor itself, and only when no filled shard is waiting. So the
/// shards no worker holds are rows, at most one per family — at exit every
/// family's partial buffer becomes a shard at once — and those are the buffers
/// the executor held anyway.
///
/// Under one cut the block does not depend on it. Shards are placed by their
/// statement position, each proof is a function of the global state and its
/// own columns alone, the opening batches are cut from the statement, and
/// `tests/streaming.rs` proves the bytes equal at `max_in_flight` 1 and 8.
/// Under the machine's cut it sizes the in-flight window the budget is left
/// from, so it can move the batches, and nothing else.
///
/// **The cut is the machine's.** Once pass 1 has fixed the statement, the
/// shards are cut into opening batches by [`ProverSetup::machine_cut`]: from
/// this machine's memory and cores and the statement's in-flight window,
/// [`crate::BATCH_CUT_VAR`] over it (`docs/spec/streaming.md` §2). The
/// variable is read before pass 1, and one that does not parse is
/// [`ProverError::Cut`] before any work. Two machines may cut one statement
/// differently: other openings, blocks the verifier accepts all the same.
///
/// **Each batch opens as soon as it closes.** Each proved shard's committed
/// columns and openers are held until the last shard of its opening batch
/// ([`ProverSetup::statement_batches`]) is proved; the worker, or the window round's
/// task, that proved that one opens the batch before it takes its next shard,
/// beside the shards still in flight, and the batch's columns go with its
/// opening. One opening runs at a time; a batch that closes meanwhile waits
/// for it, and batches waiting together open lowest first. No batch's
/// opening reads another's, so the order reaches no byte
/// (`docs/spec/streaming.md` §2). [`crate::OPEN_DELAY_VAR`], a measurement
/// switch read before pass 1 here and at every entry point that runs pass
/// 2, delays each opening, in its turn, to make closed batches back up; one
/// that does not parse is [`ProverError::OpenDelay`] before any work.
///
/// **Only an execution that exits 0 is proved.** Any other status is
/// [`ProverError::NonzeroExit`], the moment pass 1's execution ends and before
/// any shard is proven — but after pass 1 has committed the `M` columns of
/// every shard the execution filled, since the status exists only at the exit.
///
/// **The block is proved at `layer`**, the caller's (`docs/spec/proof.md`
/// §2): 0 for an app's block, `ℓ` for a recursion node's proof at layer `ℓ`.
/// G1 absorbs it, so the block verifies at that layer and no other. One above
/// `constants::MAX_LAYER`, 256, is [`ProverError::Layer`] before any work.
pub fn prove_block_streaming(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    layer: u32,
) -> Result<(BlockProof, StreamingReport), ProverError> {
    crate::check_layer(layer)?;
    crate::cut_override()?;
    stream(setup, io, max_in_flight, None, None, layer)
}

/// [`prove_block_streaming`], its shards opened in the batches `cut` makes
/// rather than the machine's: the same shard proofs and the same statement,
/// other openings, a block the verifier accepts all the same
/// (`docs/spec/proof.md` §5.1). The API's override, which
/// [`crate::BATCH_CUT_VAR`] does not reach: a test's way to a block of
/// several batches from a small statement, or to the batches a smaller
/// budget cuts, and a caller's way to one cut on every machine. At `layer`,
/// as [`prove_block_streaming`] proves. A cut no batch is opened under,
/// [`BatchCut::check`]'s refusal, is [`ProverError::Cut`] before any work.
pub fn prove_block_streaming_batched(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    cut: BatchCut,
    layer: u32,
) -> Result<(BlockProof, StreamingReport), ProverError> {
    crate::check_layer(layer)?;
    crate::check_cut(&cut)?;
    let fixed = move |_: &Pass1| {
        Ok(Pass2 {
            cut,
            max_in_flight,
            held: None,
        })
    };
    stream(setup, io, max_in_flight, Some(Box::new(fixed)), None, layer)
}

/// [`prove_block_streaming_batched`], handing each opening batch to
/// `on_batch` as it is opened (`docs/spec/orchestration.md` §2): the hook a
/// recursion tree starts a batch's leaf from while the block is still being
/// proved.
///
/// `on_batch` gets one [`BatchReady`] a batch, on the thread that opened the
/// batch, a pass-2 worker or a window round's task, before the next opening
/// begins: its calls come one at a time, in the order the batches open. That
/// is not batch order: a batch whose shards all fill mid-run opens before
/// batch 0, whose leading window shards exist only at exit
/// (`docs/spec/streaming.md` §2). It should hand the batch over and return,
/// since the next opening, and its caller's next shard, wait for it. A panic
/// in it reaches the caller as itself, as a shard's does.
///
/// **The cut is the caller's, made once pass 1 has fixed the statement.**
/// `cut` is called once, with the statement's shard counts, after pass 1 and
/// before pass 2, and the shards are opened in the batches what it returns
/// makes. A caller that sizes the cut to its machine reads the statement's
/// own in-flight window then ([`ProverSetup::window_bytes`]), as the
/// machine's cut does ([`ProverSetup::machine_cut`]), rather than a bound
/// taken before the counts exist; one with a fixed cut passes `|_| cut`.
///
/// The block is [`prove_block_streaming_batched`]'s under the cut `cut`
/// returns, byte for byte: the hook copies proofs and openings out of the
/// block and puts nothing in. At `layer`, the caller's
/// (`docs/spec/proof.md` §2), last as at every entry point: 0 for an app's
/// block. [`prove_block_streaming_planned`] with pass 2 at `max_in_flight`
/// too, under the cut `cut` returns and no held cap.
pub fn prove_block_streaming_events<C, F>(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    cut: C,
    on_batch: F,
    layer: u32,
) -> Result<(BlockProof, StreamingReport), ProverError>
where
    C: FnOnce(&[u32]) -> BatchCut,
    F: FnMut(BatchReady) + Send,
{
    let plan = move |pass1: &Pass1| {
        Ok(Pass2 {
            cut: cut(&pass1.counts),
            max_in_flight,
            held: None,
        })
    };
    prove_block_streaming_planned(setup, io, max_in_flight, plan, on_batch, layer)
}

/// [`prove_block_streaming_events`], pass 2 run under the caller's plan: the
/// cut the statement's shards are opened in, the shards pass 2 works at
/// once and its held cap, all made once pass 1 has fixed the statement
/// (`docs/spec/streaming.md` §2). The hook a scheduler admits a block's
/// pass 2 through: what pass 2 holds, its in-flight window, its batches'
/// openings and the floor of its held shards, is known only then, and pass
/// 1 holds less (§1).
///
/// Pass 1 runs at `pass1_in_flight`, at least 1. `plan` is then called once,
/// with what pass 1 fixed, a [`Pass1`] of the statement's shard counts and
/// the order pass 2 claims its shards in, after pass 1 and before pass 2:
///
/// - `Ok(Pass2 { cut, max_in_flight, held })`: pass 2 works `max_in_flight`
///   shards at once, opens them in the batches `cut` makes, and keeps what
///   it reserves for the openings within `held`, if it is `Some`
///   ([`Pass2::held`]; [`ProverSetup::held_floor`] is the least it keeps).
///   A `max_in_flight` of 0 is the caller's bug and panics there, as
///   `max_in_flight` 0 does at every entry point; a `cut` no batch is opened
///   under, [`BatchCut::check`]'s refusal, is [`ProverError::Cut`] there,
///   before any shard is proved.
/// - `Err(e)`: the block is refused there, `e` as it is, pass 1's work spent
///   and no shard proved. [`ProverError::Capacity`] is how a plan says the
///   block does not fit its worker even at one shard in flight.
///
/// Neither pass's concurrency nor the cap reaches a byte
/// (`docs/spec/streaming.md` §5): the block is
/// [`prove_block_streaming_batched`]'s under the cut the plan returns, at
/// any `pass1_in_flight`, `max_in_flight` and `held`, and `on_batch` gets its
/// batches as [`prove_block_streaming_events`] hands them over. The report
/// records both bounds ([`StreamingReport::pass1_max_in_flight`],
/// [`StreamingReport::pass2_max_in_flight`]), the cap and how often it held
/// a claim back ([`StreamingReport::held_cap`],
/// [`StreamingReport::held_waits`]). At `layer`, the caller's, last as at
/// every entry point.
pub fn prove_block_streaming_planned<P, F>(
    setup: &ProverSetup,
    io: &GuestIo,
    pass1_in_flight: usize,
    plan: P,
    on_batch: F,
    layer: u32,
) -> Result<(BlockProof, StreamingReport), ProverError>
where
    P: FnOnce(&Pass1) -> Result<Pass2, ProverError>,
    F: FnMut(BatchReady) + Send,
{
    crate::check_layer(layer)?;
    let on_batch = Mutex::new(on_batch);
    stream(
        setup,
        io,
        pass1_in_flight,
        Some(Box::new(plan)),
        Some(&on_batch),
        layer,
    )
}

/// The caller's plan for pass 2, made from what pass 1 fixed.
type PlanOf<'p> = Box<dyn FnOnce(&Pass1) -> Result<Pass2, ProverError> + 'p>;

/// Both passes, pass 1 at `pass1_in_flight` and pass 2 under the plan `given`
/// makes of what pass 1 fixed or, for `None`, under the machine's cut at
/// `pass1_in_flight` and no held cap, either made once pass 1 has fixed the
/// statement, handing each batch to `on_batch` as it is opened if there is
/// one, at `layer`, which the caller has checked.
fn stream<'h>(
    setup: &ProverSetup,
    io: &GuestIo,
    pass1_in_flight: usize,
    given: Option<PlanOf<'_>>,
    on_batch: Option<&'h Hook<'h>>,
    layer: u32,
) -> Result<(BlockProof, StreamingReport), ProverError> {
    assert!(pass1_in_flight >= 1, "max_in_flight must be at least 1");
    // The measurement switch that delays pass 2's openings, read once, here,
    // so one that does not parse is refused before any work
    // (`docs/spec/streaming.md` §2, "The opening delay").
    let delay = crate::open_delay()?;
    debug_only!(debug::banner("prove_block_streaming"));
    dlog!(
        Phase,
        "apogee stream   begin max_in_flight={} families={}",
        pass1_in_flight,
        setup.families.len()
    );
    let mut report = StreamingReport {
        pass1_max_in_flight: pass1_in_flight,
        ..StreamingReport::default()
    };
    let (global, done, order) = pass1(setup, io, pass1_in_flight, layer, &mut report)?;
    let counts = &global.statement.shard_counts;
    let fixed = Pass1 {
        counts: counts.clone(),
        order,
    };
    // Pass 2's plan, now that pass 1 has fixed the statement: the caller's,
    // whose refusal refuses the block here, or the machine's cut at pass 1's
    // bound.
    let derived = given
        .is_none()
        .then(|| setup.derive_cut(counts, pass1_in_flight))
        .transpose()?;
    let Pass2 {
        cut,
        max_in_flight,
        held,
    } = match given {
        Some(plan_of) => plan_of(&fixed)?,
        None => Pass2 {
            cut: derived
                .as_ref()
                .expect("derived where none is given")
                .cut
                .clone(),
            max_in_flight: pass1_in_flight,
            held: None,
        },
    };
    assert!(
        max_in_flight >= 1,
        "pass 2's max_in_flight must be at least 1: a plan of 0 is its caller's bug"
    );
    report.pass2_max_in_flight = max_in_flight;
    report.cut = cut.clone();
    report.held_cap = held;
    // A cut no batch is opened under, and under a menu no shape fits,
    // refused here: after pass 1, before pass 2.
    crate::check_cut(&cut)?;
    let batches = setup.statement_batches(counts, &cut)?;
    dlog!(
        Phase,
        "apogee stream   cut per={} budget={} batches={} in_flight={} held={} {}by={}",
        cut.per,
        cut.budget,
        batches.len(),
        max_in_flight,
        held.map_or("none".to_string(), |cap| {
            let floor = setup.held_floor(&fixed, &PlannedBatch::ranges(&batches), 0);
            format!("{cap} floor={floor}")
        }),
        match delay.is_zero() {
            true => String::new(),
            false => format!("delay_ms={} ", delay.as_millis()),
        },
        match &derived {
            None => "given".to_string(),
            Some(d) => format!(
                "{}{} memory={} cores={} window={}",
                if d.memory.is_some() {
                    "machine"
                } else {
                    "default"
                },
                if d.overridden { "+env" } else { "" },
                d.memory.map_or("unread".to_string(), |m| m.to_string()),
                d.cores,
                d.window
            ),
        }
    );
    // What every batch handed over shares, fixed now: pass 1's statement,
    // `glob` and the key.
    let events = on_batch.map(|on_batch| Events {
        on_batch,
        starts: batches.iter().map(|b| b.range[0]).collect(),
        glob: GlobalChallenges {
            memory: global.memory_challenges,
            digest: global.digest,
        },
        statement: Arc::new(global.statement.clone()),
        vk: Arc::new(setup.vk.clone()),
        layer,
    });
    let (proofs, openings) = pass2(
        setup,
        io,
        &global,
        &done,
        max_in_flight,
        batches,
        held,
        delay,
        events.as_ref(),
        &mut report,
    )?;
    let statement = public_inputs(&global, &proofs);
    let block = BlockProof {
        config: setup.program.config.clone(),
        statement,
        shards: proofs,
        openings,
    };
    block
        .shape()
        .map_err(|e| ProverError::Trace(format!("the streamed block is not well shaped: {e}")))?;
    Ok((block, report))
}

/// Which shard of which family, and where it sits in statement order.
type ShardId = (FamilyId, u32);

/// PASS 1: execute, commit every shard's `M` columns, and fix the statement.
///
/// A shard the execution fills is committed by the worker that claimed it,
/// and the window families' after the pipeline, over the final state, in
/// batches under the same bound; the commitments are placed in statement order
/// for the global transcript to absorb, at `layer` (`docs/spec/proof.md` §2).
/// Beside them, every statement position in the order pass 2 claims its
/// shard ([`Pass1::order`]): the fill order, which pass 2's execution
/// repeats, then the window shards in statement order, as both passes take
/// them.
fn pass1(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    layer: u32,
    report: &mut StreamingReport,
) -> Result<(GlobalCommitState, StreamedExecution, Vec<u32>), ProverError> {
    let started = Instant::now();
    let config = &setup.program.config;
    // A config with no window height is refused before the guest runs.
    window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;

    let run = StreamingRun::new(&setup.program.image, io, &setup.program.tables, config)
        .map_err(|e| ProverError::Trace(e.to_string()))?;
    let piped = pipeline(1, run, max_in_flight, &Open, |chunk| {
        let height = setup.registration(chunk.family).height;
        memory_commitment(
            setup,
            chunk.family,
            &chunk_source(setup, io, &chunk, height),
        )
    })?;
    report.pass1_execute_ns = piped.execute_ns;
    let mut peak = piped.peak_in_flight;
    let done = piped.done;
    let filled = piped.results;
    let fill_order = piped.order;
    report.cycles = done.execution.cycle_count;
    let ids: Vec<ShardId> = filled.iter().map(|(id, _)| *id).collect();
    let Record {
        windows,
        counts,
        boundary,
        status,
    } = record(setup, io, &done, &ids)?;
    // Every shard's memory commitment in statement order: the filled shards'
    // from the pipeline, the window families' now.
    let order = statement_shards(config, &counts);
    let mut commitments: Vec<Option<Commitment>> = vec![None; order.len()];
    for ((family, index), c) in filled {
        commitments[position(&order, family, index)] = Some(c);
    }
    let pending: Vec<ShardId> = order
        .iter()
        .zip(&commitments)
        .filter(|(_, c)| c.is_none())
        .map(|(id, _)| *id)
        .collect();
    let claims: Vec<u32> = fill_order
        .iter()
        .chain(&pending)
        .map(|&(family, index)| position(&order, family, index) as u32)
        .collect();
    for batch in pending.chunks(max_in_flight) {
        peak = peak.max(batch.len());
        let made = first_error(
            batch
                .par_iter()
                .map(|&(family, index)| {
                    let source = window_source(setup, io, &done, &windows, family, index);
                    memory_commitment(setup, family, &source)
                })
                .collect(),
        )?;
        for (&(family, index), c) in batch.iter().zip(made) {
            commitments[position(&order, family, index)] = Some(c);
        }
    }
    let memory_commitments: Vec<Commitment> = commitments
        .into_iter()
        .map(|c| c.expect("every statement shard is filled or a window shard"))
        .collect();
    report.peak_in_flight = report.peak_in_flight.max(peak);
    report.shards = order.len();

    let statement = PublicInputs {
        input: done.execution.io.input.clone(),
        output: done.execution.io.output.clone(),
        exit_status: status,
        shard_counts: counts,
        windows,
        boundary,
        memory_commitments,
        memory_roots: Vec::new(),
    };
    let global = global_commit_of(&setup.vk, statement, layer);
    report.pass1_ns = started.elapsed().as_nanos() as u64;
    dlog!(
        Phase,
        "apogee stream   pass 1 done shards={} ms={:.1} execute_ms={:.1} peak_in_flight={}/{}",
        report.shards,
        report.pass1_ns as f64 / 1e6,
        report.pass1_execute_ns as f64 / 1e6,
        peak,
        max_in_flight
    );
    Ok((global, done, claims))
}

/// The statement's variable-length record of a finished execution, and its
/// exit status.
struct Record {
    windows: Vec<u32>,
    counts: Vec<u32>,
    boundary: BoundaryFinals,
    status: u32,
}

/// The record pass 1 commits, all of it a function of the last-access tables
/// and the profile: the window list, the shard counts and the register/pc
/// boundary (`docs/spec/memory.md` §3.4, §4.1). `filled` is every shard the
/// execution filled.
fn record(
    setup: &ProverSetup,
    io: &GuestIo,
    done: &StreamedExecution,
    filled: &[ShardId],
) -> Result<Record, ProverError> {
    let config = &setup.program.config;
    let h = window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;
    let windows = init_windows(&done.state, h);
    let counts = shard_counts(config, &done.profile, &io.advice, &windows, h);
    let boundary = build_boundary_finals(&done.state);

    // **Only an execution that exits 0 is provable** (`docs/spec/proof.md`
    // §6, step 0). The status, `x10`'s final low word, exists once the guest
    // has exited, which is here: refused before a window shard is committed,
    // before the statement and before pass 2 proves any shard. The shards the
    // execution filled have had their `M` columns committed by now, and that
    // work is lost; a caller that would rather not pay it executes the guest
    // first, as `host::prove` does.
    let status = boundary.reg_values[9] as u32;
    if status != 0 {
        return Err(ProverError::NonzeroExit { status });
    }
    // A statement no verifier accepts, past `2^32` rows (`docs/spec/proof.md`
    // §1.1), is refused here too, before a window shard is committed.
    check_rows(config, &counts)?;

    // The cut the streaming executor made is the plan's, family by family. It
    // cannot differ -- both are `ceil(rows / height)` over the same rows, or
    // for a whole-call family the flushes, which the plan replays over the
    // profile's calls (`docs/spec/rx.md` §7) -- and an assertion is what says
    // so out loud rather than leaving the reader to check `flush_family` and
    // `push_rx` against `plan_shards`.
    let plan = plan_shards(&done.profile, config);
    for (family, count) in &plan.shards {
        let n = filled.iter().filter(|(f, _)| f == family).count();
        assert_eq!(
            n,
            *count as usize,
            "streaming: {} filled {n} shards and the plan counts {count}",
            program::family_name(*family)
        );
    }
    Ok(Record {
        windows,
        counts,
        boundary,
        status,
    })
}

/// The fill's view of a shard a streaming run has just filled.
///
/// The chunk's rows **are** the shard's, so the cut is index 0 over the chunk
/// itself; `chunk.index` is the shard's real index and goes in the source for
/// the fills that read it. A window family never arrives as a chunk.
fn chunk_source<'a>(
    setup: &'a ProverSetup,
    io: &'a GuestIo,
    chunk: &'a ShardChunk,
    height: u32,
) -> ShardSource<'a> {
    let rows = match &chunk.calls {
        Some(calls) => ShardRows::Invocations(FrameSlice::shard(calls, 0, height as usize)),
        None => ShardRows::Cycles(RowSlice::shard(&chunk.rows, 0, height as usize)),
    };
    ShardSource {
        program: &setup.program,
        input: &io.input,
        advice: &io.advice,
        rows,
        index: chunk.index,
        height: height as usize,
        window: 0,
    }
}

/// PASS 2: execute the identical guest again and prove each shard as it fills.
///
/// The executor is a pure function of `(image, io)` — no clock, no randomness,
/// no threads — so this pass runs the same cycles in the same order and cuts
/// the same shards. What it must not do is re-derive the *statement*: that is
/// pass 1's, absorbed and challenged already, and this pass asserts its own
/// execution agrees with it rather than recomputing it. A shard's opening holds
/// this pass's columns to pass 1's memory commitments, so a pass which built
/// different columns produces a proof that fails verification.
///
/// Each proved shard is held — its committed columns and openers
/// ([`HeldShard`]) — until its batch of `batches`, the cut's
/// ([`ProverSetup::statement_batches`]), closes: the worker or round task whose shard closes
/// a batch opens it at once, one opening at a time ([`Eager`]), and the
/// batch's shards go with its opening. The proofs and the batches come back
/// in statement order.
///
/// Under the held cap `held`, each shard is reserved at its family's held
/// bound as it is claimed, a worker's claim waits while the cap does not
/// hold it and a batch is closing, and a window round takes the shards the
/// cap admits (`docs/spec/streaming.md` §2, "The held cap"). `None` is the
/// pass without it.
///
/// Each opening sleeps `delay` first, in its turn: the measurement switch
/// [`crate::OPEN_DELAY_VAR`], zero where it is unset
/// (`docs/spec/streaming.md` §2, "The opening delay").
#[allow(clippy::too_many_arguments)]
fn pass2(
    setup: &ProverSetup,
    io: &GuestIo,
    global: &GlobalCommitState,
    pass1: &StreamedExecution,
    max_in_flight: usize,
    batches: Vec<PlannedBatch>,
    held: Option<u64>,
    delay: Duration,
    events: Option<&Events<'_>>,
    report: &mut StreamingReport,
) -> Result<(Vec<ShardProof>, Vec<OpeningBatch>), ProverError> {
    let started = Instant::now();
    let config = &setup.program.config;
    let order = statement_shards(config, &global.statement.shard_counts);
    let ctx = ProvingContext {
        setup,
        global: global.clone(),
    };
    report.batches = batches.len();

    // Each proved shard is placed by its statement position; the call that
    // places a batch's last shard opens it — or, while another opening runs,
    // leaves it to that one's caller — before it returns (`crate::eager`).
    // An opening takes its shards' held columns and passes their proofs
    // through, handing the batch to the caller's hook, if there is one,
    // before the next opening may begin.
    let eager: Eager<(ShardProof, HeldShard), (Vec<ShardProof>, OpeningBatch)> =
        Eager::capped(PlannedBatch::ranges(&batches), order.len(), held);
    // Under a cap, what admits a claim: its shard reserved in `eager` at its
    // family's held bound.
    let capped = held.map(|_| Capped {
        eager: &eager,
        order: &order,
        bounds: crate::held_bounds(&setup.families, config, &global.statement.shard_counts),
    });
    let gate: &dyn Gate = match &capped {
        Some(capped) => capped,
        None => &Open,
    };
    let open = |start: u32, shards: Vec<(ShardProof, HeldShard)>| {
        // The opening delay, in this opening's turn, so the batches that
        // close meanwhile wait behind it, held: a measurement's backlog.
        if !delay.is_zero() {
            std::thread::sleep(delay);
        }
        let (proofs, held): (Vec<ShardProof>, Vec<HeldShard>) = shards.into_iter().unzip();
        // The shape the cut planned the batch under, if any.
        let shape = batches
            .iter()
            .find(|b| b.range[0] == start)
            .and_then(|b| b.shape.clone());
        let opening = open_batch(&ctx, start, shape, held).0;
        if let Some(events) = events {
            events.raise(&proofs, &opening);
        }
        (proofs, opening)
    };
    let place = |family: FamilyId, index: u32, proof: ShardProof, held: HeldShard| {
        let bytes = held.bytes(setup) as u64;
        eager.place(position(&order, family, index), (proof, held), bytes, &open);
    };

    let run = StreamingRun::new(&setup.program.image, io, &setup.program.tables, config)
        .map_err(|e| ProverError::Trace(e.to_string()))?;
    let piped = pipeline(2, run, max_in_flight, gate, |chunk| {
        let (family, index) = (chunk.family, chunk.index);
        let height = setup.registration(family).height;
        // The fill takes the chunk, so the shard's rows go as soon as its
        // columns are filled: its commitments, its GKR pass and an opening
        // read none of them (`docs/spec/streaming.md` §1).
        let (proof, held) = prove_filled(&ctx, family, index, move || {
            crate::shard_columns_of(setup, family, &chunk_source(setup, io, &chunk, height))
        })?;
        // The worker opens what its shard closes before it gives the shard
        // back: an opening holds the worker's place in the window.
        place(family, index, proof, held);
        Ok(())
    })?;
    report.pass2_execute_ns = piped.execute_ns;
    let mut peak = piped.peak_in_flight;
    let done = piped.done;
    let mut filled = vec![false; order.len()];
    for ((family, index), ()) in piped.results {
        filled[position(&order, family, index)] = true;
    }

    // The two passes ran the same execution. Everything the statement carries
    // is checked here, cheaply, because a divergence would otherwise show up as
    // a proof nobody can verify and no message saying why.
    //
    // What is NOT compared is the last-access tables themselves: they are
    // `O(touched addresses)`, which for a large execution is tens of millions
    // of entries, and what the statement actually carries out of them is the
    // two things below. The window families' teardown *columns* are the
    // residue, which their openings hold to pass 1's commitments.
    assert_eq!(
        done.profile, pass1.profile,
        "streaming: the two passes ran different executions"
    );
    assert_eq!(
        done.execution, pass1.execution,
        "streaming: the two passes reached different results"
    );
    let h = window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;
    assert_eq!(
        init_windows(&done.state, h),
        global.statement.windows,
        "streaming: the two passes touched different RAM windows"
    );
    assert_eq!(
        build_boundary_finals(&done.state),
        global.statement.boundary,
        "streaming: the two passes left different boundary values"
    );

    // The window families last, over pass 2's own final state, in rounds under
    // the same bound; a round's task opens what its shard closes, as a worker
    // does.
    let windows = global.statement.windows.clone();
    let pending: Vec<ShardId> = order
        .iter()
        .zip(&filled)
        .filter(|(_, filled)| !**filled)
        .map(|(id, _)| *id)
        .collect();
    let mut rest: &[ShardId] = &pending;
    while !rest.is_empty() {
        let most = rest.len().min(max_in_flight);
        // Under a cap a round takes its next shards while the cap admits
        // them, in statement order, and the first always: every opening has
        // ended when a round begins, so no batch is closing then
        // (`docs/spec/streaming.md` §2, "The held cap"). No task waits on
        // the cap: a rayon task that did could hold the opening it waits for.
        let take = match &capped {
            None => most,
            Some(capped) => {
                let admitted = rest[..most]
                    .iter()
                    .take_while(|&&id| capped.reserve(id).is_ok())
                    .count();
                assert!(
                    admitted > 0,
                    "streaming: the held cap refused a window round's first shard"
                );
                admitted
            }
        };
        let (round, after) = rest.split_at(take);
        rest = after;
        peak = peak.max(round.len());
        first_error(
            round
                .par_iter()
                .map(|&(family, index)| {
                    let (proof, held) = prove_filled(&ctx, family, index, || {
                        let source = window_source(setup, io, &done, &windows, family, index);
                        crate::shard_columns_of(setup, family, &source)
                    })?;
                    place(family, index, proof, held);
                    Ok(())
                })
                .collect(),
        )?;
    }
    report.peak_in_flight = report.peak_in_flight.max(peak);

    if let Some(at) = eager.unplaced() {
        let (family, index) = order[at];
        return Err(ProverError::Trace(format!(
            "streaming: no shard ({}, {index}) reached pass 2",
            program::family_name(family)
        )));
    }
    // Every shard is placed, so every batch has closed and been opened; the
    // proofs come back batch by batch, which is statement order.
    let (opened, measured) = eager.finish();
    let mut proofs = Vec::with_capacity(order.len());
    let mut openings = Vec::with_capacity(opened.len());
    for (batch, opening) in opened {
        proofs.extend(batch);
        openings.push(opening);
    }
    report.held_bytes = measured.held_peak;
    report.held_waits = measured.waits;
    report.open_ns = measured.open_ns;
    report.open_tail_ns = measured.tail_ns;
    report.pass2_ns = started.elapsed().as_nanos() as u64;
    dlog!(
        Phase,
        "apogee stream   pass 2 done shards={} batches={} held_bytes={} waits={} open_ms={:.1} \
         tail_ms={:.1} ms={:.1} execute_ms={:.1} peak_in_flight={}/{}",
        proofs.len(),
        openings.len(),
        report.held_bytes,
        report.held_waits,
        report.open_ns as f64 / 1e6,
        report.open_tail_ns as f64 / 1e6,
        report.pass2_ns as f64 / 1e6,
        report.pass2_execute_ns as f64 / 1e6,
        peak,
        max_in_flight
    );
    Ok((proofs, openings))
}

/// The fill's view of window shard `(family, index)`: the execution's final
/// state, after it has exited.
fn window_source<'a>(
    setup: &'a ProverSetup,
    io: &'a GuestIo,
    done: &'a StreamedExecution,
    windows: &[u32],
    family: FamilyId,
    index: u32,
) -> ShardSource<'a> {
    let height = setup.registration(family).height;
    ShardSource {
        program: &setup.program,
        input: &done.execution.io.input,
        advice: &io.advice,
        rows: ShardRows::Window(&done.state),
        index,
        height: height as usize,
        window: window_of(family, index, windows, height),
    }
}

/// One shard's proof: `fill` makes its committed columns, then the GKR proof
/// over one base layer, and the shard held for its opening batch. Pass 2's
/// work on a shard, for a chunk a worker claimed and for a window shard
/// alike; what `fill` takes goes when it returns, a chunk's rows with it
/// (`docs/spec/streaming.md` §1).
fn prove_filled(
    ctx: &ProvingContext,
    family: FamilyId,
    index: u32,
    fill: impl FnOnce() -> Result<Vec<(PolyAddress, MultilinearPoly)>, ProverError>,
) -> Result<(ShardProof, HeldShard), ProverError> {
    #[cfg(feature = "debug-info")]
    let clock = debug::Clock::start();
    let columns = fill()?;
    #[cfg(feature = "debug-info")]
    let fill_ms = clock.ms();
    let (proof, held, _events) = crate::prove_shard_columns(ctx, family, index, columns);
    dlog!(
        Phase,
        family = family,
        "apogee stream   pass 2 proved {:<22} fill_ms={fill_ms} ms={}",
        debug::shard(family, index),
        clock.ms()
    );
    Ok((proof, held))
}

fn position(order: &[(FamilyId, u32)], family: FamilyId, index: u32) -> usize {
    order
        .iter()
        .position(|s| *s == (family, index))
        .unwrap_or_else(|| {
            panic!(
                "streaming: the statement has no shard ({}, {index})",
                program::family_name(family)
            )
        })
}

/// The results in order, or the **first** of them that failed — rayon's
/// `collect::<Result<_, _>>()` returns an unspecified error when more than one
/// task fails, and a diagnostic that named a different cycle on a different
/// machine would be one nobody could reproduce (`crate::phases::first_error`).
fn first_error<T>(results: Vec<Result<T, ProverError>>) -> Result<Vec<T>, ProverError> {
    results.into_iter().collect()
}

// ---------------------------------------------------------------------------
// The witness pass
// ---------------------------------------------------------------------------

/// One statement shard's committed columns, as pass 2 fills them for its
/// proof: what [`witness_block_streaming`] hands its caller, shard by shard.
pub struct ShardWitness {
    pub family: FamilyId,
    pub index: u32,
    /// Every committed column, `M`, `W` and `S`, multiplicities last: the
    /// family's fill and `trace::build_multiplicities`, which is what
    /// `prove_shard_columns` receives in pass 2.
    pub columns: Vec<(PolyAddress, MultilinearPoly)>,
    /// The statement's `ZERO_WINDOWS` list for a window family's shard, whose
    /// challenges read it (`verifier_core::shard_challenges`). Empty for a
    /// shard the execution fills: that shard exists before the list does,
    /// and its challenges do not read it.
    pub windows: Vec<u32>,
}

/// What [`witness_block_streaming`] leaves.
pub struct WitnessedBlock<T> {
    /// The statement pass 1 commits, without its memory commitments and
    /// roots: the streams, the exit status, the shard counts, the window list
    /// and the boundary.
    pub statement: PublicInputs,
    /// The caller's result for every statement shard, in statement order.
    pub shards: Vec<T>,
    /// Pass 1's fields of a [`StreamingReport`]: the cycle and shard counts,
    /// the most shards held at once and their bound, the wall clock and the
    /// executor's time. Its `pass2_max_in_flight` is 0: no pass 2 runs.
    pub report: StreamingReport,
}

/// Why [`witness_block_streaming`] stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError<E> {
    /// The executor stopped the guest: a fatal guest error, or
    /// `EmuError::CycleLimit` past the cap.
    Execution(EmuError),
    /// The prover refused, as pass 1 would: a nonzero exit status, or a
    /// column it cannot build.
    Prover(ProverError),
    /// The caller refused a shard.
    Work(E),
}

/// One execution of `setup`'s program over `io`, every statement shard's
/// committed columns built as pass 2 builds them and handed to `work`,
/// committing and proving nothing: the witness a proof of the execution would
/// be made from, for a caller that checks it first (`host::check`).
///
/// It is pass 1's execution, under a cap: `emulator::StreamingRun` stopped at
/// `max_cycles` (`emulator::run_bounded`), the same image, input and advice,
/// the same pipeline of `max_in_flight` workers, so the same bound on the
/// shards held at once (`docs/spec/streaming.md` §5), and the same statement,
/// whose record it returns. Where pass 1 commits a shard's `M` columns, this
/// fills every column, multiplicities included, through the fill pass 2's
/// proof takes them from, and calls `work` on them.
///
/// It opens nothing, so unlike pass 2 it holds no shard for an opening batch:
/// a shard's columns are moved into `work`, their one copy, and what outlives
/// the shard is `work`'s result alone.
///
/// The failure returned is the earliest, as the pipeline's is: in fill order
/// for the shards the execution fills, an executor failure after every shard
/// it filled, then the record's — a nonzero exit status — and then the window
/// shards' in statement order.
pub fn witness_block_streaming<T: Send, E: Send>(
    setup: &ProverSetup,
    io: &GuestIo,
    max_in_flight: usize,
    max_cycles: u64,
    work: impl Fn(ShardWitness) -> Result<T, E> + Sync,
) -> Result<WitnessedBlock<T>, WitnessError<E>> {
    assert!(max_in_flight >= 1, "max_in_flight must be at least 1");
    let started = Instant::now();
    let config = &setup.program.config;
    window_height(config).map_err(|e| WitnessError::Prover(ProverError::Trace(e.to_string())))?;
    let witness = |family, index, source: &ShardSource, windows: Vec<u32>| {
        let columns =
            crate::shard_columns_of(setup, family, source).map_err(WitnessError::Prover)?;
        work(ShardWitness {
            family,
            index,
            columns,
            windows,
        })
        .map_err(WitnessError::Work)
    };

    let run = StreamingRun::new_bounded(
        &setup.program.image,
        io,
        &setup.program.tables,
        config,
        max_cycles,
    )
    .map_err(WitnessError::Execution)?;
    let piped = pipeline_with(
        1,
        run,
        max_in_flight,
        &Open,
        |chunk| {
            let height = setup.registration(chunk.family).height;
            let source = chunk_source(setup, io, &chunk, height);
            witness(chunk.family, chunk.index, &source, Vec::new())
        },
        WitnessError::Execution,
    )?;
    let done = piped.done;
    let ids: Vec<ShardId> = piped.results.iter().map(|(id, _)| *id).collect();
    let Record {
        windows,
        counts,
        boundary,
        status,
    } = record(setup, io, &done, &ids).map_err(WitnessError::Prover)?;

    let order = statement_shards(config, &counts);
    let mut shards: Vec<Option<T>> = (0..order.len()).map(|_| None).collect();
    for ((family, index), result) in piped.results {
        shards[position(&order, family, index)] = Some(result);
    }
    // The window families last, over the final state, in batches under the
    // same bound, as pass 1 commits them.
    let pending: Vec<ShardId> = order
        .iter()
        .zip(&shards)
        .filter(|(_, result)| result.is_none())
        .map(|(id, _)| *id)
        .collect();
    let mut peak = piped.peak_in_flight;
    for batch in pending.chunks(max_in_flight) {
        peak = peak.max(batch.len());
        let made: Vec<Result<T, WitnessError<E>>> = batch
            .par_iter()
            .map(|&(family, index)| {
                let source = window_source(setup, io, &done, &windows, family, index);
                witness(family, index, &source, windows.clone())
            })
            .collect();
        for (&(family, index), result) in batch.iter().zip(made) {
            shards[position(&order, family, index)] = Some(result?);
        }
    }
    let report = StreamingReport {
        cycles: done.execution.cycle_count,
        shards: order.len(),
        peak_in_flight: peak,
        pass1_max_in_flight: max_in_flight,
        pass1_ns: started.elapsed().as_nanos() as u64,
        pass1_execute_ns: piped.execute_ns,
        ..StreamingReport::default()
    };
    let statement = PublicInputs {
        input: done.execution.io.input.clone(),
        output: done.execution.io.output.clone(),
        exit_status: status,
        shard_counts: counts,
        windows,
        boundary,
        memory_commitments: Vec::new(),
        memory_roots: Vec::new(),
    };
    Ok(WitnessedBlock {
        statement,
        shards: shards
            .into_iter()
            .map(|result| result.expect("every statement shard is filled or a window shard"))
            .collect(),
        report,
    })
}

// ---------------------------------------------------------------------------
// The pipeline
// ---------------------------------------------------------------------------

/// What [`pipeline`] hands back: every filled shard's result, in no particular
/// order, the order the execution filled them in, and what it left behind.
struct Piped<T> {
    results: Vec<(ShardId, T)>,
    /// Every shard the execution filled, in the order it filled them, which
    /// is the order they were claimed in.
    order: Vec<ShardId>,
    done: StreamedExecution,
    /// The executor's time, summed over every step any worker took.
    execute_ns: u64,
    /// The most shards claimed and not yet given back at once.
    peak_in_flight: usize,
}

/// What admits a claim (`docs/spec/streaming.md` §2, "The held cap"): pass
/// 2's held cap, [`Capped`], or nothing, [`Open`].
trait Gate: Sync {
    /// Admit shard `id`, the next in fill order, to be claimed, reserving
    /// what it holds; or refuse it, `Err` the ticket [`Gate::wait`] takes.
    fn reserve(&self, id: ShardId) -> Result<(), u64>;
    /// Wait until what refused `ticket` may have changed.
    fn wait(&self, ticket: u64);
    /// The pipeline has stopped: end every wait, and refuse nothing.
    fn stop(&self);
}

/// No gate: every claim at once, as without a cap.
struct Open;

impl Gate for Open {
    fn reserve(&self, _: ShardId) -> Result<(), u64> {
        Ok(())
    }
    fn wait(&self, _: u64) {}
    fn stop(&self) {}
}

/// Pass 2's held cap: each shard claimed reserved in the openings' counts,
/// [`Eager::reserve`], at its family's held bound, `bounds` by statement
/// position, `order` the statement's shards.
struct Capped<'a, T, R> {
    eager: &'a Eager<T, R>,
    order: &'a [ShardId],
    bounds: Vec<u64>,
}

impl<T: Send, R: Send> Gate for Capped<'_, T, R> {
    fn reserve(&self, (family, index): ShardId) -> Result<(), u64> {
        let at = position(self.order, family, index);
        self.eager.reserve(at, self.bounds[at])
    }
    fn wait(&self, ticket: u64) {
        self.eager.wait(ticket);
    }
    fn stop(&self) {
        self.eager.stop();
    }
}

/// **The pipeline**: `workers` threads over one executor, each claiming the
/// next shard the moment it has finished its own, and `work` run on every shard
/// the execution fills, which it takes, rows and all.
///
/// These are the prover's only threads, and this is its one lock but pass
/// 2's openings' ([`crate::eager`]), which `work` takes and the pipeline never
/// does (`docs/spec/streaming.md` §5). What they buy over fork-join is the one
/// thing fork-join cannot say: *start the next shard when any one finishes*,
/// with fewer shards in flight than the pool has cores.
///
/// Four properties, each a consequence of the structure rather than of a
/// schedule, which is what makes them hold on every machine:
///
/// - **The bound.** A worker holds one shard at a time and there are `workers`
///   of them, so at most `workers` shards exist in any form heavier than rows.
///   The workers are not rayon threads: rayon's pool runs the work *inside*
///   each shard, and a worker blocked on it cannot take a second shard the way
///   a rayon thread parked in a nested join steals a second task, so a thread
///   count would bound nothing.
/// - **Demand.** The executor runs only inside [`Source::next`], for the
///   worker claiming, and only when no shard it filled is waiting; so it never
///   runs ahead of the workers, and what waits is at most one shard of rows per
///   family ([`Source::admit`] asserts it).
/// - **No barrier.** A worker claims its next shard when its own is done, not
///   when its neighbours' are.
/// - **No deadlock and no lost failure.** There is one lock, never held while
///   a shard is worked or a batch opened, never taken twice, and held with the
///   openings' only as a claim's reservation takes that inside it, the
///   openings' never held while another is taken. A failure stops
///   every claim after it, and the one returned is the earliest in fill order,
///   which is the same one at any worker count ([`Source::fail`]). A panic
///   stops the claims too, and is re-raised as itself once every worker has
///   stopped.
///
/// `gate` admits each claim, the next shard in fill order: pass 2's held cap
/// may refuse one, and its worker waits outside the lock, the shard left
/// waiting and the executor unstepped, until an opening ends, and claims
/// again (`docs/spec/streaming.md` §2, "The held cap"). A stop ends every
/// wait, so a failure or a panic still ends the pipeline.
///
/// What it does not decide is anything a proof reads: the block is assembled by
/// statement position afterwards, so the order shards finish in reaches
/// nothing.
fn pipeline<T: Send>(
    pass: u8,
    run: StreamingRun<'_>,
    workers: usize,
    gate: &dyn Gate,
    work: impl Fn(ShardChunk) -> Result<T, ProverError> + Sync,
) -> Result<Piped<T>, ProverError> {
    pipeline_with(pass, run, workers, gate, work, |e| {
        ProverError::Trace(e.to_string())
    })
}

/// [`pipeline`] with its own error type: `stopped` is how an executor failure
/// reads as one, for [`witness_block_streaming`], whose caller matches on the
/// executor's own error rather than its text.
fn pipeline_with<T: Send, E: Send>(
    pass: u8,
    run: StreamingRun<'_>,
    workers: usize,
    gate: &dyn Gate,
    work: impl Fn(ShardChunk) -> Result<T, E> + Sync,
    stopped: fn(EmuError) -> E,
) -> Result<Piped<T>, E> {
    let source = Mutex::new(Source::new(pass, workers, run, stopped));
    let joined: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| scope.spawn(|| worker(&source, gate, &work)))
            .collect();
        handles.into_iter().map(|h| h.join()).collect()
    });
    let mut results = Vec::new();
    for outcome in joined {
        match outcome {
            Ok(mine) => results.extend(mine),
            // The worker's own panic, as itself: its message names the shard
            // and the invariant, and a wrapper would only bury them.
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }
    let source = source
        .into_inner()
        .expect("a poisoned pipeline is a worker's panic, and that was re-raised above");
    if let Some((_, error)) = source.failure {
        return Err(error);
    }
    Ok(Piped {
        results,
        order: source.order,
        done: source
            .done
            .expect("a pipeline that did not fail ran the guest to its exit"),
        execute_ns: source.execute_ns,
        peak_in_flight: source.peak,
    })
}

/// Why a worker's turn at the lock gives it no shard ([`Source::turn`]).
#[derive(Debug, PartialEq, Eq)]
enum NoShard {
    /// The gate refused the next shard: wait on the ticket, and try again.
    Refused(u64),
    /// Nothing is left to claim, or the pipeline has stopped.
    Done { stopped: bool },
}

/// One worker: claim a shard, work it, give it back, claim the next — until
/// nothing is left to claim or the pipeline has stopped. A claim `gate`
/// refuses waits outside the lock and is tried again.
fn worker<T, E>(
    source: &Mutex<Source<'_, E>>,
    gate: &dyn Gate,
    work: &impl Fn(ShardChunk) -> Result<T, E>,
) -> Vec<(ShardId, T)> {
    let _stop = StopOnPanic(source, gate);
    let mut mine = Vec::new();
    // The shard this worker last held, and whether its work failed: given back
    // in the same critical section that claims the next, so the count of shards
    // in flight never holds one twice or drops one.
    let mut held: Option<(u64, Option<E>)> = None;
    loop {
        let turn = {
            // A poisoned lock is a worker that panicked inside the executor,
            // and that panic is what the pipeline re-raises; a wait on the
            // gate would never see it.
            let Ok(mut shared) = source.lock() else {
                gate.stop();
                return mine;
            };
            if let Some((seq, failed)) = held.take() {
                shared.give_back(failed.map(|error| (seq, error)));
            }
            shared.turn(gate)
        };
        let (seq, chunk) = match turn {
            Ok(claimed) => claimed,
            Err(NoShard::Refused(ticket)) => {
                gate.wait(ticket);
                continue;
            }
            // A stop ends every claim's wait on the gate: a shard that failed
            // is never placed, and its batch, which a wait may be waiting
            // for, never opens.
            Err(NoShard::Done { stopped }) => {
                if stopped {
                    gate.stop();
                }
                return mine;
            }
        };
        let id = (chunk.family, chunk.index);
        // `work` takes the chunk, the shard's rows, and they go before the
        // next claim at the latest, so a worker never holds two shards' rows:
        // pass 2's as soon as its fill has read them (`docs/spec/streaming.md`
        // §1).
        match work(chunk) {
            Ok(result) => {
                mine.push((id, result));
                held = Some((seq, None));
            }
            Err(error) => held = Some((seq, Some(error))),
        }
    }
}

/// Stops the pipeline when the worker holding it unwinds, so that one shard's
/// panic costs the shards already in flight and not the rest of the block,
/// and ends every wait on its gate, which the panic's shard may never let
/// end.
struct StopOnPanic<'s, 'a, E>(&'s Mutex<Source<'a, E>>, &'s dyn Gate);

impl<E> Drop for StopOnPanic<'_, '_, E> {
    fn drop(&mut self) {
        // A poisoned lock means the panic was inside the executor, and every
        // other worker stops on the poison itself.
        if std::thread::panicking() {
            if let Ok(mut shared) = self.0.lock() {
                shared.stop = true;
            }
            self.1.stop();
        }
    }
}

/// What the workers share, behind the pipeline's one lock: the executor, the
/// shards it filled that no worker has claimed, and the counts.
struct Source<'a, E> {
    /// 1 or 2, for the log and the assertions.
    pass: u8,
    /// How many workers there are, which no count of claims may pass.
    workers: usize,
    /// The executor, until the guest exits.
    run: Option<StreamingRun<'a>>,
    /// What the execution left behind, once the guest has exited.
    done: Option<StreamedExecution>,
    /// Filled and not yet claimed, each with its place in fill order. Rows,
    /// and at most one shard of them per family ([`Source::admit`]).
    waiting: VecDeque<(u64, ShardChunk)>,
    /// How many shards the executor has filled: the next one's place.
    filled: u64,
    /// Every shard it filled, in fill order.
    order: Vec<ShardId>,
    /// Shards claimed and not yet given back, and the most there have been.
    working: usize,
    peak: usize,
    /// The executor's time, summed over every step any worker took.
    execute_ns: u64,
    /// The earliest failure in fill order, and its place.
    failure: Option<(u64, E)>,
    /// An executor failure, as a failure.
    stopped: fn(EmuError) -> E,
    /// A failure or a panic has happened: nothing more is claimed.
    stop: bool,
}

impl<'a, E> Source<'a, E> {
    fn new(
        pass: u8,
        workers: usize,
        run: StreamingRun<'a>,
        stopped: fn(EmuError) -> E,
    ) -> Source<'a, E> {
        Source {
            pass,
            workers,
            run: Some(run),
            done: None,
            waiting: VecDeque::new(),
            filled: 0,
            order: Vec::new(),
            working: 0,
            peak: 0,
            execute_ns: 0,
            failure: None,
            stopped,
            stop: false,
        }
    }

    /// A worker's turn: the next shard, with its place in fill order,
    /// claimed if `gate` admits it ([`Source::claim`]); refused if not, the
    /// shard left waiting; or none.
    fn turn(&mut self, gate: &dyn Gate) -> Result<(u64, ShardChunk), NoShard> {
        let Some(id) = self.next() else {
            return Err(NoShard::Done { stopped: self.stop });
        };
        gate.reserve(id).map_err(NoShard::Refused)?;
        Ok(self.claim().expect("the next shard waits"))
    }

    /// The next shard, with its place in fill order, for a worker that holds
    /// none: [`Source::next`]'s, taken; `None` once the execution is over and
    /// every shard it filled has been claimed, or once the pipeline has
    /// stopped.
    fn claim(&mut self) -> Option<(u64, ShardChunk)> {
        self.next()?;
        let (seq, chunk) = self.waiting.pop_front()?;
        self.working += 1;
        assert!(
            self.working <= self.workers,
            "streaming: pass {}: {} shards claimed by {} workers",
            self.pass,
            self.working,
            self.workers
        );
        self.peak = self.peak.max(self.working);
        dlog!(
            Phase,
            family = chunk.family,
            "apogee stream   pass {} take {:<22} fill#{} in_flight={}/{} waiting={}",
            self.pass,
            debug::shard(chunk.family, chunk.index),
            seq,
            self.working,
            self.workers,
            self.waiting.len()
        );
        Some((seq, chunk))
    }

    /// The next shard in fill order, not claimed: one waiting, or else the
    /// one the guest fills next; `None` once the execution is over and every
    /// shard it filled has been claimed, or once the pipeline has stopped.
    ///
    /// **This is the only place the guest is stepped**, for the worker that is
    /// claiming, and only when no filled shard is waiting: demand, and not a
    /// producer, is what moves the execution forward. A shard a gate refuses
    /// waits, so the guest is not stepped again until it is claimed.
    fn next(&mut self) -> Option<ShardId> {
        if self.stop {
            return None;
        }
        if self.waiting.is_empty() {
            let run = self.run.as_mut()?;
            let since = Instant::now();
            let stepped = match run.next_shards() {
                // The guest has exited: every partial buffer is now its
                // family's last shard. The window families' shards are not
                // the pipeline's (`docs/spec/streaming.md` §5).
                Ok(filled) if filled.is_empty() => {
                    match self.run.take().expect("the executor").finish() {
                        Ok((tail, done)) => {
                            self.done = Some(done);
                            Ok(tail)
                        }
                        Err(e) => Err(e),
                    }
                }
                stepped => stepped,
            };
            self.execute_ns += since.elapsed().as_nanos() as u64;
            match stepped {
                Ok(filled) => self.admit(filled),
                Err(e) => {
                    // Every shard filled before this step has been claimed —
                    // the executor steps only when none is waiting — so the
                    // failure's place is after all of them.
                    self.fail(self.filled, (self.stopped)(e));
                    return None;
                }
            }
        }
        self.waiting
            .front()
            .map(|(_, chunk)| (chunk.family, chunk.index))
    }

    /// Shards the executor has just filled, in the order it filled them.
    ///
    /// **At most one waits per family, and this is where that is enforced.** The
    /// executor steps only when nothing is waiting; one step fills at most one
    /// buffer a family — its cycle's, and a delegation call's families' — and the
    /// exit fills at most one per family. So a
    /// second shard of a family arriving while the first waits would mean
    /// production had run ahead of demand, which is the one thing it may not do.
    ///
    /// But an `RX_RUN` call's families: one call is one step, and it fills as
    /// many `RX_IO` and `RX_ROUNDS` shards as its entries take, and two of
    /// `RX_ARITH` or `RX_CHAL` where a buffer handed over short is followed by
    /// a call of exactly a shard's entries (`docs/spec/streaming.md` §4).
    fn admit(&mut self, filled: Vec<ShardChunk>) {
        for chunk in filled {
            let rx =
                program::delegation_families(constants::ecall::RX_RUN).any(|f| f == chunk.family);
            assert!(
                rx || self.waiting.iter().all(|(_, w)| w.family != chunk.family),
                "streaming: pass {}: the executor filled a second {} shard before a worker \
                 claimed the first -- production must follow demand (docs/spec/streaming.md §5)",
                self.pass,
                program::family_name(chunk.family)
            );
            self.order.push((chunk.family, chunk.index));
            self.waiting.push_back((self.filled, chunk));
            self.filled += 1;
        }
    }

    /// A worker is done with the shard it held; `failed` is that shard's place
    /// in fill order and its error, if its work failed.
    fn give_back(&mut self, failed: Option<(u64, E)>) {
        self.working -= 1;
        if let Some((seq, error)) = failed {
            self.fail(seq, error);
        }
    }

    /// Record a failure at `seq` in fill order, and stop every claim after it.
    ///
    /// **The earliest wins, which makes the answer the same at any worker
    /// count.** Shards are claimed in fill order, so every shard before the
    /// first failure recorded has already been claimed, and a claimed shard is
    /// always worked to its end; if one of them fails too, it is recorded here,
    /// and it is earlier. A diagnostic that named a different shard on a
    /// different machine would be one nobody could reproduce.
    fn fail(&mut self, seq: u64, error: E) {
        if self.failure.as_ref().is_none_or(|(at, _)| seq < *at) {
            self.failure = Some((seq, error));
        }
        self.stop = true;
    }
}

#[cfg(test)]
mod tests {
    //! The pipeline over a real execution and no proof. `guests/shards`'
    //! counted loop at `2^16` fills seventeen add/sub shards in mid-run and
    //! every other family's at exit, which is both of the executor's paths; the
    //! work each test does on a shard is a stand-in that costs nothing. What a
    //! shard's proof is does not reach the pipeline, so nothing here needs one —
    //! that the block is the same at any `max_in_flight` is
    //! `tests/streaming.rs`, `#[ignore]`d.

    use std::time::Duration;

    use constants::family;
    use loader::{load_elf, ProgramImage};
    use program::{decode_program, DecodedTables, ProgramParams};
    use verifier_core::VmConfig;

    use super::*;

    struct Guest {
        image: ProgramImage,
        tables: DecodedTables,
        config: VmConfig,
        io: GuestIo,
    }

    /// `guests/shards`, every family at `2^16`: 1,064,970 add/sub cycles.
    fn shards() -> Guest {
        let image = load_elf(&test_support::guest_elf("shards")).expect("shards loads");
        let params = ProgramParams {
            heights: [1 << 16; family::COUNT as usize],
            ..ProgramParams::defaults()
        };
        let (tables, config) = decode_program(&image, &params).expect("shards decodes");
        let io = GuestIo {
            input: Vec::new(),
            advice: Vec::new(),
        };
        Guest {
            image,
            tables,
            config,
            io,
        }
    }

    fn run(guest: &Guest) -> StreamingRun<'_> {
        StreamingRun::new(&guest.image, &guest.io, &guest.tables, &guest.config)
            .expect("shards starts")
    }

    fn rows(chunk: &ShardChunk) -> usize {
        chunk.rows.len()
    }

    /// Every shard the execution fills, in fill order, with its row count: the
    /// executor drained on one thread with no pipeline at all.
    fn reference(guest: &Guest) -> (Vec<(ShardId, usize)>, StreamedExecution) {
        let mut run = run(guest);
        let mut filled = Vec::new();
        loop {
            let ready = run.next_shards().expect("shards streams");
            if ready.is_empty() {
                break;
            }
            filled.extend(ready.iter().map(|c| ((c.family, c.index), rows(c))));
        }
        let (tail, done) = run.finish().expect("shards finishes");
        filled.extend(tail.iter().map(|c| ((c.family, c.index), rows(c))));
        (filled, done)
    }

    /// Every shard the execution fills is worked exactly once, at any worker
    /// count, and never more than `workers` of them at once — the bound read
    /// twice, once off the pipeline's own count and once off the intervals the
    /// work itself recorded, which is an observation the count cannot vouch for.
    #[test]
    fn every_filled_shard_is_worked_once_and_never_more_than_workers_at_once() {
        let guest = shards();
        let (want, done) = reference(&guest);
        let add_sub = want
            .iter()
            .filter(|((f, _), _)| *f == family::ADD_SUB_LUI_AUIPC)
            .count();
        assert!(
            add_sub >= 17,
            "shards fills its add/sub buffer in mid-run, which is the path under test: {add_sub}"
        );
        let mut sorted = want.clone();
        sorted.sort();

        for workers in [1, 3, 8] {
            let piped = pipeline(1, run(&guest), workers, &Open, |chunk| {
                let start = Instant::now();
                std::thread::sleep(Duration::from_millis(2));
                Ok((rows(&chunk), start, Instant::now()))
            })
            .expect("nothing here fails");

            let mut got: Vec<(ShardId, usize)> = piped
                .results
                .iter()
                .map(|(id, (n, ..))| (*id, *n))
                .collect();
            got.sort();
            assert_eq!(got, sorted, "{workers} workers: the shards worked");
            assert_eq!(piped.done.profile, done.profile, "{workers} workers");
            assert_eq!(piped.done.execution, done.execution, "{workers} workers");

            assert!(
                (1..=workers).contains(&piped.peak_in_flight),
                "{workers} workers: {} in flight",
                piped.peak_in_flight
            );
            let spans: Vec<(Instant, Instant)> = piped
                .results
                .iter()
                .map(|(_, (_, s, e))| (*s, *e))
                .collect();
            for (at, _) in &spans {
                let open = spans.iter().filter(|(s, e)| s <= at && at < e).count();
                assert!(
                    open <= workers,
                    "{workers} workers: {open} shards were being worked at once"
                );
            }
        }
    }

    /// **Demand drives the executor.** A claim steps the guest only when nothing
    /// it filled is waiting, and a claim made while a shard waits takes that
    /// shard without stepping at all; a second claim with the first still held
    /// is a second shard in flight. Single-threaded, so every count is exact.
    #[test]
    fn the_guest_is_stepped_only_for_a_claim_with_nothing_waiting() {
        let guest = shards();
        let (want, _) = reference(&guest);
        let mut source = Source::new(1, 2, run(&guest), |e| ProverError::Trace(e.to_string()));
        assert_eq!(source.filled, 0, "building the source steps nothing");

        let (first, a) = source.claim().expect("a first shard");
        let (second, b) = source.claim().expect("a second, with the first still held");
        assert_eq!((first, second), (0, 1), "claims are in fill order");
        assert_eq!(
            ((a.family, a.index), (b.family, b.index)),
            (want[0].0, want[1].0)
        );
        assert_eq!((source.working, source.peak), (2, 2));
        source.give_back(None);
        source.give_back(None);

        let mut claimed = 2;
        let mut without_a_step = 0;
        loop {
            let waiting = source.waiting.len();
            let filled = source.filled;
            let Some((seq, chunk)) = source.claim() else {
                break;
            };
            if waiting > 0 {
                assert_eq!(
                    source.filled, filled,
                    "a waiting shard was claimed and the guest was stepped anyway"
                );
                without_a_step += 1;
            }
            assert_eq!(seq, claimed, "claims are in fill order");
            assert_eq!((chunk.family, chunk.index), want[claimed as usize].0);
            claimed += 1;
            source.give_back(None);
        }
        assert!(
            without_a_step > 0,
            "the exit fills several families at once, so some claim found one waiting"
        );
        assert_eq!(
            claimed as usize,
            want.len(),
            "every filled shard was claimed"
        );
        assert_eq!(source.filled, claimed);
        assert_eq!(source.working, 0);
        assert!(source.run.is_none() && source.done.is_some());
    }

    /// The failure returned is the earliest in fill order, whatever the worker
    /// count — and it is a value, not a panic, so the caller can act on it.
    #[test]
    fn the_earliest_failure_in_fill_order_is_the_one_returned() {
        let guest = shards();
        let (want, _) = reference(&guest);
        // Every add/sub shard from the fifth on fails; the fifth is the answer.
        let fails = |(f, i): ShardId| f == family::ADD_SUB_LUI_AUIPC && i >= 4;
        let first = want
            .iter()
            .map(|(id, _)| *id)
            .find(|id| fails(*id))
            .expect("shards fills a fifth add/sub shard");
        for workers in [1, 4] {
            let error = pipeline(2, run(&guest), workers, &Open, |chunk| {
                let id = (chunk.family, chunk.index);
                if fails(id) {
                    Err(ProverError::Trace(format!("{id:?}")))
                } else {
                    Ok(())
                }
            })
            .err()
            .expect("a shard failed");
            assert_eq!(
                error,
                ProverError::Trace(format!("{first:?}")),
                "{workers} workers"
            );
        }
    }

    /// A panic in one shard's work reaches the caller as itself, and the
    /// pipeline does not hang on the shards it stopped claiming.
    #[test]
    fn a_panic_in_one_shard_reaches_the_caller_as_itself() {
        let guest = shards();
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            pipeline(1, run(&guest), 4, &Open, |chunk| {
                if (chunk.family, chunk.index) == (family::ADD_SUB_LUI_AUIPC, 2) {
                    panic!("add/sub shard two");
                }
                Ok(())
            })
        }));
        let panic = outcome.err().expect("the panic reached the caller");
        assert_eq!(
            panic.downcast_ref::<&str>(),
            Some(&"add/sub shard two"),
            "the worker's own payload, not a wrapper's"
        );
    }

    // -----------------------------------------------------------------------
    // A gate on the claims (`docs/spec/streaming.md` §2, "The held cap")
    // -----------------------------------------------------------------------

    /// A gate that refuses every claim, with the ticket 7.
    struct Refuse;

    impl Gate for Refuse {
        fn reserve(&self, _: ShardId) -> Result<(), u64> {
            Err(7)
        }
        fn wait(&self, _: u64) {}
        fn stop(&self) {}
    }

    /// **A refused claim leaves its shard waiting and the guest
    /// unstepped**: pausing the claims pauses the executor. The first turn
    /// steps the guest until a buffer fills, and the gate refuses that
    /// shard; turns after it, refused too, step nothing and claim nothing;
    /// a turn the gate admits claims that same shard, the first in fill
    /// order, without a step.
    #[test]
    fn a_refused_claim_leaves_its_shard_waiting_and_the_guest_unstepped() {
        let guest = shards();
        let (want, _) = reference(&guest);
        let mut source = Source::new(2, 2, run(&guest), |e| ProverError::Trace(e.to_string()));
        assert_eq!(source.turn(&Refuse).err(), Some(NoShard::Refused(7)));
        let filled = source.filled;
        assert!(filled >= 1 && source.waiting.len() as u64 == filled);
        for _ in 0..3 {
            assert_eq!(source.turn(&Refuse).err(), Some(NoShard::Refused(7)));
        }
        assert_eq!(source.filled, filled, "no step while the shard waits");
        assert_eq!(source.working, 0, "nothing claimed");
        let (seq, chunk) = source
            .turn(&Open)
            .expect("an admitted turn claims the shard waiting");
        assert_eq!((seq, (chunk.family, chunk.index)), (0, want[0].0));
        assert_eq!(source.filled, filled, "and steps nothing");
    }

    /// A gate that admits one claim at a time: a claim waits while another
    /// is reserved, until that one's work releases it — a held cap of one
    /// shard, the work standing in for its opening. A stop ends its waits
    /// and admits everything.
    #[derive(Default)]
    struct OneAtATime {
        /// Whether a claim is reserved, how many were released, and the
        /// stop.
        state: Mutex<(bool, u64, bool)>,
        released: std::sync::Condvar,
        refused: std::sync::atomic::AtomicU64,
    }

    impl OneAtATime {
        fn release(&self) {
            let mut state = self.state.lock().unwrap();
            state.0 = false;
            state.1 += 1;
            self.released.notify_all();
        }
    }

    impl Gate for OneAtATime {
        fn reserve(&self, _: ShardId) -> Result<(), u64> {
            let mut state = self.state.lock().unwrap();
            if state.0 && !state.2 {
                self.refused
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                return Err(state.1);
            }
            state.0 = true;
            Ok(())
        }
        fn wait(&self, ticket: u64) {
            let mut state = self.state.lock().unwrap();
            while state.1 == ticket && !state.2 {
                state = self.released.wait(state).unwrap();
            }
        }
        fn stop(&self) {
            self.state.lock().unwrap().2 = true;
            self.released.notify_all();
        }
    }

    /// `run` on a thread of its own, its result within a minute, or a hang
    /// named: a pipeline whose waits never end must fail, not hang.
    fn within_a_minute<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
            let _ = send.send(outcome);
        });
        match receive.recv_timeout(Duration::from_secs(60)) {
            Ok(Ok(value)) => value,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(_) => panic!("the pipeline hung on its gate's waits"),
        }
    }

    /// **The gate holds claims back, and every shard is still worked
    /// once.** Four workers under a gate of one claim at a time: claims
    /// are refused and wait, no two shards are reserved at once, and every
    /// shard the execution fills is worked once, in fill order, the order
    /// the pipeline reports.
    #[test]
    fn a_gate_holds_claims_back_and_every_shard_is_still_worked_once() {
        let (claims, refused, want) = within_a_minute(|| {
            let guest = shards();
            let (want, _) = reference(&guest);
            let gate = OneAtATime::default();
            let worked = Mutex::new(Vec::new());
            let piped = pipeline(2, run(&guest), 4, &gate, |chunk| {
                std::thread::sleep(Duration::from_millis(1));
                worked.lock().unwrap().push((chunk.family, chunk.index));
                gate.release();
                Ok(())
            })
            .expect("nothing here fails");
            let order: Vec<ShardId> = want.iter().map(|(id, _)| *id).collect();
            assert_eq!(piped.order, order, "the fill order");
            let refused = gate.refused.load(std::sync::atomic::Ordering::SeqCst);
            (worked.into_inner().unwrap(), refused, order)
        });
        assert_eq!(
            claims, want,
            "every shard once, one at a time, in fill order"
        );
        assert!(refused > 0, "claims were held back");
    }

    /// **A failure or a panic ends the waits on the gate.** Under a gate of
    /// one claim at a time, the fifth add/sub shard's work fails, or
    /// panics, without releasing its reservation, while other workers wait
    /// for it: the stop ends their waits, and the failure is the one
    /// returned, the panic the one re-raised.
    #[test]
    fn a_failure_or_a_panic_ends_the_waits_on_the_gate() {
        let fifth = (family::ADD_SUB_LUI_AUIPC, 4);
        let error = within_a_minute(move || {
            let guest = shards();
            let gate = OneAtATime::default();
            pipeline(2, run(&guest), 4, &gate, |chunk| {
                std::thread::sleep(Duration::from_millis(1));
                if (chunk.family, chunk.index) == fifth {
                    return Err(ProverError::Trace("the fifth".into()));
                }
                gate.release();
                Ok(())
            })
            .err()
        });
        assert_eq!(error, Some(ProverError::Trace("the fifth".into())));
        let outcome = within_a_minute(move || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let guest = shards();
                let gate = OneAtATime::default();
                pipeline(2, run(&guest), 4, &gate, |chunk| {
                    std::thread::sleep(Duration::from_millis(1));
                    if (chunk.family, chunk.index) == fifth {
                        panic!("the fifth");
                    }
                    gate.release();
                    Ok(())
                })
                .map(|_| ())
            }))
            .map_err(|panic| panic.downcast_ref::<&str>().copied())
        });
        assert_eq!(outcome, Err(Some("the fifth")), "the panic, as itself");
    }
}
