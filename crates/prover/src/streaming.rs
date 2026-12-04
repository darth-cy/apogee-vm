//! The **streaming prover**: one execution proved as a block without the whole
//! trace ever being live. `docs/spec/streaming.md` specifies it.
//!
//! ```text
//! PASS 1 -- EXECUTE                      PASS 2 -- REEXECUTE + PROVE
//!   max_in_flight workers, one executor    the same, over the same execution,
//!                                          its batches runs of K
//!   a worker with no shard claims one:     a worker with no shard claims one:
//!     it steps the guest until a buffer      it steps the guest until a buffer
//!     fills, and drops the shard             fills, fills that shard's
//!                                            columns, proves it, holds its
//!                                            columns for its batch, and opens
//!                                            the batch if the shard closed it
//!                                          at exit: the window shards, each
//!                                            opening the batch it closes
//!   the statement in fill order, G1-G9    the block
//!   and every batch's boundary state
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
//! byte is what [`crate::prove_block`] produces over the same execution at the
//! same `K`, by construction; `crates/prover/tests/block.rs` holds the block it
//! makes from an archive to the streamed block's bytes.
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
//! last shard is proved: a batch is a run of `K` positions in statement order,
//! which is the order the execution fills its shards in
//! (`docs/spec/streaming.md` §2). The worker that proves it opens the batch
//! then, one opening at a time ([`crate::eager`]), and under
//! [`prove_block_streaming_events`] hands it to the caller, a [`BatchReady`],
//! before the next opening begins. And no worker waits on another: there is no
//! fork-join round, so no barrier for the slowest shard of one to hold the
//! rest behind, and a batch closed while another is opened is left to the
//! worker opening that one.

use std::collections::{HashMap, VecDeque};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use emulator::{EmuError, GuestIo, ShardChunk, StreamedExecution, StreamingRun};
use rayon::prelude::*;
use trace::{
    advice_window_count, build_boundary_finals, init_windows, plan_shards, FrameSlice, RowSlice,
};
use transcript::Digest;
use verifier_core::{
    position_window, runs_of, statement_shards, window_height, BlockProof, Boundaries,
    BoundaryFinals, BoundaryState, Commitment, GlobalChallenges, Kind, OpeningBatch,
    ProgramIdentity, PublicInputs, ShardProof, VmConfig, MAX_BATCH_SHARDS, MAX_STATEMENT_ROWS,
};

use constraints::PolyAddress;
use poly::MultilinearPoly;

use program::FamilyId;

#[cfg(feature = "debug-info")]
use crate::debug;
use crate::eager::Eager;
use crate::{
    check_rows, global_commit_bounded_of, memory_commitment, open_batch, shard_counts, window_of,
    GlobalCommitState, HeldShard, ProverError, ProverSetup, ProvingContext, ShardRows, ShardSource,
    SizeOf,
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
    /// so far. At most `max_in_flight`; each pass's own is its `pass 1 done`
    /// or `pass 2 done` debug line's.
    ///
    /// It does not count a shard the executor has filled and no worker has
    /// claimed yet. That is rows and nothing else, at most one shard of them
    /// per family — the executor's own buffers, under a new owner. Nor a
    /// proved shard held for its opening batch, which is `held_bytes`. A
    /// worker that opens the batch its shard closed counts that shard until
    /// the opening ends.
    pub peak_in_flight: usize,
    /// The shards pass 1 works at once, at most: its workers, and its window
    /// rounds' bound, the caller's `max_in_flight`.
    pub pass1_max_in_flight: usize,
    /// The shards pass 2 works at once, at most: the caller's
    /// `max_in_flight`; 0 where no pass 2 ran ([`witness_block_streaming`]).
    /// No proof depends on either (`docs/spec/streaming.md` §5).
    pub pass2_max_in_flight: usize,
    /// `K`, the batch size the statement's positions were cut by: batch `j`
    /// is `[jK, min((j + 1)K, n))` (`docs/spec/streaming.md` §2).
    pub k: u32,
    /// How many opening batches the statement's positions were cut into.
    pub batches: usize,
    /// The most bytes pass 2 held for the openings at once: proved shards'
    /// committed columns and `M` and `W` openers ([`HeldShard::bytes`]), each
    /// from its GKR pass to the end of its batch's opening, which begins as
    /// soon as the batch's last shard is proved (`docs/spec/streaming.md` §2).
    /// It depends on the schedule, as the moments batches close do.
    pub held_bytes: u64,
    /// The most proved shards held at once for the openings: at most `2K`,
    /// the pause rule's bound (`docs/spec/streaming.md` §2).
    pub held_shards: usize,
    /// The claims the pause rule held back, each counted once: a claim of a
    /// shard in batch `m` waits until batch `m − 2` has been opened and
    /// handed over (`docs/spec/streaming.md` §2).
    pub paused: u64,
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

/// A statement position as a handed-over batch carries it
/// (`docs/spec/orchestration.md` §2): its family, its window — G6a's second
/// lane, a window family's shard's window and 0 for any other
/// ([`verifier_core::position_window`]) — and its memory commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Position {
    pub family: FamilyId,
    pub window: u32,
    pub memory: Commitment,
}

/// The block's strings a batch carries: the input where the batch holds the
/// `PUBLIC_INPUT` shard, the output where it holds the `PUBLIC_OUTPUT` one,
/// each the whole string its public window's columns are checked against
/// (`docs/spec/orchestration.md` §2).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Strings {
    pub input: Option<Vec<u8>>,
    pub output: Option<Vec<u8>>,
}

/// One opening batch as the streaming prover hands it over: what a
/// recursion leaf needs of batch `[a, b)`, and nothing else
/// (`docs/spec/orchestration.md` §2).
///
/// It **owns everything it holds** and shares nothing with its block's slot
/// or another batch: its proofs and its opening, its part of the statement,
/// its boundary state with the cursor's values, the strings it holds the
/// windows of, and its key by handle — the key's identity, under which
/// storage holds the block's key, which a leaf loads into its own slot. Each
/// buffer is allocated at its final length, so [`BatchReady::bytes`], what it
/// holds at allocated capacity, is the length a deployment's bound `P`
/// counts. No closing input or claim rides in it: no leaf reads them.
#[derive(Clone, Debug)]
pub struct BatchReady {
    /// Its block's place in submission order. The prover proves one block
    /// and knows no other: it hands the batch over at 0, and a server's hook
    /// stamps the block's place before its queue admits the batch.
    pub block: u64,
    /// The batch's place in batch order.
    pub batch: usize,
    /// The block's batch count.
    pub batches: usize,
    /// The batch's shard proofs, statement positions `a` to `b − 1`.
    pub shards: Vec<ShardProof>,
    /// Its opening: `a`, `b` and the one Akita proof of its shards' claims.
    pub opening: OpeningBatch,
    /// Its positions `a … b − 1`: each one's family, window and memory
    /// commitment, the statement's.
    pub positions: Vec<Position>,
    /// `glob`: the five memory challenges and the global state digest every
    /// shard of the block and its opening were proved under
    /// (`docs/spec/proof.md` §2, G8–G9).
    pub glob: GlobalChallenges,
    /// Its **boundary state**, pass 1's at `a` (`docs/spec/proof.md` §10.1):
    /// `g_a`, and the cursor's values — the 33 counts and `z_a` — beside
    /// their seal `w_a`, which a leaf holds them to.
    pub start: BoundaryState,
    /// The strings, where it holds their public windows.
    pub strings: Strings,
    /// The key's handle: its identity.
    pub key: ProgramIdentity,
    /// The layer the block is proved at (`docs/spec/proof.md` §2).
    pub layer: u32,
}

impl BatchReady {
    /// What it holds, in bytes, at allocated capacity: itself, its proofs,
    /// its opening, its positions, its strings — every buffer at its
    /// capacity (`docs/spec/orchestration.md` §2, §7.1).
    pub fn bytes(&self) -> u64 {
        let positions: u64 = self
            .positions
            .iter()
            .map(|p| held::commitment(&p.memory))
            .sum();
        let strings = [&self.strings.input, &self.strings.output]
            .into_iter()
            .flatten()
            .map(held::vec)
            .sum::<u64>();
        std::mem::size_of::<BatchReady>() as u64
            + held::vec(&self.shards)
            + self.shards.iter().map(held::shard).sum::<u64>()
            + held::opening(&self.opening.opening)
            + held::vec(&self.positions)
            + positions
            + strings
    }
}

/// The allocated bytes of a handed-over batch's parts, each buffer at its
/// capacity: what [`BatchReady::bytes`] sums.
mod held {
    use pcs::proof::{Fold, Response, Scan, Tensor, Terminal};
    use verifier_core::{Commitment, Opening, ShardProof};

    /// A buffer's heap, at its capacity.
    pub(super) fn vec<T>(v: &Vec<T>) -> u64 {
        (v.capacity() * std::mem::size_of::<T>()) as u64
    }

    /// A buffer of buffers: its own and each one's.
    fn nested<T>(v: &Vec<Vec<T>>) -> u64 {
        vec(v) + v.iter().map(vec).sum::<u64>()
    }

    pub(super) fn commitment(c: &Commitment) -> u64 {
        nested(&c.0)
    }

    /// A shard proof's heap: its outputs, its witness commitment and its GKR
    /// proof's layers, each layer's rounds and final evaluations.
    pub(super) fn shard(p: &ShardProof) -> u64 {
        vec(&p.outputs)
            + commitment(&p.witness_commitment)
            + vec(&p.gkr.layers)
            + p.gkr
                .layers
                .iter()
                .map(|l| vec(&l.rounds) + vec(&l.final_evals))
                .sum::<u64>()
    }

    fn tensor(t: &Tensor) -> u64 {
        nested(&t.rounds)
    }

    fn scan(s: &Scan) -> u64 {
        nested(&s.rounds)
    }

    fn fold(f: &Fold) -> u64 {
        f.tensor.as_ref().map_or(0, tensor)
            + nested(&f.opening)
            + nested(&f.successor)
            + vec(&f.range)
            + f.range
                .iter()
                .map(|s| nested(&s.rounds) + vec(&s.claims))
                .sum::<u64>()
            + nested(&f.fused)
            + scan(&f.setup)
    }

    fn terminal(t: &Terminal) -> u64 {
        let response = match &t.response {
            Response::Rice(bytes) => vec(bytes),
            Response::Lanes(lanes) => vec(lanes),
        };
        tensor(&t.tensor)
            + nested(&t.partials)
            + response
            + nested(&t.quotients)
            + scan(&t.setup)
            + nested(&t.merge.rounds)
    }

    /// An opening's heap: its folds and its terminal.
    pub(super) fn opening(p: &Opening) -> u64 {
        vec(&p.folds) + p.folds.iter().map(fold).sum::<u64>() + terminal(&p.terminal)
    }
}

/// The sizes a handed-over batch is held to (`docs/spec/orchestration.md`
/// §4.6, §7.1): its deployment's derived bounds, which a server's hook
/// carries ([`Handover::limits`]) and a standalone [`Collect`] does not.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    /// `O_K`: the most a batch's opening allowance ([`crate::opening_allowance`])
    /// may be, held before the batch is opened.
    pub opening: Option<u64>,
    /// `P`: the most a [`BatchReady::bytes`] may be, held before the batch is
    /// handed over.
    pub batch: Option<u64>,
}

/// Where a block's opened batches go (`docs/spec/streaming.md` §1, §2): one
/// call a batch, in batch order, on the thread that opened it, before the
/// next opening begins.
pub trait Handover: Send {
    /// The limits each batch is held to; none unless the hook carries them.
    fn limits(&self) -> Limits {
        Limits::default()
    }

    /// Hand `batch` over, returning once it is admitted: a queue bounded in
    /// bytes may block until a leaf takes an older batch, and the block's
    /// next opening waits for it. An error is the block's: the prover stops,
    /// every wait ending.
    fn handover(&mut self, batch: BatchReady) -> Result<(), ProverError>;
}

/// A standalone caller's hook (`docs/spec/streaming.md` §1): it keeps every
/// batch it is handed and assembles the block from them
/// ([`Collect::into_block`]). It carries no limits.
#[derive(Debug, Default)]
pub struct Collect {
    batches: Vec<BatchReady>,
}

impl Handover for Collect {
    fn handover(&mut self, batch: BatchReady) -> Result<(), ProverError> {
        assert_eq!(
            batch.batch,
            self.batches.len(),
            "Collect: batches are handed over in batch order"
        );
        self.batches.push(batch);
        Ok(())
    }
}

impl Collect {
    /// The batches handed over so far, in batch order.
    pub fn batches(&self) -> &[BatchReady] {
        &self.batches
    }

    /// The `BlockProof` of `summary`'s header and the batches collected, in
    /// batch order: their positions spell the statement's order, its zero
    /// windows and its memory commitments, and their proofs and openings are
    /// the block's. The same bytes as a block assembled whole.
    ///
    /// Panics on batches that are not every batch of `summary`'s block.
    pub fn into_block(self, summary: &BlockSummary) -> BlockProof {
        assert_eq!(
            self.batches.len(),
            summary.batches,
            "Collect: every batch of the block is handed over before it is assembled"
        );
        let header = &summary.closing.header;
        let mut order = Vec::new();
        let mut windows = Vec::new();
        let mut memory_commitments = Vec::new();
        let mut shards = Vec::new();
        let mut openings = Vec::with_capacity(self.batches.len());
        for batch in self.batches {
            for position in batch.positions {
                order.push(position.family);
                if position.family == constants::family::ZERO_WINDOWS {
                    windows.push(position.window);
                }
                memory_commitments.push(position.memory);
            }
            shards.extend(batch.shards);
            openings.push(batch.opening);
        }
        BlockProof {
            config: header.config.clone(),
            statement: PublicInputs {
                input: header.input.clone(),
                output: header.output.clone(),
                exit_status: header.exit_status,
                shard_counts: header.shard_counts.clone(),
                order,
                windows,
                boundary: header.boundary.clone(),
                memory_commitments,
            },
            shards,
            openings,
        }
    }
}

/// A block's **header** (`docs/spec/orchestration.md` §2): its statement but
/// its positions — its config and counts, its strings, its exit status and
/// its boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockHeader {
    pub config: VmConfig,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub exit_status: u32,
    pub shard_counts: Vec<u32>,
    pub boundary: BoundaryFinals,
}

/// A block's **closing inputs** (`docs/spec/orchestration.md` §2): what its
/// closing reads of its statement once the positions are gone — its header,
/// and `z_n`, its last `ZERO_WINDOWS` window id, 0 where it has none, which
/// the final cursor seals beside the counts (`docs/spec/proof.md` §10.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosingInputs {
    pub header: BlockHeader,
    pub z_n: u32,
}

/// What [`prove_block_streaming`] returns of a block whose batches it handed
/// over (`docs/spec/streaming.md` §1): never the block, which a server never
/// assembles.
#[derive(Clone, Debug)]
pub struct BlockSummary {
    /// Its closing inputs.
    pub closing: ClosingInputs,
    /// Its key's handle: the key's identity.
    pub key: ProgramIdentity,
    /// Its claim, `(identity, io)`: the program's identity and the
    /// `io_digest` of its input and journal (`docs/spec/public-values.md`).
    pub claim: (ProgramIdentity, Digest),
    /// How many batches it handed over.
    pub batches: usize,
    pub report: StreamingReport,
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

/// `k` and `max_in_flight`, if a proof is made at them: `K` from 1 to
/// `MAX_BATCH_SHARDS` and at least one shard in flight, or
/// [`ProverError::Batch`], before any work (`docs/spec/streaming.md` §1).
pub(crate) fn check_batch(k: u32, max_in_flight: usize) -> Result<(), ProverError> {
    if !(1..=MAX_BATCH_SHARDS).contains(&k) {
        return Err(ProverError::Batch(format!(
            "K is from 1 to {MAX_BATCH_SHARDS}, not {k}"
        )));
    }
    if max_in_flight == 0 {
        return Err(ProverError::Batch(
            "max_in_flight is at least 1, not 0".into(),
        ));
    }
    Ok(())
}

/// Prove one execution of `setup`'s program over `io` as a block, streaming,
/// in batches of `K = k` positions, handing each batch to `handover` once it
/// is opened (`docs/spec/streaming.md` §1, §2), and return the block's
/// [`BlockSummary`]: a server's entry point, which never assembles the
/// block. A standalone caller collects the batches with [`Collect`] and
/// [`Collect::into_block`].
///
/// **The batches are runs of `K`** in statement order: batch `j` the positions
/// `[jK, min((j + 1)K, n))`, `n` the statement's (`verifier_core::runs_of`). The
/// statement's order is the execution's: the shards the executor fills, in
/// the order it fills them, then the window families' shards, which exist
/// only at exit, by ascending family id and each by index
/// (`docs/spec/proof.md` §1.2). So a batch completes as soon as the execution
/// has filled its shards and pass 2 proved them, mid-run, but for the batches
/// holding a shard that exists only at exit. The partition is a function of
/// `n` and `K` alone: no machine, schedule or shard's size moves it.
///
/// **The batches open in batch order, one at a time**, each once it is
/// complete and every batch before it has been opened and handed over; the
/// thread that opens a batch hands it to `handover`, a [`BatchReady`] that
/// owns what it holds, and opens the next complete one after it. The hook may
/// block, as a queue bounded in bytes does, and the next opening waits for
/// it. **The pause rule** bounds what is held: a claim of a shard in batch `m`
/// waits until batch `m − 2` has been opened and handed over, so at most `2K`
/// proved shards' held parts are held at once (`docs/spec/streaming.md` §2).
///
/// **The sizing invariants** (`docs/spec/orchestration.md` §4.6): where the
/// hook carries limits ([`Handover::limits`]), each batch's opening allowance
/// is held to `O_K` before it is opened, and its bytes to `P` before it is
/// handed over; a batch past either is [`ProverError::Sizing`], the block
/// stops, and every wait ends — a defect of the derivation, never a wait.
///
/// `max_in_flight` is the backpressure: the number of workers, each holding at
/// most one shard at a time; the shards held for the openings, and an
/// opening's own tables, are beside it (`docs/spec/streaming.md` §1). The
/// work inside each shard runs on rayon's pool, so `RAYON_NUM_THREADS` is the
/// cores the shards share and `max_in_flight` is how many shards share them.
/// No byte of a batch depends on it, on `K`'s schedule or on the hook.
///
/// **Only an execution that exits 0 is proved.** Any other status is
/// [`ProverError::NonzeroExit`], the moment pass 1's execution ends and before
/// any shard is proven. **And only a statement of at most `2^32` rows**: pass
/// 1 holds its running padded-row total to the cap before it keeps each
/// filled shard's commitment, and refuses the first shard past it,
/// [`ProverError::Rows`].
///
/// **The block is proved at `layer`**, the caller's (`docs/spec/proof.md`
/// §2): 0 for an app's block, `ℓ` for a recursion node's proof at layer `ℓ`.
/// One above `constants::MAX_LAYER`, 256, is [`ProverError::Layer`], and a `k`
/// outside 1 to `MAX_BATCH_SHARDS` or a `max_in_flight` of 0
/// [`ProverError::Batch`], before any work. [`crate::OPEN_DELAY_VAR`], a
/// measurement switch read before pass 1, delays each opening in its turn;
/// one that does not parse is [`ProverError::OpenDelay`] before any work.
pub fn prove_block_streaming<H: Handover>(
    setup: &ProverSetup,
    io: &GuestIo,
    k: u32,
    max_in_flight: usize,
    handover: &mut H,
    layer: u32,
) -> Result<BlockSummary, ProverError> {
    crate::check_layer(layer)?;
    check_batch(k, max_in_flight)?;
    // The measurement switch that delays pass 2's openings, read once, here,
    // so one that does not parse is refused before any work
    // (`docs/spec/streaming.md` §2, "The opening delay").
    let delay = crate::open_delay()?;
    debug_only!(debug::banner("prove_block_streaming"));
    dlog!(
        Phase,
        "apogee stream   begin k={} max_in_flight={} families={}",
        k,
        max_in_flight,
        setup.families.len()
    );
    let mut report = StreamingReport {
        pass1_max_in_flight: max_in_flight,
        pass2_max_in_flight: max_in_flight,
        k,
        ..StreamingReport::default()
    };
    let (global, done, boundaries) = pass1(setup, io, k, max_in_flight, layer, &mut report)?;
    let n = u32::try_from(global.statement.order.len())
        .expect("a statement of at most 2^32 rows has fewer than 2^32 positions");
    let batches = runs_of(n, k);
    dlog!(
        Phase,
        "apogee stream   batches k={} batches={} in_flight={} {}",
        k,
        batches.len(),
        max_in_flight,
        match delay.is_zero() {
            true => String::new(),
            false => format!("delay_ms={}", delay.as_millis()),
        }
    );
    let hook = Mutex::new(handover);
    pass2(
        setup,
        io,
        &global,
        &done,
        max_in_flight,
        Pass2 {
            batches,
            boundaries: &boundaries,
            delay,
            hook: &hook,
            layer,
        },
        &mut report,
    )?;
    let statement = global.statement;
    let io_digest = verifier_core::io_digest(&statement.input, &statement.output);
    let identity = setup.vk.identity;
    Ok(BlockSummary {
        closing: ClosingInputs {
            header: BlockHeader {
                config: setup.program.config.clone(),
                input: statement.input,
                output: statement.output,
                exit_status: statement.exit_status,
                shard_counts: statement.shard_counts,
                boundary: statement.boundary,
            },
            z_n: boundaries.end.cursor.last_zero,
        },
        key: identity,
        claim: (identity, io_digest),
        batches: report.batches,
        report,
    })
}

/// Which shard of which family.
type ShardId = (FamilyId, u32);

/// The **statement order** an execution fixes (`docs/spec/proof.md` §1.2):
/// `filled`, the shards the executor handed over in the order it handed them
/// over, the partial last shards at exit among them; then every other shard
/// `counts` gives, the window families', which exist only at exit, by
/// ascending family id and each family's by index. `counts` is one per family
/// of `config`, and `filled` holds no shard it does not count.
pub(crate) fn fill_order(config: &VmConfig, counts: &[u32], filled: &[ShardId]) -> Vec<ShardId> {
    let mut seen: Vec<u32> = vec![0; config.families.len()];
    for &(family, _) in filled {
        let at = config
            .families
            .iter()
            .position(|(f, _)| *f == family)
            .expect("a filled shard's family is a config family");
        seen[at] += 1;
    }
    let mut order = filled.to_vec();
    // `config.families` ascends by id.
    for ((family, _), (&count, &filled)) in config.families.iter().zip(counts.iter().zip(&seen)) {
        order.extend((filled..count).map(|index| (*family, index)));
    }
    order
}

/// PASS 1: execute, commit every shard's `M` columns, and fix the statement.
///
/// A shard the execution fills is committed by the worker that claimed it,
/// and the window families' after the pipeline, over the final state, in
/// rounds under the same bound. The statement's order is the execution's
/// ([`fill_order`]): the chunks in the order they arrived, then the window
/// shards. Its commitments are placed in that order for the global transcript
/// to absorb, at `layer` (`docs/spec/proof.md` §2), and the same pass over the
/// positions records each batch's boundary state at its first position, runs
/// of `k`, and the statement's end.
///
/// **The row cap holds as it runs**: before a filled shard is kept, its rows
/// and the window shards the exit will add as far as the run knows them are
/// held to `2^32` ([`RowCap`]); the first shard past it is refused,
/// [`ProverError::Rows`], and the run stops.
fn pass1(
    setup: &ProverSetup,
    io: &GuestIo,
    k: u32,
    max_in_flight: usize,
    layer: u32,
    report: &mut StreamingReport,
) -> Result<(GlobalCommitState, StreamedExecution, Boundaries), ProverError> {
    let started = Instant::now();
    let config = &setup.program.config;
    // A config with no window height is refused before the guest runs.
    window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;

    let run = StreamingRun::new(&setup.program.image, io, &setup.program.tables, config)
        .map_err(|e| ProverError::Trace(e.to_string()))?;
    let cap = RowCap::new(config, &io.advice)?;
    let piped = pipeline(1, run, max_in_flight, &Open, Some(cap), |chunk| {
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
    report.cycles = done.execution.cycle_count;
    let Record {
        windows,
        counts,
        boundary,
        status,
    } = record(setup, io, &done, &piped.order)?;
    // The statement order, and every position's memory commitment in it:
    // the filled shards' from the pipeline, the window families' now.
    let order = fill_order(config, &counts, &piped.order);
    let at = positions(&order);
    let mut commitments: Vec<Option<Commitment>> = vec![None; order.len()];
    for (id, c) in filled {
        commitments[at[&id]] = Some(c);
    }
    let pending: Vec<ShardId> = order[piped.order.len()..].to_vec();
    for round in pending.chunks(max_in_flight) {
        peak = peak.max(round.len());
        let made = first_error(
            round
                .par_iter()
                .map(|&(family, index)| {
                    let source = window_source(setup, io, &done, &windows, family, index);
                    memory_commitment(setup, family, &source)
                })
                .collect(),
        )?;
        for (id, c) in round.iter().zip(made) {
            commitments[at[id]] = Some(c);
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
        order: order.iter().map(|&(family, _)| family).collect(),
        windows,
        boundary,
        memory_commitments,
    };
    let (global, boundaries) = global_commit_bounded_of(&setup.vk, statement, layer, k);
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
    Ok((global, done, boundaries))
}

/// Each shard's statement position, `order` the statement's shards.
fn positions(order: &[ShardId]) -> HashMap<ShardId, usize> {
    order.iter().enumerate().map(|(p, id)| (*id, p)).collect()
}

/// Pass 1's **running row cap** (`docs/spec/streaming.md` §2): before it keeps
/// a filled shard's commitment, pass 1 adds the shard's height to its running
/// padded-row total and holds the total, with the rows of the window shards
/// the exit will add as far as the run knows them — `INIT_TEARDOWN`'s, the
/// public pair's, one a supplied advice window, and one a zero window the run
/// has touched so far — to `2^32` (`docs/spec/proof.md` §1.1). So pass 1 never
/// keeps more commitments than a statement at the cap has.
pub(crate) struct RowCap {
    /// Each family id's height in the config, 0 for one it lacks.
    heights: [u64; constants::family::COUNT as usize],
    /// The window height, which `ZERO_WINDOWS` is at.
    window: u32,
    /// The window shards known before any step: `INIT_TEARDOWN`'s, the
    /// public pair's and the supplied advice windows', their rows.
    known: u64,
    /// The filled shards' rows so far.
    filled: u64,
}

impl RowCap {
    /// The cap over `config`, the advice `advice` supplied.
    pub(crate) fn new(config: &VmConfig, advice: &[u8]) -> Result<RowCap, ProverError> {
        let window = window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;
        let mut heights = [0u64; constants::family::COUNT as usize];
        for &(family, height) in &config.families {
            heights[family as usize] = u64::from(height);
        }
        use constants::family as f;
        let known = heights[f::INIT_TEARDOWN as usize]
            + heights[f::PUBLIC_INPUT as usize]
            + heights[f::PUBLIC_OUTPUT as usize]
            + u64::from(advice_window_count(advice, window)) * heights[f::ADVICE_WINDOWS as usize];
        Ok(RowCap {
            heights,
            window,
            known,
            filled: 0,
        })
    }

    /// The shard of `family` just filled, `zero_windows` the zero windows the
    /// run has touched: kept, or refused with the rows that pass the cap.
    pub(crate) fn admit(&mut self, family: FamilyId, zero_windows: u64) -> Result<(), u64> {
        self.filled = self.filled.saturating_add(self.heights[family as usize]);
        let rows = self
            .filled
            .saturating_add(self.known)
            .saturating_add(zero_windows.saturating_mul(u64::from(self.window)));
        match rows > MAX_STATEMENT_ROWS {
            true => Err(rows),
            false => Ok(()),
        }
    }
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
    // §1.1), is refused here too, before a window shard is committed: the
    // running cap counted the exit's windows as far as the run knew them.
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

/// What pass 2 hands its batches over by: the runs of `K`, pass 1's boundary
/// states, the opening delay, the hook and the layer.
struct Pass2<'a, 'h, H> {
    batches: Vec<[u32; 2]>,
    boundaries: &'a Boundaries,
    delay: Duration,
    hook: &'a Mutex<&'h mut H>,
    layer: u32,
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
/// Its claims follow statement order, under **the pause rule**: a claim of a
/// shard in batch `m` waits until batch `m − 2` has been opened and handed
/// over ([`PauseRule`]), so at most `2K` proved shards are held. Each proved
/// shard is held — its committed columns and openers ([`HeldShard`]) — until
/// its batch is opened: the worker whose shard completes a batch opens it once
/// every batch before it is handed over, hands it over and opens the next
/// complete one ([`Eager`]); the window shards come in rounds, each the next
/// shards the rule admits at once, at most `max_in_flight`, and the round's
/// own thread opens and hands over what the round completes once its tasks
/// have ended (`docs/spec/streaming.md` §2).
///
/// Each opening sleeps `delay` first, in its turn: the measurement switch
/// [`crate::OPEN_DELAY_VAR`], zero where it is unset
/// (`docs/spec/streaming.md` §2, "The opening delay").
fn pass2<H: Handover>(
    setup: &ProverSetup,
    io: &GuestIo,
    global: &GlobalCommitState,
    pass1: &StreamedExecution,
    max_in_flight: usize,
    args: Pass2<'_, '_, H>,
    report: &mut StreamingReport,
) -> Result<(), ProverError> {
    let started = Instant::now();
    let config = &setup.program.config;
    let order = statement_shards(config, &global.statement);
    let at = positions(&order);
    let ctx = ProvingContext {
        setup,
        global: global.clone(),
    };
    let k = report.k;
    report.batches = args.batches.len();
    let handoff = Handoff {
        setup,
        shared: Shared {
            config,
            statement: &global.statement,
            order: &order,
            boundaries: args.boundaries,
            glob: GlobalChallenges {
                memory: global.memory_challenges,
                digest: global.digest,
            },
            key: setup.vk.identity,
            layer: args.layer,
            batches: args.batches.len(),
            k,
        },
        limits: args
            .hook
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .limits(),
        hook: args.hook,
    };

    // Each proved shard is placed by its statement position; the call that
    // places a batch's last shard opens it once every batch before it is
    // handed over — or leaves it to the opener of the batch before it — and
    // hands it over before it returns (`crate::eager`).
    let eager: Eager<(ShardProof, HeldShard), ()> =
        Eager::bounded(args.batches, order.len(), Some(2 * k as usize));
    let delay = args.delay;
    let open = |start: u32, shards: Vec<(ShardProof, HeldShard)>| -> Result<(), ProverError> {
        // The opening delay, in this opening's turn, so the batches that
        // complete meanwhile wait behind it, held: a measurement's backlog.
        if !delay.is_zero() {
            std::thread::sleep(delay);
        }
        let (proofs, held): (Vec<ShardProof>, Vec<HeldShard>) = shards.into_iter().unzip();
        handoff.check_opening(start, &held)?;
        let opening = open_batch(&ctx, start, held).0;
        handoff.hand_over(start, proofs, opening)
    };
    let position = |family: FamilyId, index: u32| -> usize {
        *at.get(&(family, index)).unwrap_or_else(|| {
            panic!(
                "streaming: the statement has no shard ({}, {index})",
                program::family_name(family)
            )
        })
    };

    let run = StreamingRun::new(&setup.program.image, io, &setup.program.tables, config)
        .map_err(|e| ProverError::Trace(e.to_string()))?;
    let gate = PauseRule {
        eager: &eager,
        at: &at,
    };
    let piped = pipeline(2, run, max_in_flight, &gate, None, |chunk| {
        let (family, index) = (chunk.family, chunk.index);
        let height = setup.registration(family).height;
        // The fill takes the chunk, so the shard's rows go as soon as its
        // columns are filled: its commitments, its GKR pass and an opening
        // read none of them (`docs/spec/streaming.md` §1).
        let (proof, held) = prove_filled(&ctx, family, index, move || {
            crate::shard_columns_of(setup, family, &chunk_source(setup, io, &chunk, height))
        })?;
        // The worker opens and hands over what its shard lets open before it
        // gives the shard back: an opening holds the worker's place in the
        // window.
        let bytes = held.bytes(setup) as u64;
        eager.place_or(position(family, index), (proof, held), bytes, &open)
    })?;
    report.pass2_execute_ns = piped.execute_ns;
    let mut peak = piped.peak_in_flight;
    let done = piped.done;
    // The two passes filled the same shards in the same order: pass 2's claims
    // are statement order's head.
    assert_eq!(
        piped.order[..],
        order[..piped.order.len()],
        "streaming: the two passes filled their shards in different orders"
    );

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

    // The window families last, in statement order, over pass 2's own final
    // state, in rounds under the pause rule: each round the next shards the
    // rule admits at once, at most `max_in_flight` and at least one — every
    // batch before its first shard's is handed over, the round before it
    // having ended with its openings — proved on rayon's pool, whose tasks
    // open nothing; then the round's own thread opens and hands over, in batch
    // order, what the round completed (`docs/spec/streaming.md` §2).
    let windows = global.statement.windows.clone();
    let mut next = piped.order.len();
    while next < order.len() {
        assert!(
            eager.admits(next),
            "streaming: a window round's first shard waits on the pause rule"
        );
        let mut end = next + 1;
        while end < order.len() && end - next < max_in_flight && eager.admits(end) {
            end += 1;
        }
        let round = &order[next..end];
        peak = peak.max(round.len());
        first_error(
            round
                .par_iter()
                .map(|&(family, index)| {
                    let (proof, held) = prove_filled(&ctx, family, index, || {
                        let source = window_source(setup, io, &done, &windows, family, index);
                        crate::shard_columns_of(setup, family, &source)
                    })?;
                    let bytes = held.bytes(setup) as u64;
                    eager.place_held(position(family, index), (proof, held), bytes);
                    Ok(())
                })
                .collect(),
        )?;
        eager.open_ready(&open)?;
        next = end;
    }
    report.peak_in_flight = report.peak_in_flight.max(peak);

    if let Some(at) = eager.unplaced() {
        let (family, index) = order[at];
        return Err(ProverError::Trace(format!(
            "streaming: no shard ({}, {index}) reached pass 2",
            program::family_name(family)
        )));
    }
    // Every shard is placed, so every batch is complete and was opened and
    // handed over, in batch order.
    let (_, measured) = eager.finish();
    report.held_bytes = measured.held_peak;
    report.held_shards = measured.held_shards;
    report.paused = measured.paused;
    report.open_ns = measured.open_ns;
    report.open_tail_ns = measured.tail_ns;
    report.pass2_ns = started.elapsed().as_nanos() as u64;
    dlog!(
        Phase,
        "apogee stream   pass 2 done shards={} batches={} held_bytes={} held_shards={} \
         paused={} open_ms={:.1} tail_ms={:.1} ms={:.1} execute_ms={:.1} peak_in_flight={}/{}",
        order.len(),
        report.batches,
        report.held_bytes,
        report.held_shards,
        report.paused,
        report.open_ns as f64 / 1e6,
        report.open_tail_ns as f64 / 1e6,
        report.pass2_ns as f64 / 1e6,
        report.pass2_execute_ns as f64 / 1e6,
        peak,
        max_in_flight
    );
    Ok(())
}

/// **The pause rule** as pass 2's pipeline gate (`docs/spec/streaming.md`
/// §2): a claim of the shard at statement position `p`, of batch `m`, is
/// admitted once batch `m − 2` has been opened and handed over; refused, its
/// worker waits outside the pipeline's lock, the shard left unclaimed and the
/// executor unstepped, until a hand-over or a stop.
struct PauseRule<'e, T, R> {
    eager: &'e Eager<T, R>,
    at: &'e HashMap<ShardId, usize>,
}

impl<T: Send, R: Send> Gate for PauseRule<'_, T, R> {
    fn reserve(&self, id: ShardId) -> Result<(), u64> {
        let at = self.at[&id];
        match self.eager.admits(at) {
            true => Ok(()),
            false => Err(at as u64),
        }
    }
    fn wait(&self, ticket: u64) {
        self.eager.wait_admitted(ticket as usize);
    }
    fn stop(&self) {
        self.eager.stop();
    }
    fn stopped(&self) -> bool {
        self.eager.stopped()
    }
}

/// What every batch of a block hands over shares, fixed once pass 1 has fixed
/// the statement: what [`Shared::ready`] makes each [`BatchReady`] of.
struct Shared<'a> {
    config: &'a VmConfig,
    statement: &'a PublicInputs,
    /// The statement's shards, `(family, index)` a position.
    order: &'a [ShardId],
    boundaries: &'a Boundaries,
    glob: GlobalChallenges,
    key: ProgramIdentity,
    layer: u32,
    batches: usize,
    k: u32,
}

impl Shared<'_> {
    /// The batch at `start`, its proofs `proofs` and its opening `opening`,
    /// as it is handed over: every buffer its own, at its final length — its
    /// positions the statement's, its boundary state pass 1's at `start`, the
    /// strings where it holds their windows, the key by its handle.
    fn ready(&self, start: u32, proofs: &[ShardProof], opening: &OpeningBatch) -> BatchReady {
        let batch = (start / self.k) as usize;
        let positions: Vec<Position> = (opening.start as usize..opening.end as usize)
            .map(|p| {
                let (family, index) = self.order[p];
                Position {
                    family,
                    window: position_window(self.config, &self.statement.windows, family, index),
                    memory: self.statement.memory_commitments[p].clone(),
                }
            })
            .collect();
        let holds = |family: FamilyId| positions.iter().any(|p| p.family == family);
        let strings = Strings {
            input: holds(constants::family::PUBLIC_INPUT).then(|| self.statement.input.clone()),
            output: holds(constants::family::PUBLIC_OUTPUT).then(|| self.statement.output.clone()),
        };
        BatchReady {
            block: 0,
            batch,
            batches: self.batches,
            shards: proofs.to_vec(),
            opening: opening.clone(),
            positions,
            glob: self.glob,
            start: self.boundaries.starts[batch],
            strings,
            key: self.key,
            layer: self.layer,
        }
    }
}

/// Hold a handed-over batch's bytes to the limits' `P`
/// (`docs/spec/orchestration.md` §4.6, §7.1).
fn held_to(limits: &Limits, ready: &BatchReady) -> Result<(), ProverError> {
    let Some(bound) = limits.batch else {
        return Ok(());
    };
    let size = ready.bytes();
    match size > bound {
        true => Err(ProverError::Sizing {
            batch: ready.batch,
            of: SizeOf::Batch,
            size,
            bound,
        }),
        false => Ok(()),
    }
}

/// [`Shared`], the setup, the hook's limits and the hook a block's batches
/// are handed to.
struct Handoff<'a, 'h, H> {
    setup: &'a ProverSetup,
    shared: Shared<'a>,
    limits: Limits,
    hook: &'a Mutex<&'h mut H>,
}

impl<H: Handover> Handoff<'_, '_, H> {
    /// Hold the opening allowance of the batch at `start`, of shards `held`,
    /// to the hook's `O_K`, before it opens (`docs/spec/orchestration.md`
    /// §4.6, §7.1).
    fn check_opening(&self, start: u32, held: &[HeldShard]) -> Result<(), ProverError> {
        let Some(bound) = self.limits.opening else {
            return Ok(());
        };
        let kinds: Vec<Kind> = held
            .iter()
            .map(|s| {
                Kind::of_family(&self.setup.vk, s.family)
                    .expect("a held shard's family is the key's")
            })
            .collect();
        let size = crate::opening_allowance(&kinds);
        match size > bound {
            true => Err(ProverError::Sizing {
                batch: (start / self.shared.k) as usize,
                of: SizeOf::Opening,
                size,
                bound,
            }),
            false => Ok(()),
        }
    }

    /// Hand over the batch at `start` just opened, `proofs` its proofs and
    /// `opening` its opening: its [`BatchReady`], its bytes held to the hook's
    /// `P`, to the hook.
    fn hand_over(
        &self,
        start: u32,
        proofs: Vec<ShardProof>,
        opening: OpeningBatch,
    ) -> Result<(), ProverError> {
        let ready = self.shared.ready(start, &proofs, &opening);
        held_to(&self.limits, &ready)?;
        // The openings run one at a time, so the hook's lock is never
        // contended; a poisoned one is a panic in another opener, which the
        // caller re-raises.
        let mut hook = self.hook.lock().unwrap_or_else(PoisonError::into_inner);
        hook.handover(ready)
    }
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
        None,
        |chunk| {
            let height = setup.registration(chunk.family).height;
            let source = chunk_source(setup, io, &chunk, height);
            witness(chunk.family, chunk.index, &source, Vec::new())
        },
        WitnessError::Execution,
    )?;
    let done = piped.done;
    let Record {
        windows,
        counts,
        boundary,
        status,
    } = record(setup, io, &done, &piped.order).map_err(WitnessError::Prover)?;

    // Statement order, the execution's: the filled shards in fill order, then
    // the window families' (`docs/spec/proof.md` §1.2).
    let order = fill_order(config, &counts, &piped.order);
    let at = positions(&order);
    let mut shards: Vec<Option<T>> = (0..order.len()).map(|_| None).collect();
    for (id, result) in piped.results {
        shards[at[&id]] = Some(result);
    }
    // The window families last, over the final state, in rounds under the
    // same bound, as pass 1 commits them.
    let pending: Vec<ShardId> = order[piped.order.len()..].to_vec();
    let mut peak = piped.peak_in_flight;
    for round in pending.chunks(max_in_flight) {
        peak = peak.max(round.len());
        let made: Vec<Result<T, WitnessError<E>>> = round
            .par_iter()
            .map(|&(family, index)| {
                let source = window_source(setup, io, &done, &windows, family, index);
                witness(family, index, &source, windows.clone())
            })
            .collect();
        for (id, result) in round.iter().zip(made) {
            shards[at[id]] = Some(result?);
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
        order: order.iter().map(|&(family, _)| family).collect(),
        windows,
        boundary,
        memory_commitments: Vec::new(),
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

/// What admits a claim: nothing yet, [`Open`]. The hook a claim's wait hangs
/// on: a gate may refuse the next shard in fill order, its worker waiting
/// outside the lock until what refused it changes, and a stop ends every
/// wait.
trait Gate: Sync {
    /// Admit shard `id`, the next in fill order, to be claimed, reserving
    /// what it holds; or refuse it, `Err` the ticket [`Gate::wait`] takes.
    fn reserve(&self, id: ShardId) -> Result<(), u64>;
    /// Wait until what refused `ticket` may have changed.
    fn wait(&self, ticket: u64);
    /// The pipeline has stopped: end every wait, and refuse nothing.
    fn stop(&self);
    /// Whether the gate has stopped on its own — a failure where its waits
    /// are kept — so the pipeline claims nothing more.
    fn stopped(&self) -> bool {
        false
    }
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
/// `gate` admits each claim, the next shard in fill order: a gate may refuse
/// one, and its worker waits outside the lock, the shard left waiting and the
/// executor unstepped, until what refused it changes, and claims again. A stop
/// ends every wait, so a failure or a panic still ends the pipeline.
///
/// `cap`, pass 1's, is its running row cap ([`RowCap`]): each shard the
/// executor fills is held to it as it is filled, in fill order, and the first
/// past it fails the pipeline there, [`ProverError::Rows`], stopping the run.
///
/// What it does not decide is anything a proof reads: the block is assembled by
/// statement position afterwards, so the order shards finish in reaches
/// nothing.
fn pipeline<T: Send>(
    pass: u8,
    run: StreamingRun<'_>,
    workers: usize,
    gate: &dyn Gate,
    cap: Option<RowCap>,
    work: impl Fn(ShardChunk) -> Result<T, ProverError> + Sync,
) -> Result<Piped<T>, ProverError> {
    let cap = cap.map(|cap| {
        (
            cap,
            (|rows| ProverError::Rows { rows }) as fn(u64) -> ProverError,
        )
    });
    pipeline_with(pass, run, workers, gate, cap, work, |e| {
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
    cap: Capped<E>,
    work: impl Fn(ShardChunk) -> Result<T, E> + Sync,
    stopped: fn(EmuError) -> E,
) -> Result<Piped<T>, E> {
    let source = Mutex::new(Source::new(pass, workers, run, cap, stopped));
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

/// Pass 1's running row cap, with how a refusal of its rows reads as a
/// failure; pass 2 runs under none.
type Capped<E> = Option<(RowCap, fn(u64) -> E)>;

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
    /// Pass 1's running row cap, and a refusal of its rows as a failure.
    cap: Capped<E>,
    /// A failure or a panic has happened: nothing more is claimed.
    stop: bool,
}

impl<'a, E> Source<'a, E> {
    fn new(
        pass: u8,
        workers: usize,
        run: StreamingRun<'a>,
        cap: Capped<E>,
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
            cap,
            stop: false,
        }
    }

    /// A worker's turn: the next shard, with its place in fill order,
    /// claimed if `gate` admits it ([`Source::claim`]); refused if not, the
    /// shard left waiting; or none.
    fn turn(&mut self, gate: &dyn Gate) -> Result<(u64, ShardChunk), NoShard> {
        // A gate stopped by a failure of its own — an opening's — claims
        // nothing more: it admits nothing after the stop and its waits end at
        // once, so a refused claim comes back here and stops. The failure is
        // recorded as its worker gives its shard back.
        if gate.stopped() {
            self.stop = true;
        }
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
    /// executor steps only when nothing is waiting, and one return of it holds
    /// at most one shard a family: a step that fills a second of a family —
    /// a long trie call, an `RX_RUN` call's permutations — is suspended at
    /// that flush until the first is taken (`docs/spec/streaming.md` §4), and
    /// the exit fills at most one per family. So a second shard of a family
    /// arriving while the first waits would mean production had run ahead of
    /// demand, which is the one thing it may not do.
    ///
    /// Under pass 1's running row cap each is held to it first, in fill
    /// order: the first past it is not admitted, and fails the pipeline at
    /// its place, stopping the run (`docs/spec/streaming.md` §2).
    fn admit(&mut self, filled: Vec<ShardChunk>) {
        for chunk in filled {
            if let Some((cap, refused)) = &mut self.cap {
                let zero = match (&self.run, &self.done) {
                    (Some(run), _) => run.zero_windows_so_far(cap.window),
                    (None, Some(done)) => done.state.touched_ram_window_count(cap.window),
                    (None, None) => unreachable!("a filled shard comes of a run or its end"),
                };
                if let Err(rows) = cap.admit(chunk.family, zero) {
                    let refused = *refused;
                    self.fail(self.filled, refused(rows));
                    return;
                }
            }
            assert!(
                self.waiting.iter().all(|(_, w)| w.family != chunk.family),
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
            let piped = pipeline(1, run(&guest), workers, &Open, None, |chunk| {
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
        let mut source = Source::new(1, 2, run(&guest), None, |e| {
            ProverError::Trace(e.to_string())
        });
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
            let error = pipeline(2, run(&guest), workers, &Open, None, |chunk| {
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
            pipeline(1, run(&guest), 4, &Open, None, |chunk| {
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
        let mut source = Source::new(2, 2, run(&guest), None, |e| {
            ProverError::Trace(e.to_string())
        });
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
            let piped = pipeline(2, run(&guest), 4, &gate, None, |chunk| {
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
            pipeline(2, run(&guest), 4, &gate, None, |chunk| {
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
                pipeline(2, run(&guest), 4, &gate, None, |chunk| {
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

    // -----------------------------------------------------------------------
    // The hand-over (`docs/spec/orchestration.md` §2)
    // -----------------------------------------------------------------------

    use constants::family::{
        ADD_SUB_LUI_AUIPC as ADD, ADVICE_WINDOWS as ADV, INIT_TEARDOWN as INIT,
        PUBLIC_INPUT as PIN, PUBLIC_OUTPUT as POUT, ZERO_WINDOWS as ZERO,
    };
    use constants::transcript_tags as tags;
    use field::Fp;
    use transcript::{Transcript, TranscriptSnapshot};
    use verifier_core::{
        absorb_commitment, global_commit_bounded, GlobalSponge, Opening, Setup, VerifyingKey,
    };

    /// A key of `config` with no circuit: all the global transcript reads of
    /// one is its config and its identity.
    fn bare_key(config: VmConfig) -> VerifyingKey {
        VerifyingKey {
            code_version: family::CODE_VERSION,
            config,
            entry_pc: 0x1_0000,
            identity: ProgramIdentity([Fp::from_u64(7); 8]),
            setup_commitments: Vec::new(),
            circuits: Vec::new(),
            pcs: Setup::default(),
        }
    }

    /// A statement whose execution order interleaves its families, as any
    /// order the occurrence rule admits may (`docs/spec/proof.md` §1.2):
    /// three add/sub shards, an init, zero windows 5 and 9 and the public
    /// pair, each memory commitment a distinct dummy.
    fn interleaved() -> (VmConfig, PublicInputs) {
        let config = VmConfig {
            families: vec![
                (ADD, 1 << 20),
                (INIT, 1 << 16),
                (ZERO, 1 << 16),
                (PIN, family::PUBLIC_WINDOW_HEIGHT),
                (POUT, family::PUBLIC_WINDOW_HEIGHT),
                (ADV, 1 << 16),
            ],
            bytecode_size_words: 1 << 20,
        };
        let statement = PublicInputs {
            input: vec![1, 2, 3],
            output: vec![4, 5],
            exit_status: 0,
            shard_counts: vec![3, 1, 2, 1, 1, 0],
            order: vec![ADD, ZERO, ADD, INIT, ZERO, PIN, ADD, POUT],
            windows: vec![5, 9],
            boundary: BoundaryFinals {
                reg_ts: [0; 32],
                pc_ts: 120,
                reg_values: [0; 31],
            },
            memory_commitments: (0..8u64)
                .map(|p| Commitment(vec![vec![Fp::from_u64(p + 1); 4]]))
                .collect(),
        };
        (config, statement)
    }

    /// `interleaved`'s batches at `K = 3` as the prover hands them over,
    /// their proofs left out and their openings empty: what is under test is
    /// the rest; and the statement's boundary states.
    fn handed_over() -> (VmConfig, PublicInputs, Boundaries, Vec<BatchReady>) {
        let (config, statement) = interleaved();
        let vk = bare_key(config.clone());
        let k = 3;
        let (global, boundaries) = global_commit_bounded(&vk, &statement, 0, k);
        let order = statement_shards(&config, &statement);
        let batches = runs_of(statement.order.len() as u32, k);
        let shared = Shared {
            config: &config,
            statement: &statement,
            order: &order,
            boundaries: &boundaries,
            glob: GlobalChallenges {
                memory: global.memory,
                digest: global.digest,
            },
            key: vk.identity,
            layer: 0,
            batches: batches.len(),
            k,
        };
        let readies = batches
            .iter()
            .map(|&[a, b]| {
                let opening = OpeningBatch {
                    start: a,
                    end: b,
                    opening: Opening::default(),
                };
                shared.ready(a, &[], &opening)
            })
            .collect();
        (config, statement, boundaries, readies)
    }

    /// The transcript a boundary state's global sponge resumes: it has only
    /// absorbed, so its squeeze position is the rate's.
    fn resumed(global: GlobalSponge) -> Transcript {
        let mut buf = [0u8; 256];
        let state = (global.lanes, global.at as u8, transcript::RATE as u8);
        let bytes = postcard::to_slice(&state, &mut buf).expect("a snapshot encodes");
        let snapshot: TranscriptSnapshot = postcard::from_bytes(bytes).expect("and decodes");
        Transcript::restore(&snapshot)
    }

    /// **A nonfirst batch's handoff carries what its leaf needs**
    /// (`docs/spec/orchestration.md` §2, `docs/spec/recursion.md` §4.3):
    /// from the handoff alone — no other batch, no statement — the cursor's
    /// values are what their seal seals, and walking the batch's own
    /// positions from its boundary state, the global sponge through each
    /// position's G6a messages and the cursor past each, reaches the next
    /// batch's boundary state, or the statement's end after the last. Its
    /// strings are the ones it holds the windows of, and its key goes by its
    /// handle.
    #[test]
    fn a_nonfirst_batch_carries_what_its_leaf_needs() {
        let (_, statement, boundaries, readies) = handed_over();
        assert_eq!(readies.len(), 3, "runs of three over eight positions");
        for (j, ready) in readies.iter().enumerate().skip(1) {
            assert_eq!(
                ready.start.cursor.seal(),
                ready.start.seal,
                "batch {j}'s seal"
            );
            let next = readies.get(j + 1).map_or(boundaries.end, |r| r.start);
            let mut cursor = ready.start.cursor;
            let mut t = resumed(ready.start.global);
            for p in &ready.positions {
                t.append_scalars(
                    tags::SHARD_POSITION,
                    &[Fp::from_u64(p.family.into()), Fp::from_u64(p.window.into())],
                );
                absorb_commitment(&mut t, tags::MEMORY_COMMITMENT, &p.memory);
                cursor.take(p.family, p.window);
            }
            assert_eq!(
                cursor, next.cursor,
                "batch {j}'s walk reaches the next start"
            );
            assert_eq!(
                GlobalSponge::of(&t.snapshot()),
                next.global,
                "batch {j}'s sponge reaches the next start"
            );
            assert_eq!(ready.batch, j);
            assert_eq!(ready.batches, 3);
            assert_eq!(ready.key, ProgramIdentity([Fp::from_u64(7); 8]));
        }
        // Batch 1 starts past two add/sub shards and zero window 5.
        assert_eq!(readies[1].start.cursor.counts[ADD as usize], 2);
        assert_eq!(readies[1].start.cursor.last_zero, 5);
        assert_eq!(boundaries.end.cursor.last_zero, 9, "z_n");
        assert_eq!(readies[0].strings, Strings::default());
        assert_eq!(
            readies[1].strings,
            Strings {
                input: Some(statement.input.clone()),
                output: None
            },
            "batch 1 holds the public input's window"
        );
        assert_eq!(
            readies[2].strings,
            Strings {
                input: None,
                output: Some(statement.output.clone())
            },
            "batch 2 holds the journal's"
        );
    }

    /// **`Collect` assembles the statement its batches spell**
    /// (`docs/spec/streaming.md` §1): the header and the batches' positions
    /// in batch order give back the statement whole — its order, its zero
    /// windows and its memory commitments — and the openings in batch order.
    #[test]
    fn collect_assembles_the_statement_its_batches_spell() {
        let (config, statement, boundaries, readies) = handed_over();
        let mut collect = Collect::default();
        for ready in readies {
            collect.handover(ready).expect("collected");
        }
        let identity = ProgramIdentity([Fp::from_u64(7); 8]);
        let summary = BlockSummary {
            closing: ClosingInputs {
                header: BlockHeader {
                    config,
                    input: statement.input.clone(),
                    output: statement.output.clone(),
                    exit_status: statement.exit_status,
                    shard_counts: statement.shard_counts.clone(),
                    boundary: statement.boundary,
                },
                z_n: boundaries.end.cursor.last_zero,
            },
            key: identity,
            claim: (
                identity,
                verifier_core::io_digest(&statement.input, &statement.output),
            ),
            batches: 3,
            report: StreamingReport::default(),
        };
        let block = collect.into_block(&summary);
        assert_eq!(block.statement, statement);
        let ranges: Vec<[u32; 2]> = block.openings.iter().map(|o| [o.start, o.end]).collect();
        assert_eq!(ranges, [[0, 3], [3, 6], [6, 8]]);
    }

    /// **A batch past `P` is a sizing error, and its bytes are what it
    /// holds** (`docs/spec/orchestration.md` §4.6, §7.1): held to a bound one
    /// byte under its bytes, a batch is refused naming both; at its bytes, or
    /// with no bound, it passes; and its strings are counted at their
    /// capacity.
    #[test]
    fn a_batch_past_its_bound_is_a_sizing_error() {
        let (_, _, _, readies) = handed_over();
        let ready = &readies[1];
        let bytes = ready.bytes();
        let limits = |batch| Limits {
            opening: None,
            batch,
        };
        assert_eq!(
            held_to(&limits(Some(bytes - 1)), ready),
            Err(ProverError::Sizing {
                batch: 1,
                of: SizeOf::Batch,
                size: bytes,
                bound: bytes - 1
            })
        );
        assert_eq!(held_to(&limits(Some(bytes)), ready), Ok(()));
        assert_eq!(held_to(&limits(None), ready), Ok(()));
        let mut bare = ready.clone();
        bare.strings = Strings::default();
        let input = ready
            .strings
            .input
            .as_ref()
            .expect("batch 1 holds the input");
        assert_eq!(bytes - bare.bytes(), input.capacity() as u64);
    }

    /// **The pause rule in the pipeline** (`docs/spec/streaming.md` §2, §5):
    /// `guests/shards`' filled shards, four workers, runs of two, each shard
    /// placed as it is worked and each batch "opened" by a stand-in. Every
    /// batch is handed over, in batch order, with at most `2K` held, the bound
    /// asserted at every placing; whether claims are held back is the
    /// schedule's, which `eager`'s simulation holds to the rule. Then the same
    /// with batch 2's opening failing with a
    /// sizing error while claims wait on it: the pipeline returns the error,
    /// no wait outlasting it.
    #[test]
    fn the_pause_rule_holds_the_pipeline_and_a_sizing_error_ends_it() {
        let (measured, error) = within_a_minute(|| {
            let guest = shards();
            let (want, _) = reference(&guest);
            let order: Vec<ShardId> = want.iter().map(|(id, _)| *id).collect();
            let at = positions(&order);
            let k = 2;
            let run_with = |fail: Option<u32>| {
                let eager: Eager<usize, ()> = Eager::bounded(
                    runs_of(order.len() as u32, k),
                    order.len(),
                    Some(2 * k as usize),
                );
                let gate = PauseRule {
                    eager: &eager,
                    at: &at,
                };
                // Openings slower than the executor fills most shards, so
                // claims tend to run two batches ahead and wait.
                let open = |start: u32, _: Vec<usize>| -> Result<(), ProverError> {
                    std::thread::sleep(Duration::from_millis(20));
                    match Some(start / k) == fail {
                        true => Err(ProverError::Sizing {
                            batch: (start / k) as usize,
                            of: SizeOf::Batch,
                            size: 2,
                            bound: 1,
                        }),
                        false => Ok(()),
                    }
                };
                let piped = pipeline(2, run(&guest), 4, &gate, None, |chunk| {
                    let p = at[&(chunk.family, chunk.index)];
                    eager.place_or(p, p, 1, &open)
                });
                (piped.map(|_| ()), eager)
            };
            let (clean, eager) = run_with(None);
            clean.expect("nothing fails");
            let (_, measured) = eager.finish();
            let (failed, _) = run_with(Some(2));
            (measured, failed.err())
        });
        assert!(measured.held_shards <= 4, "{measured:?}");
        assert_eq!(
            error,
            Some(ProverError::Sizing {
                batch: 2,
                of: SizeOf::Batch,
                size: 2,
                bound: 1
            })
        );
    }
}
