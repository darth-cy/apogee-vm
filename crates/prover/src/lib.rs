//! The prover: a program's verifying key, the statement an execution proves,
//! the global commit phase, and each shard's proof. `docs/spec/proof.md`
//! specifies what it proves, and `docs/spec/streaming.md` how a block is proved.
//!
//! ```text
//! ProverSetup::new        register every family of the program's VmConfig, build its key
//! prove_block_streaming   one execution as a block, in two passes, in runs of K, each batch handed over as it opens
//! Collect                 a standalone caller's hook: every batch kept, the block assembled from them
//! pass1_window_bytes      what pass 1 holds at once, beside window_bytes, pass 2's
//! statement_inputs        an archive's statement, in the order a streaming run fills its shards in
//! global_commit_phase     run the global transcript over the statement, at a layer
//! prove_shard             one shard: lookup challenges, GKR, the shard digest
//! open_batch              one opening batch: every claim of its shards, as they stand, in one proof
//! advance                 all of it over an archive, filling its phase sections, resumable as its caller chooses
//! ```
//!
//! Every committed column is committed by Akita (`crates/pcs`): the setup
//! columns once, in the key; each shard's `M` columns in the statement, before
//! the memory challenges; its `W` columns in its proof, before its lookup
//! challenges; and all three groups opened at the GKR pass's point, with the
//! rest of the shard's opening batch, in the batch's own transcript
//! (`docs/spec/proof.md` §5).
//!
//! The prover checks nothing a verifier does not: a malformed input costs the
//! honest prover a panic or a proof that fails (`docs/spec/gkr.md` §5.1). What
//! it does check is its own program: a trace this prover cannot prove, a family
//! no circuit proves, is refused by name before any work. And it refuses an
//! execution whose exit status is not 0, which no verifier accepts
//! ([`ProverError::NonzeroExit`]), before any shard is proven.

/// Emit one debug-log line, in a build with the `debug-info` feature.
///
/// Crate-private and deliberately not `#[macro_export]`ed: a `macro_rules!` at
/// the crate root is textually in scope for every module declared after it,
/// which is all this needs, and exporting it would put it in the public API
/// for nothing.
///
/// Two arms. `dlog!(Level, "…", args)` is a line that belongs to no one family
/// — the block's spine — and `dlog!(Level, family = f, "…", args)` is a line
/// that belongs to family `f`, which `APOGEE_DEBUG=deep:FAMILY` filters on. The
/// second arm spells `family =` rather than taking a bare expression because a
/// string literal is itself an expression, so the two arms would otherwise be
/// ambiguous and every spine line would be read as a family's.
///
/// **The whole expansion is inside the `cfg`**, so with the feature off the
/// format arguments are never evaluated and a scan written as an argument costs
/// nothing.
macro_rules! dlog {
    ($level:ident, family = $family:expr, $($t:tt)*) => {
        #[cfg(feature = "debug-info")]
        {
            if $crate::debug::enabled_for($crate::debug::Level::$level, $family) {
                $crate::debug::line(&format!($($t)*));
            }
        }
    };
    ($level:ident, $($t:tt)*) => {
        #[cfg(feature = "debug-info")]
        {
            if $crate::debug::enabled($crate::debug::Level::$level) {
                $crate::debug::line(&format!($($t)*));
            }
        }
    };
}

/// Run the enclosed statements only in a build with the `debug-info` feature.
///
/// [`dlog!`]'s counterpart, for the same reason: a scan that walks a shard's
/// rows costs something, and a loop that emits one line per family should not
/// run at all in a build that emits none. A single line goes through `dlog!`,
/// which is itself inside the `cfg`; this is for the scans that compute what
/// such a line says.
macro_rules! debug_only {
    ($($t:tt)*) => {
        #[cfg(feature = "debug-info")]
        {
            $($t)*
        }
    };
}

#[cfg(feature = "debug-info")]
pub mod debug;
mod eager;
mod fill;
mod phases;
mod streaming;

use constants::family;
use constants::transcript_tags as tags;
use constraints::PolyAddress;
use field::Fp2;
use gkr::{forward, prove, BaseLayer};
use loader::ProgramImage;
use pcs::params::Level;
use pcs::relation::Layout;
use pcs::{Commitment, Opener, Schedule, Shape, Source};
use poly::{MultilinearPoly, PolyBacking};
use program::{setup_commitment, setup_openers, DecodedTables, FamilyId};
use rayon::prelude::*;
use trace::{
    advice_window_count, build_boundary_finals, build_multiplicities, init_windows, plan_shards,
    TraceArchive,
};
use transcript::{Digest, Transcript, TranscriptEvent, TranscriptSnapshot};
use verifier_core::{
    advice_first_window, batch_transcript, committed_groups, global_commit, identity_digest,
    opening_shape, shard_challenges, shard_transcript, statement_shards, window_height,
    BoundaryFinals, FamilyCircuit, GkrProof, Kind, OpeningBatch, PublicInputs, ShardProof,
    VerifyingKey, VmConfig, MAX_BATCH_SHARDS, TRIVIAL_TS_WINDOW,
};

pub use fill::{family_fill, Fill, ShardRows, ShardSource};
pub use phases::{advance, finish, prove_block, Resume};
pub use streaming::{
    prove_block_streaming, witness_block_streaming, BatchReady, BlockHeader, BlockSummary,
    ClosingInputs, Collect, Handover, Limits, Position, ShardWitness, StreamingReport, Strings,
    WitnessError, WitnessedBlock, DEFAULT_MAX_IN_FLIGHT,
};

/// What a sizing invariant holds (`docs/spec/orchestration.md` §4.6, §7.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeOf {
    /// A batch's opening allowance ([`opening_allowance`]), to `O_K`.
    Opening,
    /// A handed-over batch's bytes ([`BatchReady::bytes`]), to `P`.
    Batch,
}

/// Every way the prover refuses. One flat enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProverError {
    /// The guest exited with a nonzero status, `x10`'s final low word. Only an
    /// execution that exits 0 is provable (`docs/spec/proof.md` §6, step 0),
    /// so the prover refuses one that does not as soon as it knows the
    /// status, before any shard is proven.
    NonzeroExit { status: u32 },
    /// A family of the program's config that no circuit proves at its height.
    Unregistered { family: FamilyId, height: u32 },
    /// The verifying key the setup built does not pass its own load rules.
    Key(String),
    /// A trace this prover cannot prove, or a column it cannot build.
    Trace(String),
    /// A trace archive whose phases do not decode, or that `advance` would
    /// resume at another layer, under another key or with openings of another
    /// batch size than `resume` keeps (`docs/spec/streaming.md` §6).
    Archive(String),
    /// A batch size `K` outside 1 to [`MAX_BATCH_SHARDS`], or a
    /// `max_in_flight` of 0: refused before any work
    /// (`docs/spec/streaming.md` §1).
    Batch(String),
    /// [`OPEN_DELAY_VAR`] that names no delay, which the string names: a
    /// measurement switch's value, refused before any work
    /// (`docs/spec/streaming.md` §2).
    OpenDelay(String),
    /// The layer the caller asked to prove at is above
    /// `constants::MAX_LAYER`, 256: no verifier accepts a proof made at it
    /// (`docs/spec/proof.md` §2, §6 step 1), so the prover refuses before any
    /// work.
    Layer { layer: u32 },
    /// The statement has more than `verifier_core::MAX_STATEMENT_ROWS`,
    /// `2^32`, rows (`docs/spec/proof.md` §1.1): no verifier accepts it, so
    /// the prover refuses it as soon as the rows pass the cap — pass 1 before
    /// it keeps the commitment of the shard that passes it, the window
    /// shards the exit will add counted as far as the run knows them — before
    /// committing anything more (`docs/spec/streaming.md` §2). `rows` is the
    /// running padded-row total that passed it.
    Rows { rows: u64 },
    /// A **sizing invariant** broken (`docs/spec/orchestration.md` §4.6,
    /// §7.1): batch `batch`'s opening allowance, held to the hook's `O_K`
    /// before it opens, or its handed-over bytes, held to its `P` before it is
    /// handed over, is `size`, past `bound`. A defect of the derivation that
    /// sized the deployment, never of the workload: the block stops, every
    /// wait ending, and nothing waits for room it cannot have.
    Sizing {
        batch: usize,
        of: SizeOf,
        size: u64,
        bound: u64,
    },
    /// The job does not fit its worker even idle at its least concurrency,
    /// one shard in flight: it needs `required` bytes there, and the worker
    /// has `available`, its usable memory ([`usable_memory`]): a worker too
    /// small, and the caller may retry on a larger one. The prover makes
    /// none itself; a scheduler that sizes its workers does.
    Capacity { required: u64, available: u64 },
}

impl std::fmt::Display for ProverError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            // Read as an `i32`, as the guest passed it: `exit(-1)` is -1.
            ProverError::NonzeroExit { status } => write!(
                f,
                "the guest exited {}: only an execution that exits 0 is provable",
                *status as i32
            ),
            ProverError::Unregistered { family, height } => write!(
                f,
                "no circuit proves family {} at height {height}",
                program::family_name(*family)
            ),
            ProverError::Key(e) => write!(f, "the verifying key: {e}"),
            ProverError::Trace(e) => write!(f, "the trace: {e}"),
            ProverError::Archive(e) => write!(f, "the trace archive: {e}"),
            ProverError::Batch(e) => write!(f, "the batch size: {e}"),
            ProverError::OpenDelay(e) => write!(f, "the opening delay: {e}"),
            ProverError::Layer { layer } => write!(
                f,
                "the layer {layer} is above {}: no proof is made at it",
                constants::MAX_LAYER
            ),
            ProverError::Rows { rows } => write!(
                f,
                "the statement has {rows} rows, more than 2^32: no verifier accepts it"
            ),
            ProverError::Sizing {
                batch,
                of,
                size,
                bound,
            } => write!(
                f,
                "batch {batch}'s {} is {size} bytes, past the deployment's bound of {bound}: \
                 a defect of the derivation that sized it",
                match of {
                    SizeOf::Opening => "opening allowance",
                    SizeOf::Batch => "hand-over",
                }
            ),
            ProverError::Capacity {
                required,
                available,
            } => {
                let gib = |b: u64| b as f64 / (1u64 << 30) as f64;
                write!(
                    f,
                    "the job needs {required} bytes ({:.2} GiB) at one shard in flight and the \
                     worker has {available} ({:.2} GiB): it runs only on a larger worker",
                    gib(*required),
                    gib(*available)
                )
            }
        }
    }
}

/// `layer`, if a proof is made at it: at most `constants::MAX_LAYER`, 256
/// (`docs/spec/proof.md` §2). Every proving entry point checks it before any
/// work.
pub(crate) fn check_layer(layer: u32) -> Result<(), ProverError> {
    if layer > constants::MAX_LAYER {
        return Err(ProverError::Layer { layer });
    }
    Ok(())
}

/// `counts`, if a verifier accepts a statement of them under `config`: at
/// most `verifier_core::MAX_STATEMENT_ROWS` rows (`docs/spec/proof.md` §1.1).
/// Both paths check it as soon as an execution's counts exist.
pub(crate) fn check_rows(config: &VmConfig, counts: &[u32]) -> Result<(), ProverError> {
    verifier_core::check_statement_rows(config, counts)
        .map(|_| ())
        .map_err(|_| ProverError::Rows {
            rows: verifier_core::statement_rows(config, counts),
        })
}

// ---------------------------------------------------------------------------
// Registration and the verifying key
// ---------------------------------------------------------------------------

/// A program as the prover holds it: the image, and the decoded tables and
/// config `program::decode_program` derived from it.
#[derive(Clone, Debug)]
pub struct Program {
    pub image: ProgramImage,
    pub tables: DecodedTables,
    pub config: VmConfig,
}

/// One family as a statement registers it: its id and height from the
/// `VmConfig`, its circuit from `VmConfig::circuit`, and the fill that routes
/// its trace buffer into the circuit's columns.
///
/// **The family-registration surface**, `docs/spec/circuits.md` §1 and §2: a
/// family is a circuit in the registry and a fill in [`family_fill`], and adding
/// one changes nothing in `global_commit_phase`, `prove_shard` or the verifier.
#[derive(Clone, Debug)]
pub struct FamilyRegistration {
    pub family: FamilyId,
    pub height: u32,
    pub circuit: FamilyCircuit,
    pub fill: Fill,
}

/// Every family of `config`, registered in its order, or the first one with no
/// circuit at its height or no fill.
pub fn register(config: &VmConfig) -> Result<Vec<FamilyRegistration>, ProverError> {
    config
        .families
        .iter()
        .map(|&(family, height)| {
            let unregistered = ProverError::Unregistered { family, height };
            let circuit = config
                .circuit(family, height.trailing_zeros())
                .ok_or(unregistered.clone())?;
            let fill = family_fill(family).ok_or(unregistered)?;
            Ok(FamilyRegistration {
                family,
                height,
                circuit,
                fill,
            })
        })
        .collect()
}

/// Everything proving one program needs that no execution changes: the
/// program, its registered families, its verifying key, and the openers of
/// the key's setup commitments.
pub struct ProverSetup {
    pub program: Program,
    pub families: Vec<FamilyRegistration>,
    pub vk: VerifyingKey,
    /// One per config family, in its order; `None` for a family with no setup
    /// column.
    pub setup_openers: Vec<Option<Opener>>,
}

impl ProverSetup {
    /// Register every family of `program`'s config and build its verifying
    /// key: every circuit, the setup columns' commitments and the identity
    /// that digests them, held to the key's own load rules
    /// (`docs/spec/proof.md` §7.2) before it is returned.
    pub fn new(program: Program) -> Result<ProverSetup, ProverError> {
        let families = register(&program.config)?;
        debug_only!(for f in &families {
            dlog!(
                Detail,
                family = f.family,
                "apogee setup    {:<18} {}",
                debug::family_name(f.family),
                debug::circuit(&f.circuit, f.height)
            );
            // **The output layout, which two conventions read two ways.**
            // `verifier_core::reduce_shard` step 9 takes channel `j`'s root pair
            // at `outputs[2 + 2j]`, counting UP past the two memory roots;
            // `constraints::lookup::channel_cones` takes it at
            // `outputs[len - 2·channels + 2j]`, counting DOWN. They name the
            // same pair exactly when `outputs.len() == 2 + 2·channels`, and
            // nothing central asserts it — `reduce.rs` only checks the length
            // against the artifact's and `check_discharge` only needs `>=`. Every
            // registered circuit satisfies it, and each family's own suite is
            // what pins it. A family whose top layer grew one more output
            // would have the discharge validating one pair and the verifier
            // reading another, and it would surface as `Lookup { channel }` on a
            // channel that is innocent. One integer, printed every run.
            let want = 2 + 2 * f.circuit.channels.len();
            if f.circuit.artifact.outputs.len() != want {
                dlog!(
                    Phase,
                    "apogee setup    {} OUTPUT-LAYOUT-BREAK outputs={} want={want} \
                     (2 memory roots + 2 per channel): reduce_shard step 9 and \
                     constraints::lookup::channel_cones index from opposite ends and \
                     disagree",
                    debug::family_name(f.family),
                    f.circuit.artifact.outputs.len()
                );
            }
        });
        let code_version = program.tables.code_version;
        let circuits: Vec<FamilyCircuit> = families.iter().map(|f| f.circuit.clone()).collect();
        let pcs = pcs::shared_setup();
        let setup_openers = setup_openers(&program.image, &program.tables, &circuits, &pcs);
        let setup_commitments: Vec<Commitment> = setup_openers
            .iter()
            .map(|o| setup_commitment(o.as_ref()))
            .collect();
        let vk = VerifyingKey {
            code_version,
            config: program.config.clone(),
            entry_pc: program.image.entry,
            identity: identity_digest(
                code_version,
                &program.config,
                program.image.entry,
                &setup_commitments,
                &circuits,
            ),
            setup_commitments,
            circuits,
            pcs,
        };
        vk.check().map_err(ProverError::Key)?;
        // Identity in full, not truncated: it is the value the `verifier` CLI
        // is handed (`docs/tools.md` §6).
        dlog!(
            Phase,
            "apogee setup    key ok families={} entry_pc={:#x} identity={}",
            families.len(),
            program.image.entry,
            debug::hex(&vk.identity.to_bytes())
        );
        Ok(ProverSetup {
            program,
            families,
            vk,
            setup_openers,
        })
    }

    fn registration(&self, family: FamilyId) -> &FamilyRegistration {
        &self.families[self.position(family)]
    }

    /// `family`'s place in the config.
    fn position(&self, family: FamilyId) -> usize {
        self.families
            .iter()
            .position(|f| f.family == family)
            .unwrap_or_else(|| panic!("family {family} is not registered for this program"))
    }

    /// Group `g` — 0, 1, 2 for `M`, `W`, `S` — of a shard's columns, committed
    /// under its shard shape's root level, or `None` for an empty group.
    fn commit_group(&self, family: FamilyId, base: &BaseLayer, g: usize) -> Option<Opener> {
        let artifact = &self.registration(family).circuit.artifact;
        let columns = group(artifact, base, g);
        let root = opening_shape(artifact)
            .root()
            .expect("a registered shape has a root level");
        (!columns.is_empty())
            .then(|| pcs::commit(&self.vk.pcs.0, &root, &Source::Columns(&columns)))
    }
}

/// Group `g` of a shard's committed columns, in address order: what a group's
/// commitment commits and its opening opens.
fn group<'a>(
    artifact: &constraints::CircuitArtifact,
    base: &'a BaseLayer,
    g: usize,
) -> Vec<&'a MultilinearPoly> {
    let address = [
        PolyAddress::Memory,
        PolyAddress::Witness,
        PolyAddress::Setup,
    ][g];
    (0..committed_groups(artifact)[g] as u32)
        .map(|i| {
            base.get(address(i))
                .unwrap_or_else(|| panic!("the shard has no column {}", address(i)))
        })
        .collect()
}

/// An opener's commitment, or the empty one of an empty group.
fn commitment_of(opener: Option<&Opener>) -> Commitment {
    setup_commitment(opener)
}

// ---------------------------------------------------------------------------
// The statement and the global commit phase
// ---------------------------------------------------------------------------

/// What the global commit phase takes: the statement descriptor, the public
/// streams and result, the order, the boundary, and every statement
/// position's memory commitment.
#[derive(Clone, Debug)]
pub struct StatementInputs {
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub exit_status: u32,
    pub shard_counts: Vec<u32>,
    /// One family per statement position, in statement order: the order a
    /// streaming run fills the shards in (`docs/spec/proof.md` §1.2).
    pub order: Vec<u32>,
    pub windows: Vec<u32>,
    pub boundary: BoundaryFinals,
    /// Per statement position, in statement order.
    pub memory_commitments: Vec<Commitment>,
}

/// What the global commit phase yields, and every shard's proof starts from:
/// the statement it committed — a `PublicInputs` with no roots yet — the
/// global transcript after its last squeeze, the five memory challenges and
/// the global state digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalCommitState {
    pub statement: PublicInputs,
    pub transcript: TranscriptSnapshot,
    pub memory_challenges: [Fp2; verifier_core::MEMORY_CHALLENGES],
    pub digest: Fp2,
}

/// The shard counts of an execution: one per config family, in its order —
/// exactly one for `INIT_TEARDOWN`, one per touched window above 0 for
/// `ZERO_WINDOWS`, one each for the two public value families, one per advice
/// window the host supplied, and the plan's for every other:
/// `ceil(rows / height)`, or for `RX_ARITH` and `RX_CHAL` the flushes of their
/// whole calls (`docs/spec/rx.md` §7).
pub(crate) fn shard_counts(
    config: &VmConfig,
    profile: &trace::CycleProfile,
    advice: &[u8],
    windows: &[u32],
    height: u32,
) -> Vec<u32> {
    let plan = plan_shards(profile, config);
    plan.shards
        .iter()
        .map(|&(f, count)| match f {
            family::INIT_TEARDOWN => 1,
            family::ZERO_WINDOWS => windows.len() as u32,
            // Always one each, whether or not this execution used them: a
            // count a prover could drop is a way to publish nothing while
            // having published something (`docs/spec/public-values.md` §4).
            family::PUBLIC_INPUT | family::PUBLIC_OUTPUT => 1,
            family::ADVICE_WINDOWS => advice_window_count(advice, height),
            _ => count,
        })
        .collect()
}

/// The window shard `(family, index)` covers: 0 for `INIT_TEARDOWN`,
/// `windows[index]` for `ZERO_WINDOWS`, the two constants for the public value
/// families, the `index`-th window from the advice origin up for
/// `ADVICE_WINDOWS`, and 0 (unused) for every other family. `height` is the
/// family's own.
pub(crate) fn window_of(family: FamilyId, index: u32, windows: &[u32], height: u32) -> u32 {
    match family {
        family::ZERO_WINDOWS => windows[index as usize],
        family::PUBLIC_INPUT => family::PUBLIC_INPUT_WINDOW,
        family::PUBLIC_OUTPUT => family::PUBLIC_OUTPUT_WINDOW,
        family::ADVICE_WINDOWS => advice_first_window(height) + index,
        _ => 0,
    }
}

/// The order a streaming run of `setup`'s program over `io` hands its shards
/// over in: every shard the executor fills, in the order it fills them, the
/// partial last shards at exit among them (`docs/spec/streaming.md` §4). The
/// guest runs once more for it, its rows dropped as they come: the archived
/// path's way to the order the execution fixes, which the streaming path
/// records as it runs.
pub fn streamed_fill_order(
    setup: &ProverSetup,
    io: &emulator::GuestIo,
) -> Result<Vec<(FamilyId, u32)>, ProverError> {
    let trace = |e: emulator::EmuError| ProverError::Trace(e.to_string());
    let program = &setup.program;
    let mut run = emulator::StreamingRun::new(&program.image, io, &program.tables, &program.config)
        .map_err(trace)?;
    let mut order = Vec::new();
    loop {
        let filled = run.next_shards().map_err(trace)?;
        if filled.is_empty() {
            break;
        }
        order.extend(filled.iter().map(|c| (c.family, c.index)));
    }
    let (tail, _) = run.finish().map_err(trace)?;
    order.extend(tail.iter().map(|c| (c.family, c.index)));
    Ok(order)
}

/// The statement an archived execution proves: its streams, its exit status
/// (`x10`'s final value), its shard counts, its order — the streaming run's
/// ([`streamed_fill_order`]), then the window families' shards by ascending
/// family id and index — its window list and its boundary, and every
/// position's memory commitment in that order (`docs/spec/streaming.md` §6).
///
/// An execution whose exit status is not 0 has no statement to prove: it is
/// [`ProverError::NonzeroExit`], before any memory commitment is made.
pub fn statement_inputs(
    setup: &ProverSetup,
    archive: &TraceArchive,
) -> Result<StatementInputs, ProverError> {
    let config = &setup.program.config;
    let log = archive.memory_log();
    let h = window_height(config).map_err(|e| ProverError::Trace(e.to_string()))?;
    let windows = init_windows(log.state(), h);
    let counts = shard_counts(
        config,
        archive.cycle_profile(),
        archive.advice(),
        &windows,
        h,
    );
    let boundary = build_boundary_finals(log.state());
    dlog!(
        Phase,
        "apogee stmt     shards={} counts={} windows={:?} input={}B output={}B exit={} cycles={}",
        counts.iter().map(|c| u64::from(*c)).sum::<u64>(),
        debug::counts(&config.families, &counts),
        windows,
        archive.io_streams().input.len(),
        archive.io_streams().output.len(),
        (boundary.reg_values[9] as u32),
        archive.cycle_profile().total()
    );
    // **Only an execution that exits 0 is provable** (`docs/spec/proof.md`
    // §6, step 0). A guest that panicked exits 101 having left whatever it had
    // committed in its journal, and no verifier accepts a statement of it, so
    // it is refused here, by name, before a single column is committed.
    let status = boundary.reg_values[9] as u32;
    if status != 0 {
        return Err(ProverError::NonzeroExit { status });
    }
    check_rows(config, &counts)?;
    // The order: the streaming run's over the archive's execution, which
    // fills the same shards (`docs/spec/streaming.md` §2), then the window
    // shards.
    let io = emulator::GuestIo {
        input: archive.io_streams().input.clone(),
        advice: archive.advice().to_vec(),
    };
    let filled = streamed_fill_order(setup, &io)?;
    let plan = plan_shards(archive.cycle_profile(), config);
    for (family, count) in &plan.shards {
        let n = filled.iter().filter(|(f, _)| f == family).count();
        if n != *count as usize {
            return Err(ProverError::Trace(format!(
                "a streaming run of the archive's execution filled {n} {} shards and its plan \
                 counts {count}",
                program::family_name(*family)
            )));
        }
    }
    let shards = streaming::fill_order(config, &counts, &filled);
    // Every statement position's `M` columns, filled and committed, each in
    // its own rayon task.
    let memory_commitments = shards
        .par_iter()
        .map(|&(family, index)| {
            let source = shard_source(setup, archive, family, index, &windows)?;
            memory_commitment(setup, family, &source)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let streams = archive.io_streams();
    Ok(StatementInputs {
        input: streams.input.clone(),
        output: streams.output.clone(),
        exit_status: status,
        shard_counts: counts,
        order: shards.iter().map(|&(family, _)| family).collect(),
        windows,
        boundary,
        memory_commitments,
    })
}

/// The commitment to a shard's `M` columns, from its fill's source: what the
/// global transcript absorbs for it (`docs/spec/proof.md` §2).
pub(crate) fn memory_commitment(
    setup: &ProverSetup,
    family: FamilyId,
    source: &ShardSource,
) -> Result<Commitment, ProverError> {
    let columns = (setup.registration(family).fill)(source).map_err(ProverError::Trace)?;
    Ok(memory_commitment_of(setup, family, columns))
}

/// The commitment to the `M` columns among a shard's `columns`, honest or
/// not: the statement's entry for a shard of these columns.
pub fn memory_commitment_of(
    setup: &ProverSetup,
    family: FamilyId,
    columns: Vec<(PolyAddress, MultilinearPoly)>,
) -> Commitment {
    let memory: Vec<_> = columns
        .into_iter()
        .filter(|(a, _)| matches!(a, PolyAddress::Memory(_)))
        .collect();
    commitment_of(
        setup
            .commit_group(family, &BaseLayer::new(memory), 0)
            .as_ref(),
    )
}

/// The global commit phase, `docs/spec/proof.md` §2: the global transcript
/// over the statement at `layer`, every shard's memory commitment absorbed
/// before the memory challenges. Shard-count generic: `inputs` holds any
/// number of shards per family.
///
/// `layer` is the proof's, the caller's to give: 0 for an app's block. G1
/// absorbs it, so every challenge, and every shard and opening seeded from
/// the digest, is that layer's. It is at most `constants::MAX_LAYER`, which
/// the proving entry points check first; a larger one panics in
/// `verifier_core::global_commit`.
pub fn global_commit_phase(
    vk: &VerifyingKey,
    inputs: &StatementInputs,
    layer: u32,
) -> GlobalCommitState {
    let statement = PublicInputs {
        input: inputs.input.clone(),
        output: inputs.output.clone(),
        exit_status: inputs.exit_status,
        shard_counts: inputs.shard_counts.clone(),
        order: inputs.order.clone(),
        windows: inputs.windows.clone(),
        boundary: inputs.boundary,
        memory_commitments: inputs.memory_commitments.clone(),
    };
    global_commit_of(vk, statement, layer)
}

/// The global transcript, `docs/spec/proof.md` §2, over a statement at
/// `layer`: the archived path's way into it.
pub(crate) fn global_commit_of(
    vk: &VerifyingKey,
    statement: PublicInputs,
    layer: u32,
) -> GlobalCommitState {
    let global = global_commit(vk, &statement, layer);
    global_state(statement, global)
}

/// [`global_commit_of`] and, in the same pass over the positions, every batch
/// of size `k`'s boundary state and the statement's end
/// (`verifier_core::global_commit_bounded`): the streaming prover's way into
/// it, once pass 1 has fixed the statement (`docs/spec/streaming.md` §2).
pub(crate) fn global_commit_bounded_of(
    vk: &VerifyingKey,
    statement: PublicInputs,
    layer: u32,
    k: u32,
) -> (GlobalCommitState, verifier_core::Boundaries) {
    let (global, boundaries) = verifier_core::global_commit_bounded(vk, &statement, layer, k);
    (global_state(statement, global), boundaries)
}

/// The state every shard's proof starts from, of the global transcript run
/// over `statement`.
fn global_state(
    statement: PublicInputs,
    global: verifier_core::GlobalTranscript,
) -> GlobalCommitState {
    // The five values every shard's transcript is forked from. Two runs that
    // should have produced one block and did not diverge here or nowhere, which
    // is the first question to ask of any non-determinism: everything
    // downstream is a function of these.
    dlog!(
        Phase,
        "apogee commit   done digest={} memory-challenges={}",
        debug::hex(&global.digest.to_bytes()),
        debug::fp2s(&global.memory, verifier_core::MEMORY_CHALLENGES)
    );
    GlobalCommitState {
        statement,
        transcript: global.transcript.snapshot(),
        memory_challenges: global.memory,
        digest: global.digest,
    }
}

// ---------------------------------------------------------------------------
// Shards
// ---------------------------------------------------------------------------

/// Everything a shard's proof starts from: the program's setup, and the
/// statement's global commit state. Cross-shard only: one context serves every
/// shard of every family.
pub struct ProvingContext<'a> {
    pub setup: &'a ProverSetup,
    pub global: GlobalCommitState,
}

/// Every committed column of shard `(family, index)` — its `M`, `W` and `S`
/// columns, multiplicities last — as the honest prover fills them: the
/// family's fill over the archive, then `trace::build_multiplicities` over the
/// family's channels.
pub fn shard_columns(
    setup: &ProverSetup,
    archive: &TraceArchive,
    family: FamilyId,
    index: u32,
    windows: &[u32],
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, ProverError> {
    let source = shard_source(setup, archive, family, index, windows)?;
    shard_columns_of(setup, family, &source)
}

/// What a family's fill reads for shard `(family, index)`: the program, the
/// execution's two unbound inputs, and **this shard's rows**, cut out of the
/// archive by `docs/spec/streaming.md` §4's rule.
///
/// Which arm of [`ShardRows`] a family takes: a delegation family takes its
/// cut of its invocations, a family that owns cycles its cut of them, and
/// every other is a window family whose rows are addresses.
fn shard_source<'a>(
    setup: &'a ProverSetup,
    archive: &'a TraceArchive,
    family: FamilyId,
    index: u32,
    windows: &[u32],
) -> Result<ShardSource<'a>, ProverError> {
    let height = setup.registration(family).height;
    ShardSource::archived(
        &setup.program,
        archive,
        family,
        index,
        height,
        window_of(family, index, windows, height),
    )
    .map_err(ProverError::Trace)
}

/// [`shard_columns`] over a source the caller built: the streaming prover's.
pub(crate) fn shard_columns_of(
    setup: &ProverSetup,
    family: FamilyId,
    source: &ShardSource,
) -> Result<Vec<(PolyAddress, MultilinearPoly)>, ProverError> {
    let reg = setup.registration(family);
    let mut columns = (reg.fill)(source).map_err(ProverError::Trace)?;
    let counted = build_multiplicities(&reg.circuit.artifact, &columns, &reg.circuit.channels)
        .map_err(ProverError::Trace)?;
    columns.extend(counted);
    Ok(columns)
}

/// The shard's claimed time window, `docs/spec/proof.md` §8.
///
/// For a **cycle-owning** family it is read off the shard's own `M[0]` cycle
/// column: `[4·cycle(row 0), 4·max cycle + 4)`, the timestamps of the row-0 pc
/// write and one past the last row's last slot (`docs/spec/execution-trace.md`
/// §1, the clock's four slots, and §3, a query's write at `4·cycle + Δ`). Row 0
/// is live in every shard a plan cuts, and padding rows carry cycle 0, so the
/// maximum is the last live row's. The honest prover's window is
/// therefore the one its rows say; nothing in the circuit holds it there
/// (`docs/spec/proof.md` §8).
///
/// For a family whose rows are words rather than cycles — the window
/// families — it is [`TRIVIAL_TS_WINDOW`]: such a family owns no part of the
/// execution's time at all, and there is no column to read one off.
pub fn ts_window(family: FamilyId, base: &BaseLayer) -> [u64; 2] {
    if !constants::family::CYCLE_OWNING[family as usize] {
        return TRIVIAL_TS_WINDOW;
    }
    let cycles = base
        .get(PolyAddress::Memory(0))
        .expect("a family with a time window has its cycle column at M[0]");
    // A tampered cycle is read as its canonical value rather than refused: the
    // prover checks nothing (`docs/spec/gkr.md` §5.1), and a wrong window is a
    // proof the verifier refuses.
    let cycle = |i: usize| cycles.get_base(i).to_u64();
    let top = (0..cycles.len()).map(cycle).max().unwrap_or(0);
    let ts = |c: u64| c.saturating_mul(constants::memory::TS_STEP);
    [ts(cycle(0)), ts(top).saturating_add(4)]
}

/// A shard after its GKR proof: what its proof and its opening need but its
/// columns, and the live shard transcript, whose digest is the shard digest.
/// `docs/spec/streaming.md` §6's `PostGkr` entry.
pub(crate) struct ShardGkr {
    pub(crate) family: FamilyId,
    pub(crate) index: u32,
    pub(crate) ts_window: [u64; 2],
    pub(crate) witness_commitment: Commitment,
    pub(crate) outputs: Vec<Fp2>,
    pub(crate) gkr: GkrProof,
    /// The base claims' one point.
    pub(crate) point: Vec<Fp2>,
    pub(crate) transcript: Transcript,
}

impl ProvingContext<'_> {
    /// Shard `(family, index)`'s position in statement order, for the debug log.
    #[cfg(feature = "debug-info")]
    fn position(&self, family: FamilyId, index: u32) -> usize {
        verifier_core::statement_shards(&self.setup.vk.config, &self.global.statement)
            .iter()
            .position(|s| *s == (family, index))
            .unwrap_or_else(|| panic!("the statement has no shard ({family}, {index})"))
    }

    /// The shard's steps, `docs/spec/proof.md` §4: seed the transcript with
    /// the shard's `witness` commitment, draw the lookup challenges, run the
    /// forward pass and the GKR proof. The base claims' one point is read back
    /// by replaying the schedule over the proof, which checks nothing: a
    /// tampered witness still gets its proof.
    pub(crate) fn gkr_part(
        &self,
        family: FamilyId,
        index: u32,
        base: &BaseLayer,
        witness: &Commitment,
    ) -> ShardGkr {
        let reg = self.setup.registration(family);
        let artifact = &reg.circuit.artifact;
        // The begin line, before any work, and **the one line the whole log is
        // built around**: shards are proved concurrently, so a run that is
        // killed, OOMs or hangs leaves its last `begin` without a `done`, and
        // that pair names the shard that died. `docs/tools.md` §3.
        dlog!(
            Phase,
            family = family,
            "apogee shard    {:<22} [{}/{}] begin h={} witness-cols={}",
            debug::shard(family, index),
            self.position(family, index) + 1,
            self.global.statement.order.len(),
            debug::height(reg.height),
            artifact.witness.len()
        );
        // Declared under the `cfg` and read only inside one, so the default
        // build has neither the binding nor the `Instant::now` behind it.
        #[cfg(feature = "debug-info")]
        let clock = debug::Clock::start();
        let ts_window = ts_window(family, base);
        let (mut t, g, beta) =
            shard_transcript(self.global.digest, family, index, ts_window, witness);
        let challenges = shard_challenges(
            &reg.circuit,
            index,
            &self.global.statement.windows,
            &self.global.memory_challenges,
            g,
            beta,
        );
        dlog!(
            Detail,
            family = family,
            "apogee shard    {:<22} ts={} g={} beta={}",
            debug::shard(family, index),
            debug::ts_window(ts_window),
            debug::fp2(&g),
            debug::fp2(&beta)
        );
        let (outputs, gkr, replay_from) = {
            let values = forward(artifact, base, &challenges);
            // **`self_check` before the backward pass, and only here.** A
            // fill or a circuit the forward pass cannot satisfy is otherwise a
            // proof that fails `verify` with `LayerInconsistency { layer }` —
            // one number, from a verifier that cannot say whose shard it was or
            // what the gate meant. Running it here costs another pass over the
            // shard, which is why it is behind the feature and behind `Detail`,
            // and buys the gate list, the row, the relation's name and every
            // value that relation read (`gkr::explain_self_check`).
            debug_only!(if debug::enabled_for(debug::Level::Detail, family) {
                let who = debug::shard(family, index);
                let checked = debug::Clock::start();
                match gkr::self_check(artifact, &values, &challenges) {
                    Ok(()) => debug::line(&format!(
                        "apogee gkr      {who:<22} self_check ok layers={} ms={}",
                        artifact.depth(),
                        checked.ms()
                    )),
                    Err(failure) => {
                        // At `Phase`, not `Detail`: a reader who asked for the
                        // skeleton and got a failed self-check wants the whole
                        // explanation, not a hint that one exists.
                        debug::line(&format!(
                            "apogee gkr      {who:<22} self_check FAILED layer={} row={} relation={}",
                            failure.layer, failure.row, failure.relation
                        ));
                        for text in
                            gkr::explain_self_check(artifact, &values, &challenges, &failure)
                        {
                            debug::line(&format!("apogee gkr      {who:<22}   {text}"));
                        }
                    }
                }
            });
            // Per layer: the width the forward pass wrote, and whether the
            // layer is row-wise or halving. A layer whose columns are all zero
            // is a fill that wrote nothing into the cone below it, and a
            // reader who has the failing layer's number from `self_check`
            // reads its shape off this.
            debug_only!(if debug::enabled_for(debug::Level::Deep, family) {
                let who = debug::shard(family, index);
                // Per layer: the shape the forward pass wrote, and the bytes it
                // is holding. **No per-cell scan here.** Sweeping every column
                // of every layer for an all-zero test is ~90M `MultilinearPoly::get` calls on
                // one shard — it would make `deep` change what it is measuring,
                // which is the one thing a debugging aid may not do. The top
                // layer alone gets that test, below, where it is a handful of
                // columns and where an all-zero column is a root of 0.
                let mut cumulative = 0u64;
                for (k, columns) in values.layers.iter().enumerate() {
                    let list = &artifact.layers[k];
                    let bytes = columns.len() as u64 * (1u64 << list.num_vars) * 32;
                    cumulative += bytes;
                    debug::line(&format!(
                        "apogee gkr      {who:<22} layer {}/{} vars={} width={} {} {:.2} GiB \
                         cumulative {:.2} GiB",
                        k + 1,
                        artifact.depth(),
                        list.num_vars,
                        columns.len(),
                        if list.halving { "halving" } else { "row-wise" },
                        bytes as f64 / (1u64 << 30) as f64,
                        cumulative as f64 / (1u64 << 30) as f64,
                    ));
                }
                // The top layer, cell by cell: its columns are the outputs, so
                // an all-zero one is a root of 0 — a channel or a memory side
                // that proved nothing — and there are a handful of them.
                if let Some(top) = values.layers.last() {
                    let zero: Vec<usize> = top
                        .iter()
                        .enumerate()
                        .filter(|(_, c)| debug::all_zero(c))
                        .map(|(i, _)| i)
                        .collect();
                    if !zero.is_empty() {
                        debug::line(&format!(
                            "apogee gkr      {who:<22} top layer columns {zero:?} are ALL ZERO \
                             -- a root of 0 proves nothing"
                        ));
                    }
                }
            });
            let top = &values.layers[artifact.depth() - 1];
            let outputs: Vec<Fp2> = artifact
                .outputs
                .iter()
                .map(|out| match *out {
                    PolyAddress::Inner { offset, .. } => top[offset as usize].get(0),
                    other => panic!("an output is an inner column, not {other}"),
                })
                .collect();
            let replay_from = t.snapshot();
            let gkr = prove(artifact, &values, &challenges, &mut t);
            (outputs, gkr, replay_from)
        };
        let (point, replayed) = replay_point(artifact, &gkr, &outputs, &replay_from);
        assert_eq!(
            replayed,
            t.snapshot(),
            "the replayed schedule ends where the prover's transcript does"
        );
        // The GKR output roots, which are what `verify_shard_local` step 10a
        // holds against the statement and what the block's cross-shard product
        // multiplies. A root of 0 or 1 where the circuit computes a fraction
        // tree is the visible end of a channel that proved nothing.
        dlog!(
            Detail,
            family = family,
            "apogee shard    {:<22} outputs={} read_root={} write_root={}",
            debug::shard(family, index),
            outputs.len(),
            debug::fp2(&outputs[constants::memory::READ_ROOT]),
            debug::fp2(&outputs[constants::memory::WRITE_ROOT])
        );
        dlog!(
            Phase,
            family = family,
            "apogee shard    {:<22} gkr done layers={} rounds={} ms={}",
            debug::shard(family, index),
            gkr.layers.len(),
            gkr.layers.iter().map(|l| l.rounds.len()).sum::<usize>(),
            clock.ms()
        );
        ShardGkr {
            family,
            index,
            ts_window,
            witness_commitment: witness.clone(),
            outputs,
            gkr,
            point,
            transcript: t,
        }
    }

    /// The shard's proof, and the shard held for its opening batch: S5 ends
    /// the shard transcript in the shard digest (`docs/spec/proof.md` §4, §5),
    /// and the proof is the GKR pass's alone. What the batch's opening reads —
    /// the columns `base`, the openers of their `memory` and `witness`
    /// commitments, the point, layer 0's claims and the digest — is the
    /// [`HeldShard`].
    pub(crate) fn proof_part(
        &self,
        shard: ShardGkr,
        base: BaseLayer,
        memory: Option<Opener>,
        witness: Option<Opener>,
    ) -> (ShardProof, HeldShard) {
        let ShardGkr {
            family,
            index,
            ts_window,
            witness_commitment,
            outputs,
            gkr,
            point,
            transcript,
        } = shard;
        // Layer 0 is row-wise, so its final evaluations are the base claims, one
        // per committed column in layout order (`gkr_verify::verify`).
        let values = gkr.layers[0].final_evals.clone();
        let digest = transcript.digest();
        let proof = ShardProof {
            family,
            shard_index: index,
            ts_window,
            global_digest: self.global.digest,
            witness_commitment,
            outputs,
            gkr,
        };
        dlog!(
            Phase,
            family = family,
            "apogee shard    {:<22} done bytes={}",
            debug::shard(proof.family, proof.shard_index),
            proof.to_bytes().len()
        );
        let held = HeldShard {
            family,
            index,
            base,
            memory,
            witness,
            point,
            values,
            digest,
        };
        (proof, held)
    }
}

/// A proved shard, held for its opening batch (`docs/spec/streaming.md` §2):
/// its committed columns, the openers of its `M` and `W` commitments, and what
/// its GKR pass leaves the opening — the point every base claim sits at, the
/// claims' values in layout order `M`, `W`, `S`, and the shard digest the
/// batch transcript absorbs. Its family's `S` opener is the key's
/// ([`ProverSetup::setup_openers`]).
///
/// [`open_batch`] consumes it, and its columns go with the opening.
pub struct HeldShard {
    pub(crate) family: FamilyId,
    pub(crate) index: u32,
    pub(crate) base: BaseLayer,
    pub(crate) memory: Option<Opener>,
    pub(crate) witness: Option<Opener>,
    pub(crate) point: Vec<Fp2>,
    pub(crate) values: Vec<Fp2>,
    pub(crate) digest: Digest,
}

impl HeldShard {
    /// The shard, `(family, index)`.
    pub fn shard(&self) -> (FamilyId, u32) {
        (self.family, self.index)
    }

    /// What it holds, in bytes: its committed columns at their backings'
    /// widths, at most 8 bytes an entry, and its `M` and `W` openers — the
    /// inner images, outer slices and commitments its opening reads. Pass 2
    /// keeps this of every proved shard until its batch is opened
    /// (`docs/spec/streaming.md` §2).
    pub fn bytes(&self, setup: &ProverSetup) -> usize {
        let artifact = &setup.registration(self.family).circuit.artifact;
        let columns: usize = (0..3)
            .flat_map(|g| group(artifact, &self.base, g))
            .map(|c| match c.backing() {
                PolyBacking::U1(limbs, _) => 8 * limbs.len(),
                PolyBacking::U8(v) => v.len(),
                PolyBacking::U16(v) => 2 * v.len(),
                PolyBacking::U32(v) => 4 * v.len(),
                PolyBacking::Fp(v) => 8 * v.len(),
                PolyBacking::Fp2(v) => 16 * v.len(),
            })
            .sum();
        let openers: usize = [&self.memory, &self.witness]
            .into_iter()
            .flatten()
            .map(opener_bytes)
            .sum();
        columns + openers
    }
}

/// What an opener holds, in bytes: its outer slices' images, quotients and
/// chains, its inner images and its commitment's payloads.
fn opener_bytes(o: &Opener) -> usize {
    let fp = |v: &[field::Fp]| 8 * v.len();
    let slices: usize = o
        .slices
        .iter()
        .map(|s| {
            let chain = s.chain.as_ref().map_or(0, |c| {
                c.bits1.len() + fp(&c.q1) + c.bits2.len() + fp(&c.q2) + fp(&c.payload)
            });
            fp(&s.image) + fp(&s.quotient) + chain
        })
        .sum();
    let inner: usize = o.inner.iter().map(|v| fp(v)).sum();
    let commitment: usize = o.commitment.0.iter().map(|p| fp(p)).sum();
    slices + inner + commitment
}

/// What a worker of `memory` bytes gives its jobs: all but an eighth, which
/// is left to the system, the executor's tables and the allocator: a
/// scheduler's budget.
pub fn usable_memory(memory: u64) -> u64 {
    memory - memory / 8
}

/// The environment variable that delays every opening of pass 2
/// (`docs/spec/streaming.md` §2, "The opening delay"): a whole number of
/// milliseconds each batch sleeps before its opening starts, in the one
/// opening's turn, so the batches that close meanwhile back up behind it. A
/// measurement switch, never for production: when a batch is opened reaches
/// no proof byte.
pub const OPEN_DELAY_VAR: &str = "APOGEE_OPEN_DELAY_MS";

/// [`OPEN_DELAY_VAR`] as `std::env::var` reads it, the delay it names:
/// unset, none; set, a whole number of milliseconds, digits optionally
/// grouped by `_`. Anything else is
/// [`ProverError::OpenDelay`], naming the variable and what does not parse.
pub(crate) fn open_delay_of(
    read: Result<String, std::env::VarError>,
) -> Result<std::time::Duration, ProverError> {
    let refused = |e: String| ProverError::OpenDelay(format!("{OPEN_DELAY_VAR}: {e}"));
    let value = match read {
        Ok(value) => value,
        Err(std::env::VarError::NotPresent) => return Ok(std::time::Duration::ZERO),
        Err(std::env::VarError::NotUnicode(_)) => return Err(refused("it is not unicode".into())),
    };
    let digits: String = value.trim().chars().filter(|&c| c != '_').collect();
    // `u64`'s parse takes a leading `+`, which no count of milliseconds has.
    match digits.parse() {
        Ok(ms) if digits.bytes().all(|b| b.is_ascii_digit()) => {
            Ok(std::time::Duration::from_millis(ms))
        }
        _ => Err(refused(format!(
            "{:?} is not a whole number of milliseconds",
            value.trim()
        ))),
    }
}

/// [`OPEN_DELAY_VAR`], read now ([`open_delay_of`]): what every opening of
/// pass 2 sleeps before it starts, zero where it is unset. One that does
/// not parse is [`ProverError::OpenDelay`], which the streaming prover
/// returns before any work.
pub(crate) fn open_delay() -> Result<std::time::Duration, ProverError> {
    open_delay_of(std::env::var(OPEN_DELAY_VAR))
}

/// The machine's physical memory in bytes, read with no dependency
/// (`docs/spec/streaming.md` §2): on Linux `/proc/meminfo`'s `MemTotal`,
/// lowered to the process's cgroup limit where one is set; on macOS
/// `sysctl -n hw.memsize`. `None` on any other system, or where it does not
/// read.
pub fn machine_memory() -> Option<u64> {
    if cfg!(target_os = "linux") {
        let total = meminfo_total(&std::fs::read_to_string("/proc/meminfo").ok()?)?;
        Some(cgroup_limit().map_or(total, |limit| limit.min(total)))
    } else if cfg!(target_os = "macos") {
        let out = std::process::Command::new("/usr/sbin/sysctl")
            .args(["-n", "hw.memsize"])
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        std::str::from_utf8(&out.stdout).ok()?.trim().parse().ok()
    } else {
        None
    }
}

/// The cores this process may use, `std::thread::available_parallelism`,
/// which on Linux reads the affinity mask and the cgroup's CPU quota; 1
/// where it does not say.
pub fn machine_cores() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// `MemTotal` in bytes, from `/proc/meminfo`'s text: its line
/// `MemTotal:  <n> kB`.
fn meminfo_total(meminfo: &str) -> Option<u64> {
    let rest = meminfo.lines().find_map(|l| l.strip_prefix("MemTotal:"))?;
    let mut words = rest.split_whitespace();
    let kib: u64 = words.next()?.parse().ok()?;
    if words.next() != Some("kB") {
        return None;
    }
    kib.checked_mul(1024)
}

/// The process's cgroup v2 path, from `/proc/self/cgroup`'s text: its
/// `0::<path>` line's.
fn cgroup_v2_path(cgroup: &str) -> Option<&str> {
    cgroup.lines().find_map(|l| l.strip_prefix("0::"))
}

/// The least memory limit set on the process's cgroup: every `memory.max`
/// from its cgroup v2 directory up to the hierarchy's root — `max`, no
/// limit, does not parse — and cgroup v1's `memory.limit_in_bytes`, whose no
/// limit is a value above any memory.
fn cgroup_limit() -> Option<u64> {
    let read = |path: &std::path::Path| -> Option<u64> {
        std::fs::read_to_string(path).ok()?.trim().parse().ok()
    };
    let root = std::path::Path::new("/sys/fs/cgroup");
    let mut limits: Vec<u64> = Vec::new();
    let own = std::fs::read_to_string("/proc/self/cgroup").ok();
    if let Some(path) = own.as_deref().and_then(cgroup_v2_path) {
        let mut dir = root.join(path.trim_start_matches('/'));
        while dir.starts_with(root) {
            limits.extend(read(&dir.join("memory.max")));
            if !dir.pop() {
                break;
            }
        }
    }
    limits.extend(read(&root.join("memory/memory.limit_in_bytes")));
    limits.into_iter().min()
}

/// The sum of the `max_in_flight` largest of `shards`: what the workers hold
/// at once, at most, when each holds one shard.
fn heaviest(mut shards: Vec<u64>, max_in_flight: usize) -> u64 {
    shards.sort_unstable_by(|a, b| b.cmp(a));
    shards.into_iter().take(max_in_flight).sum()
}

/// A row of an execution family's buffer, `trace::FamilyTrace`'s columns:
/// `cycle` 8 bytes, `pc` and `next_pc` 4 each, `present` 1, and each of the
/// eight roles' query, its `addr` 4 and its `read_ts`, `read_value` and
/// `write_value` 8 each. A buffer grows a row at a time and is handed over at
/// its height, a power of two, so it holds no more than its rows.
const FAMILY_ROW_BYTES: u64 = 8 + 4 + 4 + 1 + 8 * (4 + 8 + 8 + 8);

/// An entry of a delegation family's buffer of `words` words and `carry`
/// values carried, `trace::DelegationTrace`'s columns: `cycle` 8 bytes,
/// `base` 4, a query's 28 a word and 8 a value. An entry is pushed at a time
/// and a buffer handed over before it passes a shard's entries, a power of
/// two, so it holds no more than those.
fn entry_bytes(words: usize, carry: usize) -> u64 {
    12 + 28 * words as u64 + 8 * carry as u64
}

/// What an execution family's fill holds a row beside its columns
/// (`docs/spec/streaming.md` §1): its decoded row (`fill`'s `prelude`), kept
/// until the family has written its columns, and, while a memory column
/// builder runs, its frame's events (`trace::build_memory_columns`, then
/// `trace::build_frame_witness`), a vector a row of one `Option<MemoryEvent>`
/// a query of the frame, its block rounded to 16 bytes and charged 16 more
/// for the allocator's header.
fn record_bytes(family: FamilyId) -> u64 {
    let slot = std::mem::size_of::<Option<trace::MemoryEvent>>();
    let events =
        (constraints::memory::frame_queries(family).len() * slot).next_multiple_of(16) + 16;
    (fill::DECODED_BYTES + std::mem::size_of::<Vec<Option<trace::MemoryEvent>>>() + events) as u64
}

/// What committing `entries` entries of a shard's columns under its root
/// level `root` holds (`pcs::commit`; `docs/spec/streaming.md` §1): the
/// `A` views it reads beside the opener it leaves,
/// [`pcs::commit::views_bytes`] and [`pcs::commit::opener_bytes`]
/// (`docs/spec/pcs.md` §8.1). A
/// slice's image digits and a block's accumulators are its rayon tasks',
/// bounded by the pool and not counted here.
fn commit_bytes(root: &Level, entries: u64) -> u64 {
    if entries == 0 {
        return 0;
    }
    pcs::commit::views_bytes(root) + pcs::commit::opener_bytes(root, entries)
}

impl FamilyRegistration {
    /// The most a pass-2 worker holds while it proves one shard of the
    /// family, in bytes (`docs/spec/streaming.md` §1): the most of the
    /// shard's three stages. Its **fill**, [`FamilyRegistration::fill_bytes`],
    /// over the shard's rows, which go once the fill has read them. Its
    /// **commitments**: the committed columns at 8 bytes an entry, the `M`
    /// opener beside the `W` one being formed and the views `pcs::commit`
    /// reads. And its **GKR pass**: the columns and both openers, which the
    /// shard keeps for its opening, every inner layer as `Fp2`, the copy of
    /// the widest one `gkr::prove` reduces, and an `eq` table over the rows.
    /// An opener is charged once, as its shard's held bound charges it.
    pub fn shard_bytes(&self) -> u64 {
        let a = &self.circuit.artifact;
        let cells = |k: usize| u64::from(a.layer_width(k)) << a.layer_vars(k);
        let inner: u64 = (1..=a.depth()).map(cells).sum();
        let widest = (1..=a.depth()).map(cells).max().unwrap_or(0);
        let columns = 8 * cells(0);
        let openers = self.openers_bytes();
        let views = opening_shape(a)
            .root()
            .map_or(0, |root| pcs::commit::views_bytes(&root));
        let commit = columns + views + openers;
        let gkr = columns + openers + 16 * (inner + widest + (1u64 << a.trace_vars));
        self.fill_bytes().max(commit).max(gkr)
    }

    /// The most a pass-1 worker holds for one shard of the family, in bytes
    /// (`docs/spec/streaming.md` §1): its fill,
    /// [`FamilyRegistration::fill_bytes`], whose rows its worker holds until
    /// it claims the next, and the `M` group's commitment under the shard's
    /// root level. Pass 1 proves nothing, so no inner layer is ever built.
    pub fn pass1_shard_bytes(&self) -> u64 {
        let a = &self.circuit.artifact;
        let memory = committed_groups(a)[0] as u64 * (1u64 << a.trace_vars);
        let commit = opening_shape(a)
            .root()
            .map_or(0, |root| commit_bytes(&root, memory));
        self.fill_bytes() + commit
    }

    /// The most a worker's fill of one shard of the family holds, in either
    /// pass, in bytes (`docs/spec/streaming.md` §1): the shard's rows, none
    /// for a window family, whose fill reads the final state every window
    /// shard shares; an execution family's fill's records a row; and the
    /// fill's columns, every committed column at 8 bytes an entry, as a
    /// builder writes it (`u64` or `Fp`) or at its compacted backing's width,
    /// the multiplicities pass 2 counts among them, and two more, the one
    /// being compacted in both forms (`trace::column`) and one whole-height
    /// vector a builder holds beside it.
    fn fill_bytes(&self) -> u64 {
        let a = &self.circuit.artifact;
        let rows = 1u64 << a.trace_vars;
        let chunk = if program::owns_cycles(self.family) {
            FAMILY_ROW_BYTES * rows
        } else if let Some(words) = program::delegation_frame_words(self.family) {
            let entries = rows / u64::from(program::delegation_rows(self.family));
            entry_bytes(words, program::delegation_carry(self.family)) * entries
        } else {
            0
        };
        let records = match program::owns_cycles(self.family) {
            true => record_bytes(self.family) * rows,
            false => 0,
        };
        let columns = 8 * (u64::from(a.layer_width(0)) + 2) * rows;
        chunk + records + columns
    }

    /// The most a proved shard of the family holds for its opening batch, in
    /// bytes (`docs/spec/streaming.md` §2): its committed columns, `M`, `W`
    /// and `S`, at 8 bytes an entry, the widest backing, and its `M` and `W`
    /// openers ([`FamilyRegistration::openers_bytes`]). A function of the
    /// circuit alone: an opener's lengths are its shape's. [`HeldShard::bytes`]
    /// of a shard of the family is at most this, less where a column's backing
    /// is narrower than 8 bytes.
    pub fn held_bytes(&self) -> u64 {
        let a = &self.circuit.artifact;
        let rows = 1u64 << a.trace_vars;
        let groups = committed_groups(a);
        let columns = 8 * groups.iter().map(|&c| c as u64).sum::<u64>() * rows;
        columns + self.openers_bytes()
    }

    /// A shard's `M` and `W` openers, what `pcs::commit` leaves of each under
    /// the shard's root level ([`pcs::commit::opener_bytes`]): held from the
    /// group's commitment, in pass 2, to its batch's opening.
    fn openers_bytes(&self) -> u64 {
        let a = &self.circuit.artifact;
        let rows = 1u64 << a.trace_vars;
        let groups = committed_groups(a);
        opening_shape(a).root().map_or(0, |root| {
            groups[..2]
                .iter()
                .filter(|&&c| c > 0)
                .map(|&c| pcs::commit::opener_bytes(&root, c as u64 * rows))
                .sum()
        })
    }
}

/// The `max_in_flight` costliest of a statement's shards at `cost` a shard
/// of its family: the statement of `config` and shard counts `counts`, its
/// families registered as `families`.
fn statement_window(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    max_in_flight: usize,
    cost: fn(&FamilyRegistration) -> u64,
) -> u64 {
    assert_eq!(
        counts.len(),
        config.families.len(),
        "statement_window: one shard count per family in the VmConfig"
    );
    // A window is the costliest shards whatever their order: each family's
    // cost its count of times, at most `max_in_flight` of each.
    let shards = config
        .families
        .iter()
        .zip(counts)
        .flat_map(|(&(family, _), &count)| {
            let f = families
                .iter()
                .find(|f| f.family == family)
                .unwrap_or_else(|| panic!("family {family} is not registered for this config"));
            let take = (count as usize).min(max_in_flight);
            std::iter::repeat_n(cost(f), take)
        })
        .collect();
    heaviest(shards, max_in_flight)
}

/// The in-flight window of a statement of `config` and shard counts
/// `counts` at `max_in_flight`, its families registered as `families`
/// ([`register`]): its `max_in_flight` costliest shards'
/// [`FamilyRegistration::shard_bytes`], the most the workers can hold at
/// once. [`ProverSetup::window_bytes`] over a setup's own; it needs no key.
pub fn window_bytes_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    max_in_flight: usize,
) -> u64 {
    statement_window(
        families,
        config,
        counts,
        max_in_flight,
        FamilyRegistration::shard_bytes,
    )
}

/// Pass 1's in-flight window of a statement of `config` and shard counts
/// `counts` at `max_in_flight`, its families registered as `families`
/// ([`register`]): its `max_in_flight` costliest shards'
/// [`FamilyRegistration::pass1_shard_bytes`], the most pass 1's workers, or
/// a window round, can hold at once (`docs/spec/streaming.md` §1).
/// [`ProverSetup::pass1_window_bytes`] over a setup's own; it needs no key.
pub fn pass1_window_bytes_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    max_in_flight: usize,
) -> u64 {
    statement_window(
        families,
        config,
        counts,
        max_in_flight,
        FamilyRegistration::pass1_shard_bytes,
    )
}

/// The most pass 2 can hold for the openings of a statement of `config` and
/// shard counts `counts` at once, its families registered as `families`
/// ([`register`]): every shard of it held at its family's
/// [`FamilyRegistration::held_bytes`] (`docs/spec/streaming.md` §2). A
/// worker opens the batch its shard closes, one opening at a time, while the
/// others go on proving, so a shard is held until its own batch's opening
/// ends however many batches close behind it: no cut or `max_in_flight`
/// bounds the held shards below this, and a schedule under which no opening
/// ends before the last shard is placed reaches it. Known once pass 1 has
/// fixed the statement; [`ProverSetup::held_bytes`] over a setup's own; it
/// needs no key.
pub fn held_bytes_of(families: &[FamilyRegistration], config: &VmConfig, counts: &[u32]) -> u64 {
    assert_eq!(
        counts.len(),
        config.families.len(),
        "held_bytes_of: one shard count per family in the VmConfig"
    );
    config
        .families
        .iter()
        .zip(counts)
        .fold(0u64, |held, (&(family, _), &count)| {
            let f = families
                .iter()
                .find(|f| f.family == family)
                .unwrap_or_else(|| panic!("family {family} is not registered for this config"));
            held.saturating_add(u64::from(count).saturating_mul(f.held_bytes()))
        })
}

/// The `max_in_flight` largest held bounds among the shards of a statement
/// of `config` and shard counts `counts`, its families registered as
/// `families` ([`register`]): the most that many claims reserve under a held
/// cap while their shards are in flight, each at its family's
/// [`FamilyRegistration::held_bytes`] (`docs/spec/streaming.md` §2, "What a
/// capped pass 2 holds"). [`ProverSetup::held_window`] over a setup's own; it
/// needs no key.
pub fn held_window_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    max_in_flight: usize,
) -> u64 {
    statement_window(
        families,
        config,
        counts,
        max_in_flight,
        FamilyRegistration::held_bytes,
    )
}

/// Pass 2's in-flight window **beside a held cap**, of a statement of
/// `config` and shard counts `counts` at `max_in_flight`, its families
/// registered as `families` ([`register`]): its `max_in_flight` costliest
/// shards' [`FamilyRegistration::shard_bytes`] less their held bounds, which
/// the cap reserves for each from its claim (`docs/spec/streaming.md` §2,
/// "What a capped pass 2 holds"): what a shard in flight holds past its
/// reservation at the most of its stages. Its held bound, its committed
/// columns and its `M` and `W` openers, is within its `shard_bytes`, each
/// charged once, and reserved from its claim, before the openers exist. The
/// cap, this and one opening ([`opening_bytes_of`]) are what a capped pass 2
/// holds at most. [`ProverSetup::window_beside_held`] over a setup's own; it
/// needs no key.
pub fn window_beside_held_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    max_in_flight: usize,
) -> u64 {
    statement_window(families, config, counts, max_in_flight, |f| {
        f.shard_bytes().saturating_sub(f.held_bytes())
    })
}

impl ProverSetup {
    /// What a worker holds while it proves one shard of `family`
    /// ([`FamilyRegistration::shard_bytes`]).
    pub fn shard_bytes(&self, family: FamilyId) -> u64 {
        self.registration(family).shard_bytes()
    }

    /// What a pass-1 worker holds for one shard of `family`
    /// ([`FamilyRegistration::pass1_shard_bytes`]).
    pub fn pass1_shard_bytes(&self, family: FamilyId) -> u64 {
        self.registration(family).pass1_shard_bytes()
    }

    /// Pass 1's in-flight window of a statement of shard counts `counts` at
    /// `max_in_flight` ([`pass1_window_bytes_of`]): its `max_in_flight`
    /// costliest shards' [`ProverSetup::pass1_shard_bytes`].
    pub fn pass1_window_bytes(&self, counts: &[u32], max_in_flight: usize) -> u64 {
        pass1_window_bytes_of(&self.families, &self.vk.config, counts, max_in_flight)
    }

    /// The most pass 2 can hold for the openings of a statement of shard
    /// counts `counts` at once ([`held_bytes_of`]): every shard of it held.
    pub fn held_bytes(&self, counts: &[u32]) -> u64 {
        held_bytes_of(&self.families, &self.vk.config, counts)
    }

    /// The `max_in_flight` largest held bounds of a statement of shard
    /// counts `counts` ([`held_window_of`]).
    pub fn held_window(&self, counts: &[u32], max_in_flight: usize) -> u64 {
        held_window_of(&self.families, &self.vk.config, counts, max_in_flight)
    }

    /// Pass 2's in-flight window beside a held cap, of a statement of shard
    /// counts `counts` at `max_in_flight` ([`window_beside_held_of`]).
    pub fn window_beside_held(&self, counts: &[u32], max_in_flight: usize) -> u64 {
        window_beside_held_of(&self.families, &self.vk.config, counts, max_in_flight)
    }

    /// The in-flight window of a statement of shard counts `counts` at
    /// `max_in_flight` ([`window_bytes_of`]): its `max_in_flight` costliest
    /// shards' [`ProverSetup::shard_bytes`], the most the workers can hold
    /// at once.
    pub fn window_bytes(&self, counts: &[u32], max_in_flight: usize) -> u64 {
        window_bytes_of(&self.families, &self.vk.config, counts, max_in_flight)
    }
}

/// The entries of the root successor of a batch of shards of `kinds`: its
/// **class**, `2^μ`, the witness its root fold commits and level 1's input,
/// its layout's end padded to a power of two (`docs/spec/pcs.md` §4, §5):
/// what the prover allocates for the batch's root fold; `None` if the planner
/// refuses the batch.
pub fn root_successor(kinds: &[Kind]) -> Option<usize> {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    class(&shapes)
}

/// [`root_successor`] over shards' shapes.
fn class(shapes: &[Shape]) -> Option<usize> {
    let s = Schedule::new(shapes, pcs::GROUPING)?;
    Some(Layout::new(&s.parts(0)).class())
}

/// The opening model of a batch of shards of `kinds`, in their order, in
/// bytes: `pcs::open_bytes` of the batch's schedule, the peak of the
/// opening's simultaneous allocations as the model counts them. The held
/// shards' columns and `M` and `W` openers are not in it: they are what
/// [`FamilyRegistration::held_bytes`] bounds, as the key's `S` openers are
/// the key's. A function of the kinds alone, so it needs no key; `u64::MAX`
/// for a batch the planner refuses, which nothing opens.
pub fn opening_bytes_of(kinds: &[Kind]) -> u64 {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    match Schedule::new(&shapes, pcs::GROUPING) {
        Some(s) => pcs::open_bytes(&s),
        None => u64::MAX,
    }
}

/// What the opening model leaves out of a fold, at a few hundred bytes a
/// block (`pcs::open_moments`): its challenges' and payloads' share.
pub const LEFT_OUT_PER_BLOCK: u64 = 512;

/// What the opening model leaves out of a fold, at a few kilobytes a group,
/// a slice or an opening slice (`pcs::open_moments`): the opening slices,
/// the quotients' copies, the patterns, the rows' `eq` table.
pub const LEFT_OUT_PER_PIECE: u64 = 8 << 10;

/// A batch's **opening allowance**, shards of `kinds` in their order, in
/// bytes (`docs/spec/orchestration.md` §7.1): the opening model at the
/// batch's own schedule, [`opening_bytes_of`], with what the model leaves
/// out — [`LEFT_OUT_PER_BLOCK`] a block and [`LEFT_OUT_PER_PIECE`] a group, a
/// slice and an opening slice of every fold. The prover holds it to the
/// hook's `O_K` before it opens the batch ([`ProverError::Sizing`]), and a
/// deployment's derivation bounds it over every legal batch; measurement
/// confirms the bound, never sets it. `u64::MAX` for a batch the planner
/// refuses, which nothing opens.
pub fn opening_allowance(kinds: &[Kind]) -> u64 {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    let Some(s) = Schedule::new(&shapes, pcs::GROUPING) else {
        return u64::MAX;
    };
    let left_out: u64 = (0..s.folds())
        .map(|h| {
            let lay = Layout::new(&s.parts(h));
            let pieces = (lay.groups.len() + lay.slices.len() + lay.opens.len()) as u64;
            LEFT_OUT_PER_BLOCK * lay.blocks as u64 + LEFT_OUT_PER_PIECE * pieces
        })
        .sum();
    pcs::open_bytes(&s).saturating_add(left_out)
}

/// Open batch `[start, start + shards.len())`, `docs/spec/proof.md` §5.2: a
/// fresh sponge absorbs the global state digest and the range (O1), then each
/// shard's digest (O2), and one Akita proof opens every claim of the batch's
/// shards in it (O3, `docs/spec/pcs.md` §7), as they stand: any sequence of
/// kinds, no shape and no padding. Returns the batch and its transcript's
/// event log.
///
/// `shards` are the statement's at those positions, in order: each gives its
/// groups in layout order — its `M` and `W` openers with their columns, and
/// its family's `S` opener, the key's, with its `S` columns — a group of no
/// column left out, its point and its values. It consumes them, so the
/// batch's columns are dropped with its opening. The prover checks nothing
/// about the claims: a shard whose columns are not its commitments' makes an
/// opening the verifier refuses.
pub fn open_batch(
    ctx: &ProvingContext,
    start: u32,
    shards: Vec<HeldShard>,
) -> (OpeningBatch, Vec<TranscriptEvent>) {
    let end = u32::try_from(shards.len())
        .ok()
        .filter(|n| (1..=MAX_BATCH_SHARDS).contains(n))
        .and_then(|n| start.checked_add(n))
        .expect("an opening batch holds 1 to MAX_BATCH_SHARDS shards");
    let order = statement_shards(&ctx.setup.vk.config, &ctx.global.statement);
    assert!(
        order
            .get(start as usize..end as usize)
            .is_some_and(|range| range.iter().zip(&shards).all(|(at, s)| *at == s.shard())),
        "open_batch: the shards are not the statement's at [{start}, {end})"
    );
    dlog!(
        Phase,
        "apogee open     [{start}, {end}) begin shards={}",
        shards.len()
    );
    #[cfg(feature = "debug-info")]
    let clock = debug::Clock::start();
    let digests: Vec<Digest> = shards.iter().map(|s| s.digest).collect();
    let mut t = batch_transcript(ctx.global.digest, start, end, &digests);
    let columns: Vec<[Vec<&MultilinearPoly>; 3]> = shards
        .iter()
        .map(|s| {
            let artifact = &ctx.setup.registration(s.family).circuit.artifact;
            core::array::from_fn(|g| group(artifact, &s.base, g))
        })
        .collect();
    let openers: Vec<pcs::ShardOpener> = shards
        .iter()
        .zip(&columns)
        .map(|(s, columns)| {
            let setup = ctx.setup.setup_openers[ctx.setup.position(s.family)].as_ref();
            let commitments = [s.memory.as_ref(), s.witness.as_ref(), setup]
                .into_iter()
                .zip(columns)
                .filter_map(|(opener, columns)| {
                    assert_eq!(
                        opener.is_some(),
                        !columns.is_empty(),
                        "an opener per nonempty group"
                    );
                    opener.map(|o| (o, Source::Columns(columns)))
                })
                .collect();
            pcs::ShardOpener {
                commitments,
                point: &s.point,
                values: &s.values,
            }
        })
        .collect();
    let opening = pcs::open(&mut t, &ctx.setup.vk.pcs.0, &openers);
    let batch = OpeningBatch {
        start,
        end,
        opening,
    };
    dlog!(
        Phase,
        "apogee open     [{start}, {end}) done bytes={} ms={}",
        {
            let mut w = verifier_core::wire::Writer::new();
            verifier_core::write_opening(&mut w, &batch.opening);
            w.bytes.len()
        },
        clock.ms()
    );
    (batch, t.event_log().to_vec())
}

/// The point every base claim of `proof` sits at, and the transcript's state
/// after it: `docs/spec/gkr.md` §5.2's schedule replayed over the proof from
/// `from`, absorbing and squeezing exactly as `gkr::verify` does and checking
/// nothing. Layer 0's transition is row-wise, so the point is its sumcheck's
/// challenges, one per base variable. The prover asserts the state it ends in
/// is its own, which is what holds this copy of the schedule to the engine's.
fn replay_point(
    artifact: &constraints::CircuitArtifact,
    proof: &GkrProof,
    outputs: &[Fp2],
    from: &TranscriptSnapshot,
) -> (Vec<Fp2>, TranscriptSnapshot) {
    let mut t = Transcript::restore(from);
    t.append_ext(tags::GKR_OUTPUTS, outputs);
    let mut point: Vec<Fp2> = Vec::new();
    for k in (0..artifact.depth()).rev() {
        t.challenge(tags::GKR_BATCH);
        let layer = &proof.layers[k];
        point = layer
            .rounds
            .iter()
            .map(|round| {
                t.append_ext(tags::SUMCHECK_ROUND, round);
                t.challenge(tags::SUMCHECK_CHALLENGE)
            })
            .collect();
        t.append_ext(tags::GKR_LAYER_CLAIMS, &layer.final_evals);
        if artifact.layers[k].halving {
            point.push(t.challenge(tags::GKR_CHILD));
        }
    }
    (point, t.snapshot())
}

/// Prove shard `(family, shard_idx)` of the statement `ctx` committed, from
/// the archived execution: the per-shard entry point. Only shard-local
/// steps; the global phase is `global_commit_phase`, whose state `ctx` holds,
/// and the opening is its batch's ([`open_batch`]).
pub fn prove_shard(
    ctx: &ProvingContext,
    archive: &TraceArchive,
    family: FamilyId,
    shard_idx: u32,
) -> ShardProof {
    let windows = &ctx.global.statement.windows;
    let columns = shard_columns(ctx.setup, archive, family, shard_idx, windows)
        .unwrap_or_else(|e| panic!("shard ({family}, {shard_idx}): {e}"));
    prove_shard_columns(ctx, family, shard_idx, columns).0
}

/// [`prove_shard`] over columns the caller supplies — the honest ones from
/// [`shard_columns`], or a tampered copy — with the shard held for its
/// opening batch, and the shard transcript's event log, which ends with the
/// GKR pass. The prover checks nothing about them: a wrong column makes a
/// proof the verifier refuses, a wrong `M` column one whose opening fails
/// against the statement's commitment.
pub fn prove_shard_columns(
    ctx: &ProvingContext,
    family: FamilyId,
    shard_idx: u32,
    columns: Vec<(PolyAddress, MultilinearPoly)>,
) -> (ShardProof, HeldShard, Vec<TranscriptEvent>) {
    let base = BaseLayer::new(columns);
    let memory = ctx.setup.commit_group(family, &base, 0);
    let witness = ctx.setup.commit_group(family, &base, 1);
    let gkr = ctx.gkr_part(family, shard_idx, &base, &commitment_of(witness.as_ref()));
    let events = gkr.transcript.event_log().to_vec();
    let (proof, held) = ctx.proof_part(gkr, base, memory, witness);
    (proof, held, events)
}

#[cfg(test)]
mod tests {
    use super::*;

    const GIB: u64 = 1 << 30;

    /// **`APOGEE_OPEN_DELAY_MS` is a whole number of milliseconds or
    /// nothing** (`docs/spec/streaming.md` §2, "The opening delay"), as
    /// `std::env::var` reads it: unset is no delay; a value is its
    /// milliseconds, `_`-grouped digits allowed, surrounding space ignored,
    /// 0 among them; and anything else, one not unicode
    /// among them, is `ProverError::OpenDelay`, naming the variable and the
    /// value, which the streaming prover returns before any work.
    #[test]
    fn the_open_delay_is_milliseconds_or_refused() {
        use std::env::VarError;
        use std::time::Duration;
        assert_eq!(
            open_delay_of(Err(VarError::NotPresent)),
            Ok(Duration::ZERO),
            "unset: no delay"
        );
        for (value, ms) in [
            ("0", 0),
            ("250", 250),
            (" 1_500 ", 1500),
            ("18446744073709551615", u64::MAX),
        ] {
            assert_eq!(
                open_delay_of(Ok(value.into())),
                Ok(Duration::from_millis(ms)),
                "{value:?}"
            );
        }
        for bad in [
            "",
            " ",
            "_",
            "+5",
            "-5",
            "1.5",
            "5ms",
            "1e3",
            "0x10",
            "18446744073709551616",
        ] {
            assert_eq!(
                open_delay_of(Ok(bad.into())),
                Err(ProverError::OpenDelay(format!(
                    "APOGEE_OPEN_DELAY_MS: {:?} is not a whole number of milliseconds",
                    bad.trim()
                ))),
                "{bad:?}"
            );
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            let garbled = std::ffi::OsString::from_vec(vec![0xff]);
            assert_eq!(
                open_delay_of(Err(VarError::NotUnicode(garbled))),
                Err(ProverError::OpenDelay(
                    "APOGEE_OPEN_DELAY_MS: it is not unicode".into()
                ))
            );
        }
    }

    /// The probe's readings, from the files' own forms, and the window's
    /// choice of shards; and on Linux and macOS, the machine's memory reads.
    #[test]
    fn the_machine_probe_reads_its_sources() {
        let meminfo = "MemTotal:       16314748 kB\nMemFree:         1004060 kB\n";
        assert_eq!(meminfo_total(meminfo), Some(16_314_748 * 1024));
        assert_eq!(meminfo_total("MemFree: 5 kB\n"), None);
        assert_eq!(meminfo_total("MemTotal: 5 MB\n"), None);
        assert_eq!(meminfo_total("MemTotal: many kB\n"), None);
        assert_eq!(
            cgroup_v2_path("12:memory:/docker/abc\n0::/system.slice/prover.service\n"),
            Some("/system.slice/prover.service")
        );
        assert_eq!(cgroup_v2_path("4:cpu:/\n"), None);
        assert_eq!(heaviest(vec![3, 9, 1, 7], 2), 16);
        assert_eq!(heaviest(vec![3, 9], 8), 12);
        assert_eq!(heaviest(Vec::new(), 8), 0);
        if cfg!(any(target_os = "linux", target_os = "macos")) {
            assert!(machine_memory().is_some_and(|m| m > 0));
        }
        assert!(machine_cores() >= 1);
    }

    /// A statement of more than `2^32` rows is refused once its counts exist
    /// (`docs/spec/proof.md` §1.1), naming its rows; one of exactly `2^32`
    /// is not.
    #[test]
    fn a_statement_past_2_32_rows_is_refused_naming_its_rows() {
        let config = VmConfig {
            families: vec![(family::ADD_SUB_LUI_AUIPC, 1 << 22)],
            bytecode_size_words: 1 << 20,
        };
        assert_eq!(check_rows(&config, &[1024]), Ok(()));
        assert_eq!(
            check_rows(&config, &[1025]),
            Err(ProverError::Rows { rows: 1025 << 22 })
        );
    }

    /// **A worker gives its jobs all but an eighth**: 56 GiB of 64, 84 of
    /// 96.
    #[test]
    fn a_worker_gives_its_jobs_all_but_an_eighth() {
        assert_eq!(usable_memory(64 * GIB), 56 * GIB);
        assert_eq!(usable_memory(96 * GIB), 84 * GIB);
        assert_eq!(usable_memory(0), 0);
        assert_eq!(usable_memory(7), 7, "an eighth of 7 bytes is none");
        assert_eq!(usable_memory(u64::MAX), u64::MAX - u64::MAX / 8);
    }

    /// A capacity refusal names what the job needs at one shard in flight
    /// and what its worker has.
    #[test]
    fn a_capacity_refusal_names_both_sizes() {
        let refused = ProverError::Capacity {
            required: 40 * GIB,
            available: 28 * GIB,
        };
        assert_eq!(
            refused.to_string(),
            "the job needs 42949672960 bytes (40.00 GiB) at one shard in flight and the worker \
             has 30064771072 (28.00 GiB): it runs only on a larger worker"
        );
    }

    /// The reference profile's config, its families registered without a
    /// key, and its shard counts in config order.
    fn reference_config() -> (VmConfig, Vec<FamilyRegistration>, Vec<u32>) {
        let profile = verifier_core::Profile::reference();
        let mut families: Vec<(u32, u32)> =
            profile.families.iter().map(|&(f, h, _)| (f, h)).collect();
        families.sort_unstable();
        let config = VmConfig {
            families,
            bytecode_size_words: 0,
        };
        let registered = register(&config).expect("every family registers");
        let count = |f: FamilyId| {
            let at = profile.families.iter().find(|p| p.0 == f);
            at.map_or(0, |p| p.2)
        };
        let counts = config.families.iter().map(|&(f, _)| count(f)).collect();
        (config, registered, counts)
    }

    /// **Pass 1's rows and records are the page's** (`docs/spec/streaming.md`
    /// §1): 241 bytes a row of an execution family's buffer; a decoded row of
    /// 312 bytes and a vector of 24 a row of 40-byte `Option<MemoryEvent>`s,
    /// so 512 bytes of records a row at a frame of four queries and 592 at
    /// six; a `POSEIDON2_ROUNDS` entry of 32 words, 908 bytes.
    #[test]
    fn pass_1s_rows_and_records_are_the_pages() {
        assert_eq!(FAMILY_ROW_BYTES, 241);
        assert_eq!(fill::DECODED_BYTES, 312);
        assert_eq!(std::mem::size_of::<Option<trace::MemoryEvent>>(), 40);
        assert_eq!(std::mem::size_of::<Vec<Option<trace::MemoryEvent>>>(), 24);
        assert_eq!(record_bytes(family::ADD_SUB_LUI_AUIPC), 512);
        assert_eq!(record_bytes(family::MEM_WORD), 592);
        let rounds = family::POSEIDON2_ROUNDS;
        let words = program::delegation_frame_words(rounds).expect("a delegation family");
        assert_eq!(entry_bytes(words, program::delegation_carry(rounds)), 908);
    }

    /// **A pass-2 shard is the most of its three stages**
    /// (`docs/spec/streaming.md` §1). For every family of the reference
    /// config, `shard_bytes` is the largest of the shard's fill, its
    /// commitments and its GKR pass, each recomputed here; every base column
    /// is committed; and above `2^12` rows the GKR pass is the largest, its
    /// fill's rows, gone once the fill has read them, in none of it, and its
    /// held bound, the columns and both openers, within it once, so a shard
    /// holds its GKR pass's layers past its reservation. The reference
    /// statement's window at 1, 2 and 8 in flight, and beside a held cap at 8,
    /// are the page's.
    #[test]
    fn a_pass_2_shard_is_the_most_of_its_three_stages() {
        let (config, registered, counts) = reference_config();
        for f in &registered {
            let a = &f.circuit.artifact;
            let name = program::family_name(f.family);
            let rows = 1u64 << a.trace_vars;
            let cells = |k: usize| u64::from(a.layer_width(k)) << a.layer_vars(k);
            let inner: u64 = (1..=a.depth()).map(cells).sum();
            let widest = (1..=a.depth()).map(cells).max().unwrap_or(0);
            let layers = 16 * (inner + widest + rows);
            let root = opening_shape(a).root().expect("a root level");
            let groups = committed_groups(a);
            let columns = 8 * groups.iter().sum::<usize>() as u64 * rows;
            assert_eq!(
                8 * cells(0),
                columns,
                "{name}: every base column is committed"
            );
            let openers: u64 = groups[..2]
                .iter()
                .filter(|&&c| c > 0)
                .map(|&c| pcs::commit::opener_bytes(&root, c as u64 * rows))
                .sum();
            let memory = groups[0] as u64 * rows;
            assert_eq!(
                f.pass1_shard_bytes(),
                f.fill_bytes() + commit_bytes(&root, memory),
                "{name}: pass 1 is the fill and the M commitment"
            );
            let commit = columns + pcs::commit::views_bytes(&root) + openers;
            let gkr = columns + openers + layers;
            assert_eq!(
                f.shard_bytes(),
                f.fill_bytes().max(commit).max(gkr),
                "{name}"
            );
            assert_eq!(f.held_bytes(), columns + openers, "{name}");
            if a.trace_vars > 12 {
                assert_eq!(f.shard_bytes(), gkr, "{name}: the GKR pass is the most");
                assert_eq!(f.shard_bytes() - f.held_bytes(), layers, "{name}");
            }
        }
        let gib = |b: u64| format!("{:.2}", b as f64 / GIB as f64);
        let window = |k| gib(window_bytes_of(&registered, &config, &counts, k));
        assert_eq!(
            [window(1), window(2), window(8)],
            ["15.57", "22.78", "49.48"]
        );
        let beside = window_beside_held_of(&registered, &config, &counts, 8);
        assert_eq!(gib(beside), "42.38");
    }

    /// **Pass 1 holds less than pass 2** (`docs/spec/streaming.md` §1). Over
    /// the reference profile's config every family's pass-1 shard is at most
    /// its `shard_bytes` but the two public windows', of `2^12` rows, whose
    /// `M` commitment's fixed tables are more than `shard_bytes` counts, no
    /// commitment at all: without it, each is within. And the reference
    /// statement's pass-1 window is within its window at every count in
    /// flight up to its 43 shards. The page's figures are printed.
    #[test]
    fn pass_1_holds_less_than_pass_2() {
        let (config, registered, counts) = reference_config();
        let mut figures: Vec<(u64, u64, FamilyId)> = Vec::new();
        for f in &registered {
            let (pass1, pass2) = (f.pass1_shard_bytes(), f.shard_bytes());
            let a = &f.circuit.artifact;
            let memory = (committed_groups(a)[0] as u64) << a.trace_vars;
            let root = opening_shape(a)
                .root()
                .expect("a registered shape's root level");
            let commit = commit_bytes(&root, memory);
            let name = program::family_name(f.family);
            match f.family {
                family::PUBLIC_INPUT | family::PUBLIC_OUTPUT => assert!(
                    pass1 > pass2 && pass1 - commit <= pass2,
                    "{name}: pass 1 {pass1}, its commitment {commit}, pass 2 {pass2}"
                ),
                _ => assert!(pass1 <= pass2, "{name}: pass 1 {pass1}, pass 2 {pass2}"),
            }
            figures.push((pass1, pass2, f.family));
        }
        let mib = |b: u64| b as f64 / (1u64 << 20) as f64;
        figures.sort_unstable_by(|a, b| b.cmp(a));
        for (pass1, pass2, f) in figures.iter().take(6) {
            println!(
                "{:<18} pass 1 {:>8.1} MiB, shard_bytes {:>8.1} MiB",
                program::family_name(*f),
                mib(*pass1),
                mib(*pass2)
            );
        }
        let shards = counts.iter().map(|c| *c as usize).sum::<usize>();
        assert_eq!(shards, 43, "the reference statement");
        for k in 1..=shards {
            let pass1 = pass1_window_bytes_of(&registered, &config, &counts, k);
            let pass2 = window_bytes_of(&registered, &config, &counts, k);
            assert!(
                pass1 <= pass2,
                "{k} in flight: pass 1 {pass1}, pass 2 {pass2}"
            );
            if [1, 2, 8].contains(&k) {
                println!(
                    "{k} in flight: pass 1's window {:.2} GiB, pass 2's {:.2} GiB",
                    pass1 as f64 / GIB as f64,
                    pass2 as f64 / GIB as f64
                );
            }
        }
    }
}
