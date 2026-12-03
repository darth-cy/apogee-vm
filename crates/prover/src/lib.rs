//! The prover: a program's verifying key, the statement an execution proves,
//! the global commit phase, and each shard's proof. `docs/spec/proof.md`
//! specifies what it proves, and `docs/spec/streaming.md` how a block is proved.
//!
//! ```text
//! ProverSetup::new        register every family of the program's VmConfig, build its key
//! prove_block_streaming   one execution as a block, in two passes: how every block is proved
//! prove_block_streaming_events  the same under the caller's cut, made after pass 1, each batch handed over as it opens
//! prove_block_streaming_planned the same under the caller's plan for pass 2, its cut, its shards in flight and its held cap
//! pass1_window_bytes      what pass 1 holds at once, beside window_bytes, pass 2's
//! held_floor              the least held cap pass 2 keeps, from pass 1's fill order and the batches
//! statement_inputs        an archive's shard counts, windows and boundary
//! global_commit_phase     run the global transcript over the statement, at a layer
//! prove_shard             one shard: lookup challenges, GKR, the shard digest
//! machine_cut             the cut this machine's memory and cores allow a statement
//! statement_batches       the statement's shards cut into opening batches, in order
//! open_batch              one opening batch: every claim of its shards, in one proof
//! public_inputs           the statement, its roots read from the shards' proofs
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
use field::{Fp, Fp2};
use gkr::{forward, prove, BaseLayer};
use loader::ProgramImage;
use pcs::commit::{Chain, Slice};
use pcs::params::{Level, D_C, D_F1, D_F2, Q_BITS};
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
    opening_shape, shard_challenges, shard_transcript, statement_shards, window_height, BatchShape,
    BoundaryFinals, FamilyCircuit, GkrProof, Kind, OpeningBatch, PublicInputs, ShardProof,
    VerifyingKey, VmConfig, MAX_BATCH_SHARDS, TRIVIAL_TS_WINDOW,
};

pub use fill::{family_fill, Fill, ShardRows, ShardSource};
pub use phases::{advance, finish, prove_block, Resume};
pub use streaming::{
    prove_block_streaming, prove_block_streaming_batched, prove_block_streaming_events,
    prove_block_streaming_planned, witness_block_streaming, BatchReady, Pass1, Pass2, ShardWitness,
    StreamingReport, WitnessError, WitnessedBlock, DEFAULT_MAX_IN_FLIGHT,
};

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
    /// resume at another layer, under another key or under another cut than
    /// it was begun with (`docs/spec/streaming.md` §6).
    Archive(String),
    /// A cut no batch is opened under (`docs/spec/streaming.md` §2):
    /// [`BATCH_CUT_VAR`] that names no cut, which the string names, or a
    /// caller's cut that [`BatchCut::check`] refuses, a menu shape of no
    /// position or of more than [`MAX_BATCH_SHARDS`] among them. Refused
    /// before any work, or, for the cut a plan for pass 2 returns, before
    /// any shard is proved.
    Cut(String),
    /// [`OPEN_DELAY_VAR`] that names no delay, which the string names: a
    /// measurement switch's value, refused before any work, as
    /// [`BATCH_CUT_VAR`]'s is (`docs/spec/streaming.md` §2).
    OpenDelay(String),
    /// The layer the caller asked to prove at is above
    /// `constants::MAX_LAYER`, 256: no verifier accepts a proof made at it
    /// (`docs/spec/proof.md` §2, §6 step 1), so the prover refuses before any
    /// work.
    Layer { layer: u32 },
    /// The cut carries a menu of batch shapes and none of those within its
    /// `per` and `budget` embeds the shard at statement position `position`,
    /// of kind `kind`, where a batch starts (`docs/spec/streaming.md` §2):
    /// this machine cannot prove the block for that menu. Refused after pass
    /// 1, before any shard is proved.
    Menu { position: u32, kind: Kind },
    /// The statement has more than `verifier_core::MAX_STATEMENT_ROWS`,
    /// `2^32`, rows (`docs/spec/proof.md` §1.1): no verifier accepts it, so
    /// the prover refuses it as soon as its counts exist, before committing
    /// anything more (`docs/spec/streaming.md` §2).
    Rows { rows: u64 },
    /// The job does not fit its worker even idle at its least concurrency,
    /// one shard in flight: it needs `required` bytes there, and the worker
    /// has `available`, its usable memory ([`usable_memory`]). Not an
    /// unsupported workload, which is a plan no route or shape forms
    /// ([`ProverError::Menu`]): a worker too small, and the caller may retry
    /// on a larger one (`docs/spec/streaming.md` §1). The prover makes none
    /// itself; a plan for pass 2 returns it
    /// ([`prove_block_streaming_planned`]), which refuses the block there,
    /// after pass 1 and before any shard is proved.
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
            ProverError::Cut(e) => write!(f, "the batch cut: {e}"),
            ProverError::OpenDelay(e) => write!(f, "the opening delay: {e}"),
            ProverError::Layer { layer } => write!(
                f,
                "the layer {layer} is above {}: no proof is made at it",
                constants::MAX_LAYER
            ),
            ProverError::Menu { position, kind } => write!(
                f,
                "no batch shape of the cut's menu within its per and budget embeds the shard at \
                 statement position {position}, of kind {kind:?}: this machine cannot prove the \
                 block for that menu"
            ),
            ProverError::Rows { rows } => write!(
                f,
                "the statement has {rows} rows, more than 2^32: no verifier accepts it"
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

    /// The shape of each shard of a statement of shard counts `counts`, in
    /// statement order (`docs/spec/pcs.md` §5): its family's circuit's height
    /// and nonempty column groups.
    pub fn statement_shapes(&self, counts: &[u32]) -> Vec<Shape> {
        let shapes: Vec<Shape> = self
            .families
            .iter()
            .map(|f| opening_shape(&f.circuit.artifact))
            .collect();
        statement_shards(&self.vk.config, counts)
            .iter()
            .map(|&(family, _)| shapes[self.position(family)].clone())
            .collect()
    }

    /// The kind of each shard of a statement of shard counts `counts`, in
    /// statement order (`docs/spec/proof.md` §5.3): its family's circuit's
    /// height and `M`, `W` and `S` column counts. What [`opening_batches`]
    /// cuts, and, at a profile's counts, the profile's shape.
    pub fn statement_kinds(&self, counts: &[u32]) -> Vec<Kind> {
        let kinds: Vec<Kind> = self
            .families
            .iter()
            .map(|f| Kind::of(&f.circuit.artifact))
            .collect();
        statement_shards(&self.vk.config, counts)
            .iter()
            .map(|&(family, _)| kinds[self.position(family)])
            .collect()
    }

    /// A shard of `family`'s kind.
    fn kind(&self, family: FamilyId) -> Kind {
        Kind::of(&self.registration(family).circuit.artifact)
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
/// streams and result, the boundary, and every statement shard's memory
/// commitment.
#[derive(Clone, Debug)]
pub struct StatementInputs {
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub exit_status: u32,
    pub shard_counts: Vec<u32>,
    pub windows: Vec<u32>,
    pub boundary: BoundaryFinals,
    /// Per statement shard, in statement order.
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

/// The statement an archived execution proves: its streams, its exit status
/// (`x10`'s final value), its shard counts and window list, and its boundary.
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
        verifier_core::statement_shards(config, &counts).len(),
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
    // Every statement shard's `M` columns, filled and committed, each in its
    // own rayon task.
    let shards = statement_shards(config, &counts);
    let memory_commitments = shards
        .par_iter()
        .map(|&(family, index)| {
            let source = shard_source(setup, archive, family, index, &windows)?;
            memory_commitment(setup, family, &source)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let io = archive.io_streams();
    Ok(StatementInputs {
        input: io.input.clone(),
        output: io.output.clone(),
        exit_status: status,
        shard_counts: counts,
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
        windows: inputs.windows.clone(),
        boundary: inputs.boundary,
        memory_commitments: inputs.memory_commitments.clone(),
        memory_roots: Vec::new(),
    };
    global_commit_of(vk, statement, layer)
}

/// The global transcript, `docs/spec/proof.md` §2, over a statement with no
/// roots yet, at `layer`: the archived path's and the streaming prover's one
/// way into it.
pub(crate) fn global_commit_of(
    vk: &VerifyingKey,
    statement: PublicInputs,
    layer: u32,
) -> GlobalCommitState {
    let global = global_commit(vk, &statement, layer);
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

/// The statement complete: the global state's, with every shard's two memory
/// roots read from its proof. `proofs` is one per statement shard, in
/// statement order.
pub fn public_inputs(global: &GlobalCommitState, proofs: &[ShardProof]) -> PublicInputs {
    let mut statement = global.statement.clone();
    statement.memory_roots = proofs
        .iter()
        .map(|p| {
            [
                p.outputs[constants::memory::READ_ROOT],
                p.outputs[constants::memory::WRITE_ROOT],
            ]
        })
        .collect();
    statement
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
        let counts = &self.global.statement.shard_counts;
        verifier_core::statement_shards(&self.setup.vk.config, counts)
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
            verifier_core::statement_shards(
                &self.setup.vk.config,
                &self.global.statement.shard_counts
            )
            .len(),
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

/// The entries of a batch's root successor class [`BatchCut::DEFAULT`]
/// admits, `2^30`: the budget of a machine whose memory cannot be read, and of
/// the tests that want one cut everywhere (`docs/spec/streaming.md` §2).
///
/// The root successor — the witness a batch's root fold commits, level 1's
/// input, its class's `2^μ` entries padding included ([`root_successor`]) —
/// and the tables the opening builds over it are most of the opening's
/// working memory ([`opening_bytes_of`]): 15.09 GiB for the reference
/// block's, of class `2^30`, whose layout fills about half of it. A batch of
/// [`MAX_BATCH_SHARDS`] shards plans at every menu shape, and 256
/// `POSEIDON2` shards at `2^22` are of a class of at least `2^35` and an
/// opening of 847 GiB, which a machine's own cut admits only where it holds them
/// ([`BatchCut::for_machine`]); the reference block's 43 shards are of a
/// class of at most `2^30` and stay one batch. The verifier never sees the
/// budget: it checks the ceiling alone (`docs/spec/proof.md` §5.1).
pub const DEFAULT_BATCH_BUDGET: usize = 1 << 30;

/// The environment variable that overrides the cut a proof derives from its
/// machine (`docs/spec/streaming.md` §2): `per=<shards>` and
/// `budget=<entries>`, separated by a comma, either alone, each replacing
/// what it names ([`BatchCut::overridden`]).
pub const BATCH_CUT_VAR: &str = "APOGEE_BATCH_CUT";

/// [`BatchCut::for_machine`]'s shards a core: a batch that closes only at
/// exit is opened after the last shard, on every core, at about 9 CPU-s a
/// `2^20` execution shard (0.36 CPU-µs a root-successor entry, stage A), so
/// a `per` that follows the cores holds that tail to about one wall clock on
/// any machine.
const CUT_SHARDS_PER_CORE: u32 = 4;

/// The least `per` [`BatchCut::for_machine`] gives: 64, the ceiling until
/// 2026-11-30, so no machine cuts finer than every machine did.
const CUT_PER_FLOOR: u32 = 64;

/// The least budget [`BatchCut::for_machine`] gives, `2^26` entries, an
/// opening of about 1 GiB: a few shards a batch, on a machine whose
/// in-flight window leaves nothing.
const CUT_BUDGET_FLOOR: usize = 1 << 26;

/// The bytes an entry of a batch's root successor class the machine's cut
/// budgets for it while it is held and opened: the running opening, about
/// 14 at the reference block's class ([`opening_bytes_of`], 15.09 GiB at
/// `2^30`) and about 27 where a batch's layout fills its class; and the held
/// shards' columns and openers, about 7.5 bytes an entry of a batch's
/// successor before alignment (1.99 GB held for 2.84·10^8 entries, 3.36 GB
/// for 4.40·10^8), for the batch being opened and the one filling behind it.
/// A budget over classes alone: what one batch's opening holds is its
/// model's.
const CUT_BYTES_PER_ENTRY: u64 = 32;

const _: () = assert!(CUT_PER_FLOOR <= MAX_BATCH_SHARDS);

/// What a worker of `memory` bytes gives its jobs: all but an eighth, which
/// is left to the system, the executor's tables and the allocator
/// (`docs/spec/streaming.md` §2). The share [`BatchCut::for_machine`] cuts
/// within, and a scheduler's budget.
pub fn usable_memory(memory: u64) -> u64 {
    memory - memory / 8
}

/// How the prover cuts a statement's shards into opening batches
/// ([`opening_batches`]). Prover policy, not protocol: the verifier reads the
/// cut from the block and holds it only to a partition of batches of at most
/// [`MAX_BATCH_SHARDS`] shards (`docs/spec/proof.md` §5.1), each embedded in
/// the shape it names if it names one (§5.3), so any cut makes a block it
/// accepts. A proof takes its machine's ([`ProverSetup::machine_cut`]), so
/// the partition depends on the machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchCut {
    /// The most shards a batch holds, 1 to [`MAX_BATCH_SHARDS`]. A smaller one
    /// than the machine's cuts a small statement into several batches, which
    /// is what the tests ask it for.
    pub per: u32,
    /// The most entries a batch's root successor class may hold: the `2^μ`
    /// the prover allocates for it ([`root_successor`]). Under a menu, a
    /// shape's class, every position's.
    pub budget: usize,
    /// The batch shapes a block bound for recursion is cut by, in order
    /// (`docs/spec/streaming.md` §2, "The cut for recursion"): each batch is
    /// opened under one, padded where the shape has positions its shards do
    /// not fill. `None` opens every batch under no shape; a menu of no shape
    /// admits no statement but one of no shard.
    pub menu: Option<Vec<Vec<Kind>>>,
}

impl BatchCut {
    /// The cut of a machine whose memory cannot be read, and of the tests that
    /// want one cut everywhere: the ceiling and [`DEFAULT_BATCH_BUDGET`].
    pub const DEFAULT: BatchCut = BatchCut {
        per: MAX_BATCH_SHARDS,
        budget: DEFAULT_BATCH_BUDGET,
        menu: None,
    };

    /// The ceiling and no budget, under no menu, so a statement of at most
    /// [`MAX_BATCH_SHARDS`] shards that the planner plans is one batch, its
    /// leading window shards not split off ([`opening_batches`]).
    /// [`BatchCut::for_node`] is it under a node's shape.
    pub const WHOLE: BatchCut = BatchCut {
        per: MAX_BATCH_SHARDS,
        budget: usize::MAX,
        menu: None,
    };

    /// The cut of a block bound for recursion (`docs/spec/orchestration.md`
    /// §4, `docs/spec/streaming.md` §2): `machine`, the machine's cut, under
    /// the menu `shapes`, the shapes of the profiles of the block's config
    /// (`verifier_core::Profile::shape`), each once, by ascending root class
    /// and otherwise in the order given. Each batch is then a run of at most
    /// `machine.per` shards a shape embeds, the shape's class within
    /// `machine.budget`, opened under it; its leaf is of the class whose menu
    /// holds that shape. A shape the planner does not plan is last, and no
    /// batch is cut by it.
    ///
    /// `machine` is [`ProverSetup::machine_cut`] of the statement, or, before
    /// pass 1 has fixed it, [`BatchCut::for_machine`] over a window that
    /// bounds the statement's ([`ProverSetup::window_bytes`]); its menu, if it
    /// has one, is replaced. No shape fits a block of a config no profile
    /// names: under `shapes` empty, a block of a shard is refused,
    /// [`ProverError::Menu`].
    pub fn for_leaf(shapes: Vec<Vec<Kind>>, machine: BatchCut) -> BatchCut {
        let mut menu: Vec<Vec<Kind>> = Vec::with_capacity(shapes.len());
        for shape in shapes {
            if !menu.contains(&shape) {
                menu.push(shape);
            }
        }
        menu.sort_by_cached_key(|shape| root_successor(shape).unwrap_or(usize::MAX));
        BatchCut {
            menu: Some(menu),
            ..machine
        }
    }

    /// A recursion node's own cut (`docs/spec/orchestration.md` §1.1):
    /// [`BatchCut::WHOLE`] under the menu `[shape]`, the node's class's shape
    /// `𝔫(c)`. Its statement is that shape exactly, so it is one batch, every
    /// position marked, its leading window shards not split off: a parent
    /// verifies a child as one batch. A machine that cannot hold that batch's
    /// opening does not prove the class.
    pub fn for_node(shape: Vec<Kind>) -> BatchCut {
        BatchCut {
            menu: Some(vec![shape]),
            ..BatchCut::WHOLE
        }
    }

    /// The cut of a machine of `memory` bytes and `cores` cores, proving a
    /// statement whose in-flight window takes `window` bytes
    /// ([`ProverSetup::window_bytes`]): `docs/spec/streaming.md` §2's formula,
    /// a pure function of the three.
    ///
    /// ```text
    /// per    = clamp(4·cores, 64, MAX_BATCH_SHARDS)
    /// budget = max(2^26, ⌊(memory − ⌊memory/8⌋ − window) / 32⌋)   entries
    /// ```
    ///
    /// An eighth of the memory is left to the system, the executor's tables
    /// and the allocator ([`usable_memory`]), the window's subtraction
    /// stopping at 0. What the window leaves is shared by one running
    /// opening and the held shards' columns and openers, 32 bytes an entry of
    /// a batch's root successor class between them ([`CUT_BYTES_PER_ENTRY`]).
    /// `per` follows the cores, four shards a core, so that a batch opened at
    /// exit takes about one wall clock on any machine, and never falls below
    /// 64.
    pub fn for_machine(memory: u64, cores: usize, window: u64) -> BatchCut {
        let free = usable_memory(memory).saturating_sub(window);
        let budget = usize::try_from(free / CUT_BYTES_PER_ENTRY)
            .unwrap_or(usize::MAX)
            .max(CUT_BUDGET_FLOOR);
        let per = u32::try_from(cores)
            .unwrap_or(u32::MAX)
            .saturating_mul(CUT_SHARDS_PER_CORE)
            .clamp(CUT_PER_FLOOR, MAX_BATCH_SHARDS);
        BatchCut {
            per,
            budget,
            menu: None,
        }
    }

    /// The largest in-flight window at which [`BatchCut::for_machine`] of
    /// `memory` gives a budget of at least `entries`: `None` where no window
    /// does, `u64::MAX` where the floor does at any window. A smaller window
    /// leaves a larger budget, so a statement whose window is known only by
    /// a bound may be cut under a larger class than the bound admits, up to
    /// the largest class whose window here is within it: what a scheduler
    /// reserves for before pass 1 (`docs/spec/orchestration.md` §4).
    pub fn max_window(memory: u64, entries: usize) -> Option<u64> {
        if entries <= CUT_BUDGET_FLOOR {
            return Some(u64::MAX);
        }
        let usable = usable_memory(memory);
        let opening = u64::try_from(entries)
            .ok()?
            .checked_mul(CUT_BYTES_PER_ENTRY)?;
        usable.checked_sub(opening)
    }

    /// This cut with what `spec` names replaced: `per=<shards>`, 1 to
    /// [`MAX_BATCH_SHARDS`], and `budget=<entries>`, separated by a comma,
    /// either alone, digits optionally grouped by `_`. [`BATCH_CUT_VAR`]'s
    /// form; anything else is refused, naming what does not parse. The menu,
    /// if the cut has one, is kept.
    pub fn overridden(self, spec: &str) -> Result<BatchCut, String> {
        let mut cut = self;
        if spec.trim().is_empty() {
            return Err("it names neither per= nor budget=".into());
        }
        for part in spec.split(',') {
            let (key, value) = part
                .split_once('=')
                .ok_or_else(|| format!("{:?} is not key=value", part.trim()))?;
            let digits: String = value.trim().chars().filter(|&c| c != '_').collect();
            match key.trim() {
                "per" => {
                    cut.per = digits
                        .parse()
                        .ok()
                        .filter(|per| (1..=MAX_BATCH_SHARDS).contains(per))
                        .ok_or_else(|| {
                            format!("per={} is not 1 to {MAX_BATCH_SHARDS}", value.trim())
                        })?;
                }
                "budget" => {
                    cut.budget = digits.parse().map_err(|_| {
                        format!("budget={} is not a count of entries", value.trim())
                    })?;
                }
                other => return Err(format!("{other:?} is neither per nor budget")),
            }
        }
        Ok(cut)
    }

    /// Whether a batch can be opened under it and its record read back
    /// (`docs/spec/streaming.md` §2, §6): `per` from 1 to
    /// [`MAX_BATCH_SHARDS`], and under a menu every shape of 1 to
    /// [`MAX_BATCH_SHARDS`] positions, each kind bounded ([`Kind::bounded`]),
    /// what a batch shape is held to (`docs/spec/proof.md` §5.3).
    ///
    /// The whole menu is held to it, a shape the planner passes over too:
    /// an archive's `PostOpening` records every shape, and its reader takes
    /// back only what this admits, so a cut that failed it would make an
    /// archive its own retry refuses. Every entry point that takes a
    /// caller's cut refuses one that fails it, [`ProverError::Cut`], before
    /// any work; a machine's cut, overridden or not, passes it.
    pub fn check(&self) -> Result<(), &'static str> {
        if !(1..=MAX_BATCH_SHARDS).contains(&self.per) {
            return Err("a cut's per is not 1 to MAX_BATCH_SHARDS");
        }
        for shape in self.menu.iter().flatten() {
            if shape.is_empty() {
                return Err("a cut's shape has no position");
            }
            if shape.len() > MAX_BATCH_SHARDS as usize {
                return Err("a cut's shape has more than MAX_BATCH_SHARDS positions");
            }
            for kind in shape {
                kind.bounded()?;
            }
        }
        Ok(())
    }
}

/// `cut`, if a batch can be opened under it ([`BatchCut::check`]), or its
/// refusal, [`ProverError::Cut`]. Every entry point that takes a caller's cut
/// checks it before any work, as it checks the layer.
pub(crate) fn check_cut(cut: &BatchCut) -> Result<(), ProverError> {
    cut.check().map_err(|e| ProverError::Cut(e.into()))
}

impl Default for BatchCut {
    fn default() -> BatchCut {
        BatchCut::DEFAULT
    }
}

/// [`BATCH_CUT_VAR`], read and checked: `None` where it is unset. One that
/// does not parse is [`ProverError::Cut`], which the streaming prover returns
/// before any work.
pub(crate) fn cut_override() -> Result<Option<String>, ProverError> {
    match std::env::var(BATCH_CUT_VAR) {
        Ok(spec) => {
            BatchCut::DEFAULT
                .overridden(&spec)
                .map_err(override_error)?;
            Ok(Some(spec))
        }
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(std::env::VarError::NotUnicode(_)) => Err(override_error("it is not unicode".into())),
    }
}

/// [`BATCH_CUT_VAR`]'s refusal `e`, naming the variable.
fn override_error(e: String) -> ProverError {
    ProverError::Cut(format!("{BATCH_CUT_VAR}: {e}"))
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
/// grouped by `_` as [`BATCH_CUT_VAR`]'s are. Anything else is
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

/// A cut as a proof derived it, with what it was derived from, for the log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DerivedCut {
    pub(crate) cut: BatchCut,
    /// The machine's memory, `None` where it does not read and the cut is
    /// [`BatchCut::DEFAULT`]'s.
    pub(crate) memory: Option<u64>,
    pub(crate) cores: usize,
    pub(crate) window: u64,
    /// Whether [`BATCH_CUT_VAR`] replaced any of it.
    pub(crate) overridden: bool,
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
    let shards = statement_shards(config, counts)
        .iter()
        .map(|&(family, _)| {
            cost(
                families
                    .iter()
                    .find(|f| f.family == family)
                    .unwrap_or_else(|| panic!("family {family} is not registered for this config")),
            )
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

/// Each position of a statement of `config` and shard counts `counts`, in
/// statement order, at its family's [`FamilyRegistration::held_bytes`], its
/// families registered as `families`: what pass 2 reserves for it under a
/// held cap (`docs/spec/streaming.md` §2, "The held cap").
pub(crate) fn held_bounds(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
) -> Vec<u64> {
    let bound: Vec<(FamilyId, u64)> = families
        .iter()
        .map(|f| (f.family, f.held_bytes()))
        .collect();
    statement_shards(config, counts)
        .iter()
        .map(|&(family, _)| {
            bound
                .iter()
                .find(|(f, _)| *f == family)
                .unwrap_or_else(|| panic!("family {family} is not registered for this config"))
                .1
        })
        .collect()
}

/// The **floor** of pass 2's held cap (`docs/spec/streaming.md` §2, "The
/// floor"), of a statement of `config` and shard counts `counts`, its
/// families registered as `families` ([`register`]), its positions claimed in
/// `order` ([`Pass1::order`]) and opened in the batches `batches`, their
/// ranges in batch order.
///
/// With `behind` 0 it is the floor: the most pass 2 reserves as it claims a
/// shard, each shard at its family's [`FamilyRegistration::held_bytes`] from
/// its claim to the end of its batch's opening, if every shard is proved as
/// it is claimed and every batch opened as its last shard is. Under a cap at
/// least this the reservations, and so what pass 2 holds for the openings,
/// never pass the cap, and no claim waits forever; at one shard in flight
/// they reach it, so no smaller cap is kept. It does not depend on
/// `max_in_flight`, nor on the order shards finish in.
///
/// With `behind` `b`, the same with the last `b` batches to close held
/// beside the claims, as if their openings had not ended: a cap at which the
/// claims go on while `b` batches are opened, at least the floor.
///
/// Known once pass 1 has fixed the statement and the plan its batches;
/// [`ProverSetup::held_floor`] over a setup's own; it needs no key. `order`
/// must name every position once and `batches` partition them: either a
/// caller's bug, and a panic.
pub fn held_floor_of(
    families: &[FamilyRegistration],
    config: &VmConfig,
    counts: &[u32],
    order: &[u32],
    batches: &[[u32; 2]],
    behind: usize,
) -> u64 {
    floor_of(
        &held_bounds(families, config, counts),
        order,
        batches,
        behind,
    )
}

/// [`held_floor_of`] over positions of `held` bytes each: for each claim in
/// `order`, what the claims before it reserve in batches not yet wholly
/// claimed, the `behind` batches last wholly claimed, and its own.
fn floor_of(held: &[u64], order: &[u32], batches: &[[u32; 2]], behind: usize) -> u64 {
    let n = held.len();
    let mut batch_of = vec![0; n];
    let mut next = 0;
    for (b, &[start, end]) in batches.iter().enumerate() {
        assert!(
            start == next && start < end && end as usize <= n,
            "held_floor_of: the batches do not partition the statement at [{start}, {end})"
        );
        batch_of[start as usize..end as usize].fill(b);
        next = end;
    }
    assert_eq!(
        next as usize, n,
        "held_floor_of: the batches do not end at the statement's last position"
    );
    assert_eq!(
        order.len(),
        n,
        "held_floor_of: the order does not name every position once"
    );
    let whole: Vec<u64> = batches
        .iter()
        .map(|&[start, end]| held[start as usize..end as usize].iter().sum())
        .collect();
    let mut unclaimed: Vec<u32> = batches.iter().map(|[start, end]| end - start).collect();
    let mut claimed = vec![false; n];
    // Reserved in batches with a position still to claim; the last
    // `behind` batches wholly claimed.
    let mut open = 0u64;
    let mut closed: std::collections::VecDeque<u64> = std::collections::VecDeque::new();
    let mut floor = 0u64;
    for &at in order {
        let at = at as usize;
        assert!(
            at < n && !claimed[at],
            "held_floor_of: the order does not name position {at} once"
        );
        claimed[at] = true;
        floor = floor.max(open + held[at] + closed.iter().sum::<u64>());
        open += held[at];
        let b = batch_of[at];
        unclaimed[b] -= 1;
        if unclaimed[b] == 0 {
            open -= whole[b];
            closed.push_back(whole[b]);
            if closed.len() > behind {
                closed.pop_front();
            }
        }
    }
    floor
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

    /// The floor of pass 2's held cap for the statement pass 1 fixed,
    /// `pass1`, opened in the batches `batches`, their ranges in batch order,
    /// `behind` batches held beside the claims ([`held_floor_of`]).
    pub fn held_floor(&self, pass1: &Pass1, batches: &[[u32; 2]], behind: usize) -> u64 {
        held_floor_of(
            &self.families,
            &self.vk.config,
            &pass1.counts,
            &pass1.order,
            batches,
            behind,
        )
    }

    /// The in-flight window of a statement of shard counts `counts` at
    /// `max_in_flight` ([`window_bytes_of`]): its `max_in_flight` costliest
    /// shards' [`ProverSetup::shard_bytes`], the most the workers can hold
    /// at once.
    pub fn window_bytes(&self, counts: &[u32], max_in_flight: usize) -> u64 {
        window_bytes_of(&self.families, &self.vk.config, counts, max_in_flight)
    }

    /// The cut a proof of the statement of shard counts `counts` takes on
    /// this machine at `max_in_flight` (`docs/spec/streaming.md` §2):
    /// [`BatchCut::for_machine`] over [`machine_memory`], [`machine_cores`]
    /// and [`ProverSetup::window_bytes`], or [`BatchCut::DEFAULT`] where the
    /// memory does not read, and [`BATCH_CUT_VAR`] over either. What the
    /// streaming prover takes after pass 1, and what an archived proof takes
    /// to be its block on this machine.
    pub fn machine_cut(
        &self,
        counts: &[u32],
        max_in_flight: usize,
    ) -> Result<BatchCut, ProverError> {
        self.derive_cut(counts, max_in_flight).map(|d| d.cut)
    }

    /// [`ProverSetup::machine_cut`], with what it was derived from.
    pub(crate) fn derive_cut(
        &self,
        counts: &[u32],
        max_in_flight: usize,
    ) -> Result<DerivedCut, ProverError> {
        let memory = machine_memory();
        let cores = machine_cores();
        let window = self.window_bytes(counts, max_in_flight);
        let machine = memory.map_or(BatchCut::DEFAULT, |memory| {
            BatchCut::for_machine(memory, cores, window)
        });
        let spec = cut_override()?;
        let cut = match &spec {
            Some(spec) => machine.overridden(spec).map_err(override_error)?,
            None => machine,
        };
        Ok(DerivedCut {
            cut,
            memory,
            cores,
            window,
            overridden: spec.is_some(),
        })
    }

    /// The opening batches of a statement of shard counts `counts` under
    /// `cut` (`docs/spec/streaming.md` §2): [`opening_batches`] over its
    /// kinds ([`ProverSetup::statement_kinds`]), its leading window shards
    /// `INIT_TEARDOWN`'s and `ZERO_WINDOWS`'. How every proving path cuts a
    /// statement, after pass 1 and before any shard is proved; under a menu
    /// no shape fits, [`ProverError::Menu`].
    pub fn statement_batches(
        &self,
        counts: &[u32],
        cut: &BatchCut,
    ) -> Result<Vec<PlannedBatch>, ProverError> {
        let lead = statement_shards(&self.vk.config, counts)
            .iter()
            .take_while(|&&(f, _)| f == family::INIT_TEARDOWN || f == family::ZERO_WINDOWS)
            .count();
        opening_batches(&self.statement_kinds(counts), lead, cut)
    }
}

/// One opening batch as a cut plans it (`docs/spec/streaming.md` §2): its
/// statement positions `[a, b)`, and under a menu the shape it is opened
/// under with its mask, the leftmost embedding of its shards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlannedBatch {
    pub range: [u32; 2],
    pub shape: Option<BatchShape>,
}

impl PlannedBatch {
    /// The batches' ranges, in order.
    pub fn ranges(batches: &[PlannedBatch]) -> Vec<[u32; 2]> {
        batches.iter().map(|b| b.range).collect()
    }
}

/// The opening batches of a statement whose shards, in statement order, are
/// of `kinds`, its first `lead` shards its **leading window shards**
/// (`docs/spec/streaming.md` §2, `docs/spec/proof.md` §5.1). A cut with a
/// menu cuts by it ([`menu_batches`]), and refuses a statement no shape fits;
/// any other cuts as follows, every batch under no shape.
///
/// A statement of at most `cut.per` shards whose [`root_successor`], the
/// class, is at most `cut.budget` entries is one batch. Any other is cut in
/// two runs, `[0, lead)` and the rest, each greedily: each batch from the
/// shard after the last, as long as it holds at most `cut.per` shards, the
/// planner plans it under [`pcs::GROUPING`] (`docs/spec/pcs.md` §5) and its
/// class is at most `cut.budget` entries. A shard alone is a batch whatever
/// it costs.
///
/// The leading window shards, `INIT_TEARDOWN`'s and `ZERO_WINDOWS`', lead
/// statement order and exist only at exit: a batch holding one closes then.
/// Batch 0 ends with them, so that the shards after them, which the
/// execution fills, are not held to the end beside them and their first
/// batch may close mid-run. A statement of one batch is not split, for its
/// batch holds the public windows and closes at exit wherever it ends: a split
/// would cost an opening and gain nothing. Otherwise it costs at most one
/// batch, and none where a batch ends at `lead` already.
///
/// The class grows with the shards a batch takes, in steps, and never falls,
/// so the first shard that carries it past the budget ends the batch, and a
/// shard that leaves it in its class is taken. A prefix the planner refuses
/// does not end it: a longer one may still plan, and the batch is the longest
/// prefix that does.
///
/// A function of the kinds, which the statement fixes, of `lead` and of the
/// cut, so the block does not depend on the schedule that proved it
/// (`docs/spec/streaming.md` §5). [`ProverSetup::statement_batches`] gives a
/// statement's.
pub fn opening_batches(
    kinds: &[Kind],
    lead: usize,
    cut: &BatchCut,
) -> Result<Vec<PlannedBatch>, ProverError> {
    assert!(
        (1..=MAX_BATCH_SHARDS).contains(&cut.per),
        "an opening batch holds 1 to MAX_BATCH_SHARDS shards, not {}",
        cut.per
    );
    let n = u32::try_from(kinds.len()).expect("a statement's shard count is a u32");
    let lead = u32::try_from(lead)
        .ok()
        .filter(|&lead| lead <= n)
        .expect("the leading window shards are the statement's");
    if let Some(menu) = &cut.menu {
        return menu_batches(kinds, menu, cut);
    }
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    let whole = n <= cut.per && class(&shapes).is_some_and(|len| len <= cut.budget);
    let ranges = if n == 1 || whole {
        vec![[0, n]]
    } else {
        let mut ranges = greedy(&shapes, 0, lead, cut);
        ranges.extend(greedy(&shapes, lead, n, cut));
        ranges
    };
    Ok(ranges
        .into_iter()
        .map(|range| PlannedBatch { range, shape: None })
        .collect())
}

/// Shards `[from, to)` of `shapes` cut greedily under `cut`, as
/// [`opening_batches`] cuts each of its runs.
fn greedy(shapes: &[Shape], from: u32, to: u32, cut: &BatchCut) -> Vec<[u32; 2]> {
    let mut batches = Vec::new();
    let mut a = from;
    while a < to {
        let mut b = a + 1;
        for end in a + 2..=to.min(a.saturating_add(cut.per)) {
            match class(&shapes[a as usize..end as usize]) {
                Some(len) if len <= cut.budget => b = end,
                Some(_) => break,
                None => {}
            }
        }
        batches.push([a, b]);
        a = b;
    }
    batches
}

/// The cut for recursion (`docs/spec/streaming.md` §2): from position 0, each
/// batch `[a, b)` is the longest run of at most `cut.per` shards that a shape
/// of `menu` embeds, among the shapes of at most [`MAX_BATCH_SHARDS`]
/// positions whose class, the root successor of all their positions, is
/// within `cut.budget`; it is opened under the first such shape in the menu's
/// order, its mask the leftmost embedding. A statement whose next shard no
/// such shape embeds is refused, [`ProverError::Menu`]. A statement one shape
/// embeds whole is one batch, its leading window shards not split off: under
/// a menu the menu says where a batch ends.
fn menu_batches(
    kinds: &[Kind],
    menu: &[Vec<Kind>],
    cut: &BatchCut,
) -> Result<Vec<PlannedBatch>, ProverError> {
    let fits: Vec<&Vec<Kind>> = menu
        .iter()
        .filter(|shape| {
            shape.len() <= MAX_BATCH_SHARDS as usize
                && root_successor(shape).is_some_and(|len| len <= cut.budget)
        })
        .collect();
    let mut batches = Vec::new();
    let mut a = 0;
    while a < kinds.len() {
        let run = &kinds[a..kinds.len().min(a + cut.per as usize)];
        // The longest embedding among the shapes, the first shape on a tie.
        let mut best: Option<(&Vec<Kind>, Vec<usize>)> = None;
        for &shape in &fits {
            let at = embedding(shape, run);
            if at.len() > best.as_ref().map_or(0, |(_, b)| b.len()) {
                best = Some((shape, at));
            }
        }
        let (shape, at) = best.ok_or(ProverError::Menu {
            position: a as u32,
            kind: kinds[a],
        })?;
        let mut mask = vec![false; shape.len()];
        at.iter().for_each(|&g| mask[g] = true);
        let b = a + at.len();
        batches.push(PlannedBatch {
            range: [a as u32, b as u32],
            shape: Some(BatchShape {
                kinds: shape.clone(),
                mask,
            }),
        });
        a = b;
    }
    Ok(batches)
}

/// The leftmost embedding of the longest prefix of `run` in `shape`: each
/// shard at the first position of its kind past the last shard's, until one
/// has none. The positions, ascending; greedy is the longest, since a later
/// position never leaves more room than an earlier one.
fn embedding(shape: &[Kind], run: &[Kind]) -> Vec<usize> {
    let mut at = Vec::with_capacity(run.len());
    let mut next = 0;
    for kind in run {
        match shape[next..].iter().position(|k| k == kind) {
            Some(p) => {
                at.push(next + p);
                next += p + 1;
            }
            None => break,
        }
    }
    at
}

/// The entries of the root successor of a batch of shards of `kinds`: its
/// **class**, `2^μ`, the witness its root fold commits and level 1's input,
/// its layout's end padded to a power of two (`docs/spec/pcs.md` §4, §5).
/// What the prover allocates for the batch's root fold, and so what the
/// cut's budget is compared with (`docs/spec/streaming.md` §2); `None` if
/// the planner refuses the batch. A batch under a shape is of the class of
/// all the shape's positions, padding included.
///
/// It grows with a batch's shards in steps and never falls: a shard more may
/// leave it in its class.
pub fn root_successor(kinds: &[Kind]) -> Option<usize> {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    class(&shapes)
}

/// [`root_successor`] over shards' shapes.
fn class(shapes: &[Shape]) -> Option<usize> {
    let s = Schedule::new(shapes, pcs::GROUPING)?;
    Some(Layout::new(&s.parts(0)).class())
}

/// The most [`open_batch`] holds at once for a batch of shards of `kinds`,
/// or one opened under a shape of `kinds`, its padded positions included,
/// in bytes (`docs/spec/streaming.md` §2, "An opening's memory"):
/// `pcs::open_bytes` of the batch's schedule, the peak of the opening's
/// simultaneous allocations (`docs/spec/pcs.md` §8.1), and the padding
/// shards' zero openers and columns, at most a set of each distinct kind
/// whatever the mask. The held shards' columns and `M` and `W` openers are
/// not in it: they are what [`FamilyRegistration::held_bytes`] bounds, as
/// the key's `S` openers are the key's. A function of the kinds alone, so it
/// needs no key; `u64::MAX` for a batch the planner refuses, which nothing
/// opens.
pub fn opening_bytes_of(kinds: &[Kind]) -> u64 {
    let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
    match Schedule::new(&shapes, pcs::GROUPING) {
        Some(s) => pcs::open_bytes(&s).saturating_add(padding_bytes(kinds)),
        None => u64::MAX,
    }
}

/// What [`PaddingOpeners`] holds for a shape of `kinds`, a planned batch's,
/// whatever its mask: each distinct kind's zero openers, one a nonempty
/// group, what `pcs::commit` leaves of as many entries ([`zero_opener`]); a
/// zero column at each distinct height, a bit an entry; and the zeros
/// every padding shard's point and values read.
fn padding_bytes(kinds: &[Kind]) -> u64 {
    let mut distinct: Vec<Kind> = Vec::new();
    for kind in kinds {
        if !distinct.contains(kind) {
            distinct.push(*kind);
        }
    }
    let mut heights: Vec<u32> = distinct.iter().map(|k| k.num_vars).collect();
    heights.sort_unstable();
    heights.dedup();
    let openers: u64 = distinct
        .iter()
        .map(|kind| {
            let root = kind
                .shape()
                .root()
                .expect("a planned batch's kinds have root levels");
            kind.columns
                .iter()
                .filter(|&&c| c > 0)
                .map(|&c| pcs::commit::opener_bytes(&root, (c as u64) << kind.num_vars))
                .sum::<u64>()
        })
        .sum();
    let columns: u64 = heights.iter().map(|&v| 8 * (1u64 << v).div_ceil(64)).sum();
    let zeros = distinct
        .iter()
        .map(|k| (k.num_vars as usize).max(k.width()))
        .max()
        .unwrap_or(0);
    openers + columns + 16 * zeros as u64
}

/// Open batch `[start, start + shards.len())`, `docs/spec/proof.md` §5.2: a
/// fresh sponge absorbs the global state digest and the range (O1), then each
/// shard's digest (O2), then under a shape its shape and mask (O2a), and one
/// Akita proof opens every claim of the batch's shards in it, and of its
/// padding shards (O3, `docs/spec/pcs.md` §7). Returns the batch and its
/// transcript's event log.
///
/// `shards` are the statement's at those positions, in order: each gives its
/// groups in layout order — its `M` and `W` openers with their columns, and
/// its family's `S` opener, the key's, with its `S` columns — a group of no
/// column left out, its point and its values. It consumes them, so the
/// batch's columns are dropped with its opening. The prover checks nothing
/// about the claims: a shard whose columns are not its commitments' makes an
/// opening the verifier refuses.
///
/// Under `shape` (`docs/spec/proof.md` §5.3) the opening runs over the
/// shape's positions in order, each marked one the next shard and every other
/// a padding shard of its kind: its zero openers ([`zero_opener`]) over one
/// shared zero column, its point `0^v` and its values 0, formed with no
/// product. The shape must embed the shards, as the cut that planned it
/// makes it; any other is a caller's error and panics.
pub fn open_batch(
    ctx: &ProvingContext,
    start: u32,
    shape: Option<BatchShape>,
    shards: Vec<HeldShard>,
) -> (OpeningBatch, Vec<TranscriptEvent>) {
    let end = u32::try_from(shards.len())
        .ok()
        .filter(|n| (1..=MAX_BATCH_SHARDS).contains(n))
        .and_then(|n| start.checked_add(n))
        .expect("an opening batch holds 1 to MAX_BATCH_SHARDS shards");
    let order = statement_shards(&ctx.setup.vk.config, &ctx.global.statement.shard_counts);
    assert!(
        order
            .get(start as usize..end as usize)
            .is_some_and(|range| range.iter().zip(&shards).all(|(at, s)| *at == s.shard())),
        "open_batch: the shards are not the statement's at [{start}, {end})"
    );
    if let Some(shape) = &shape {
        let kinds: Vec<Kind> = shards.iter().map(|s| ctx.setup.kind(s.family)).collect();
        if let Err(e) = shape.embeds(&kinds) {
            panic!("open_batch: the shape does not embed [{start}, {end}): {e}");
        }
    }
    dlog!(
        Phase,
        "apogee open     [{start}, {end}) begin shards={} padding={}",
        shards.len(),
        shape.as_ref().map_or(0, |s| s.len() - s.marked())
    );
    #[cfg(feature = "debug-info")]
    let clock = debug::Clock::start();
    let digests: Vec<Digest> = shards.iter().map(|s| s.digest).collect();
    let mut t = batch_transcript(ctx.global.digest, start, end, &digests, shape.as_ref());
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
    let opening = match &shape {
        Some(shape) => {
            let padding = PaddingOpeners::new(shape);
            let sources = padding.sources();
            let mut marked = openers.into_iter();
            let positions: Vec<pcs::ShardOpener> = shape
                .kinds
                .iter()
                .zip(&shape.mask)
                .map(|(kind, &m)| match m {
                    true => marked.next().expect("the shape marks one position a shard"),
                    false => padding.shard(&sources, kind),
                })
                .collect();
            pcs::open(&mut t, &ctx.setup.vk.pcs.0, &positions)
        }
        None => pcs::open(&mut t, &ctx.setup.vk.pcs.0, &openers),
    };
    let batch = OpeningBatch {
        start,
        end,
        shape,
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

/// A shape's padding shards as the opening prover takes them
/// (`docs/spec/proof.md` §5.3): per distinct padding kind, an opener of
/// zero columns a nonempty group and the group's columns, every one the same
/// zero column of its height ([`PaddingOpeners::sources`]), and zeros for
/// every point and every value.
struct PaddingOpeners {
    /// One zero column per padding height `v`, `2^v` zero bits.
    columns: Vec<(u32, MultilinearPoly)>,
    /// Each distinct padding kind and its groups' zero openers, in layout
    /// order, with their column counts.
    kinds: Vec<(Kind, Vec<(Opener, usize)>)>,
    zeros: Vec<Fp2>,
}

impl PaddingOpeners {
    fn new(shape: &BatchShape) -> PaddingOpeners {
        let mut columns: Vec<(u32, MultilinearPoly)> = Vec::new();
        let mut kinds: Vec<(Kind, Vec<(Opener, usize)>)> = Vec::new();
        let mut zeros = 0;
        for kind in shape.padding() {
            if kinds.iter().any(|(k, _)| k == kind) {
                continue;
            }
            let v = kind.num_vars;
            if !columns.iter().any(|(at, _)| *at == v) {
                let rows = 1usize << v;
                let zero = PolyBacking::U1(vec![0; rows.div_ceil(64)], rows);
                columns.push((v, MultilinearPoly::new(zero)));
            }
            let root = kind
                .shape()
                .root()
                .expect("a menu shape's kinds have root levels");
            let openers = kind
                .columns
                .iter()
                .filter(|&&c| c > 0)
                .map(|&c| (zero_opener(&root, v, c), c))
                .collect();
            zeros = zeros.max(v as usize).max(kind.width());
            kinds.push((*kind, openers));
        }
        PaddingOpeners {
            columns,
            kinds,
            zeros: vec![Fp2::ZERO; zeros],
        }
    }

    /// Each padding kind's groups' columns, as [`PaddingOpeners::new`] lists
    /// the kinds: a group of `c` columns is `c` references to its height's
    /// zero column.
    fn sources(&self) -> Vec<Vec<Vec<&MultilinearPoly>>> {
        self.kinds
            .iter()
            .map(|(kind, openers)| {
                let (_, column) = self
                    .columns
                    .iter()
                    .find(|(v, _)| *v == kind.num_vars)
                    .expect("a zero column of the kind's height");
                openers.iter().map(|(_, c)| vec![column; *c]).collect()
            })
            .collect()
    }

    /// The padding shard of `kind`, an unmarked kind of the shape, its
    /// columns from `sources`, [`PaddingOpeners::sources`]' of this.
    fn shard<'a>(
        &'a self,
        sources: &'a [Vec<Vec<&'a MultilinearPoly>>],
        kind: &Kind,
    ) -> pcs::ShardOpener<'a> {
        let at = self
            .kinds
            .iter()
            .position(|(k, _)| k == kind)
            .expect("a padding kind of the shape");
        let commitments = self.kinds[at]
            .1
            .iter()
            .zip(&sources[at])
            .map(|((opener, _), columns)| (opener, Source::Columns(columns)))
            .collect();
        pcs::ShardOpener {
            commitments,
            point: &self.zeros[..kind.num_vars as usize],
            values: &self.zeros[..kind.width()],
        }
    }
}

/// The opener of a commitment to `columns` zero columns of `2^num_vars` rows
/// under the root level `root`, formed with no product
/// (`docs/spec/proof.md` §5.3): what `pcs::commit` makes of them, for a
/// zero source's digits are zero, so are its inner images `A·0`, its outer
/// images and their quotients, each compression chain's digits, quotients
/// and payload — `−0`'s binary digits being zero — and so every payload of
/// the commitment. One inner image a block, one slice an outer slice, at the
/// lengths `pcs::commit` gives them.
fn zero_opener(root: &Level, num_vars: u32, columns: usize) -> Opener {
    let blocks = (columns << num_vars).div_ceil(root.block_len());
    let slices = blocks.div_ceil(root.slice_blocks);
    let image = root.n_b * D_C;
    let slice = Slice {
        image: vec![Fp::ZERO; image],
        quotient: vec![Fp::ZERO; image],
        chain: root.compress.then(|| Chain {
            bits1: vec![0; image * Q_BITS],
            q1: vec![Fp::ZERO; D_F1],
            bits2: vec![0; D_F1 * Q_BITS],
            q2: vec![Fp::ZERO; D_F2],
            payload: vec![Fp::ZERO; D_F2],
        }),
    };
    Opener {
        commitment: Commitment(vec![slice.payload(); slices]),
        inner: vec![vec![Fp::ZERO; root.n_a * root.d_a]; blocks],
        slices: vec![slice; slices],
    }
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

    /// Family `f`'s shard kind at `2^vars` rows.
    fn shape(f: FamilyId, vars: u32) -> Kind {
        Kind::of(
            &constraints::family_circuit(f, vars)
                .expect("a menu shape")
                .artifact,
        )
    }

    /// A kind whose `2·MAX_BATCH_SHARDS` shards stay far inside the default
    /// budget.
    fn small() -> Kind {
        shape(family::PUBLIC_INPUT, 12)
    }

    fn cut(per: u32) -> BatchCut {
        BatchCut {
            per,
            ..BatchCut::DEFAULT
        }
    }

    /// The ranges `cut`, a cut with no menu, cuts `kinds` into, every batch
    /// under no shape.
    fn ranges(kinds: &[Kind], lead: usize, cut: BatchCut) -> Vec<[u32; 2]> {
        let batches = opening_batches(kinds, lead, &cut).expect("a cut with no menu cuts");
        assert!(batches.iter().all(|b| b.shape.is_none()), "no shape");
        PlannedBatch::ranges(&batches)
    }

    /// `batches` is a partition `BlockProof::shape` admits of `n` shards
    /// (`docs/spec/proof.md` §5.1): consecutive from shard 0 to the last,
    /// every batch 1 to `per` shards.
    fn assert_partition(batches: &[[u32; 2]], n: usize, per: u32) {
        let mut next = 0;
        for (i, &[a, b]) in batches.iter().enumerate() {
            assert_eq!(a, next, "{n} at {per}: batch {i} is not consecutive");
            assert!(
                a < b && b - a <= per,
                "{n} at {per}: batch {i} is [{a}, {b})"
            );
            next = b;
        }
        assert_eq!(
            next as usize, n,
            "{n} at {per}: the batches end at the last shard"
        );
    }

    /// Below the budget, and with no leading window shard, the cut is `per`
    /// shards a batch, the last taking the rest, and a partition; a statement
    /// of no shard has no batch.
    #[test]
    fn the_opening_batches_partition_the_shards() {
        let max = MAX_BATCH_SHARDS as usize;
        for per in [1, 64, MAX_BATCH_SHARDS] {
            for n in [0usize, 1, 64, 65, max, max + 1, 2 * max + 2] {
                let batches = ranges(&vec![small(); n], 0, cut(per));
                assert_partition(&batches, n, per);
                assert_eq!(batches.len(), n.div_ceil(per as usize), "{n} at {per}");
                for (i, &[a, b]) in batches.iter().enumerate() {
                    assert!(b - a == per || i + 1 == batches.len(), "{n} at {per}");
                }
            }
        }
        let m = MAX_BATCH_SHARDS;
        assert_eq!(
            ranges(&vec![small(); 2 * max + 2], 0, BatchCut::DEFAULT),
            [[0, m], [m, 2 * m], [2 * m, 2 * m + 2]]
        );
        assert_eq!(ranges(&[small(); 3], 0, cut(1)), [[0, 1], [1, 2], [2, 3]]);
    }

    /// A statement of `zero` `ZERO_WINDOWS` shards after its `INIT_TEARDOWN`
    /// one, and then `rest` small ones: its first `1 + zero` shards are its
    /// leading window shards.
    fn led(zero: usize, rest: usize) -> Vec<Kind> {
        let window = |f| shape(f, 16);
        core::iter::once(window(family::INIT_TEARDOWN))
            .chain(vec![window(family::ZERO_WINDOWS); zero])
            .chain(vec![small(); rest])
            .collect()
    }

    /// **Batch 0 ends after the leading window shards** in a statement of
    /// several batches (`docs/spec/streaming.md` §2): `INIT_TEARDOWN`'s and
    /// `ZERO_WINDOWS`', which exist only at exit, are cut apart from the
    /// shards after them, which are then cut as before. A statement the cut
    /// holds whole is one batch, its leading windows not split off. The rule
    /// costs at most one batch over the cut that ignores it, and none where
    /// a batch already ends at the lead; no batch holds a leading window
    /// shard and a later one.
    #[test]
    fn batch_0_ends_after_the_leading_window_shards() {
        let shapes = led(3, 40);
        let n = shapes.len();
        assert_eq!(n, 44);
        // Whole: one batch, under the default cut and at 44 a batch.
        assert_eq!(ranges(&shapes, 4, BatchCut::DEFAULT), [[0, 44]]);
        assert_eq!(ranges(&shapes, 4, cut(44)), [[0, 44]]);
        // At 16 a batch, the four leading windows a batch alone, then 16, 16
        // and 8: one batch more than the cut that ignores them.
        assert_eq!(
            ranges(&shapes, 4, cut(16)),
            [[0, 4], [4, 20], [20, 36], [36, 44]]
        );
        assert_eq!(ranges(&shapes, 0, cut(16)), [[0, 16], [16, 32], [32, 44]]);
        // A batch already ends at the lead: nothing moves.
        assert_eq!(ranges(&shapes, 4, cut(4)), ranges(&shapes, 0, cut(4)));
        // More leading windows than a batch holds: they are cut among
        // themselves, and the rest starts a batch of its own.
        assert_eq!(ranges(&shapes, 4, cut(3))[..3], [[0, 3], [3, 4], [4, 7]]);
        // `INIT_TEARDOWN` alone leads a statement with no `ZERO_WINDOWS`
        // shard.
        assert_eq!(
            ranges(&led(0, 10), 1, cut(4)),
            [[0, 1], [1, 5], [5, 9], [9, 11]]
        );
        for per in [1, 2, 3, 5, 16, 43] {
            let without = ranges(&shapes, 0, cut(per));
            for lead in [0, 1, 4, 5, 20, 43, 44] {
                let with = ranges(&shapes, lead, cut(per));
                assert_partition(&with, n, per);
                assert!(
                    with.len() <= without.len() + 1,
                    "{lead} at {per}: {with:?} against {without:?}"
                );
                let lead = lead as u32;
                assert!(
                    with.iter().all(|&[a, b]| b <= lead || a >= lead),
                    "{lead} at {per}: a batch spans the lead: {with:?}"
                );
            }
        }
    }

    /// **The budget ends a batch at the first shard that carries its root
    /// successor's class past it**, and a shard alone is a batch whatever it
    /// costs. The class grows in steps and never falls
    /// (`docs/spec/streaming.md` §2), so a shard more may leave it where it
    /// was: the batch is the longest run within the budget, however many
    /// shards that is, and nothing here assumes a shard more costs more.
    #[test]
    fn the_budget_ends_a_batch() {
        let n = MAX_BATCH_SHARDS as usize;
        let shapes = vec![small(); n];
        let classes: Vec<usize> = (1..=n)
            .map(|len| root_successor(&shapes[..len]).expect("small shards plan"))
            .collect();
        assert!(
            classes.iter().all(|c| c.is_power_of_two()),
            "a class is a power of two: {classes:?}"
        );
        assert!(
            classes.windows(2).all(|w| w[0] <= w[1]),
            "the class never falls: {classes:?}"
        );
        // A budget of five shards' class: a batch takes every shard that
        // leaves the class there, five at least, and the first that carries
        // it past ends the batch. The shards are alike, so every batch but
        // the last is as long.
        let budget = classes[4];
        let k = classes.iter().take_while(|&&c| c <= budget).count();
        assert!((5..n).contains(&k), "{k} shards of class {budget}");
        let at = |budget| BatchCut {
            per: MAX_BATCH_SHARDS,
            budget,
            menu: None,
        };
        let runs: Vec<[u32; 2]> = (0..n)
            .step_by(k)
            .map(|a| [a as u32, (a + k).min(n) as u32])
            .collect();
        assert_eq!(ranges(&shapes, 0, at(budget)), runs);
        let alone: Vec<[u32; 2]> = (0..12).map(|a| [a, a + 1]).collect();
        assert_eq!(ranges(&shapes[..12], 0, at(0)), alone);
        // A mixed list: each batch is the longest prefix from its first shard
        // within the budget.
        let mixed: Vec<Kind> = (0..24)
            .map(|i| match i % 3 {
                0 => shape(family::ADD_SUB_LUI_AUIPC, 20),
                1 => shape(family::INIT_TEARDOWN, 16),
                _ => small(),
            })
            .collect();
        let budget = root_successor(&mixed[..7]).expect("seven shards plan");
        let batches = ranges(&mixed, 0, at(budget));
        assert_partition(&batches, mixed.len(), MAX_BATCH_SHARDS);
        let first = (7..=mixed.len())
            .take_while(|&end| root_successor(&mixed[..end]).unwrap() <= budget)
            .last()
            .expect("seven shards are within their own class");
        assert_eq!(batches[0], [0, first as u32]);
        assert!(batches.len() > 1, "{batches:?}");
        for &[a, b] in &batches {
            let (a, b) = (a as usize, b as usize);
            assert!(b - a == 1 || root_successor(&mixed[a..b]).unwrap() <= budget);
            if b < mixed.len() {
                assert!(
                    root_successor(&mixed[a..=b]).unwrap() > budget,
                    "[{a}, {b}]"
                );
            }
        }
    }

    /// The reference block's leading window shards: its `INIT_TEARDOWN`
    /// shard and its six `ZERO_WINDOWS` ones.
    const REFERENCE_LEAD: usize = 7;

    /// The reference block's 43 shards, in statement order
    /// (`docs/spec/proof.md` §1.2), its [`REFERENCE_LEAD`] leading window
    /// shards first: the measured Amazon run of 2026-11-22
    /// (`crates/verifier-core`'s `tests/plan.rs`, which lists them by family).
    fn reference() -> Vec<Kind> {
        use family as x;
        let reference: Vec<Kind> = [
            (x::INIT_TEARDOWN, 16, 1),
            (x::ZERO_WINDOWS, 16, 6),
            (x::ADD_SUB_LUI_AUIPC, 22, 1),
            (x::JUMP_BRANCH_SLT, 20, 1),
            (x::BITWISE, 20, 1),
            (x::MUL_DIV, 20, 1),
            (x::MEM_WORD, 20, 2),
            (x::MEM_SUBWORD, 20, 1),
            (x::PUBLIC_INPUT, 12, 1),
            (x::PUBLIC_OUTPUT, 12, 1),
            (x::ADVICE_WINDOWS, 16, 6),
            (x::POSEIDON2, 16, 1),
            (x::POSEIDON2_ROUNDS, 16, 9),
            (x::FALCON, 16, 1),
            (x::FALCON_SPLIT, 16, 1),
            (x::FALCON_PRODUCT, 16, 1),
            (x::FALCON_SAMPLE, 16, 1),
            (x::FALCON_DECODE, 16, 4),
            (x::MPT, 16, 1),
            (x::MPT_NODES, 16, 1),
            (x::MPT_ROUNDS, 16, 1),
        ]
        .into_iter()
        .flat_map(|(f, vars, count)| vec![shape(f, vars); count])
        .collect();
        assert_eq!(reference.len(), 43);
        reference
    }

    /// The default budget, `2^30` entries, a class whose opening holds
    /// 15.09 GiB at the reference block's layout ([`opening_bytes_of`]),
    /// cuts a batch of `MAX_BATCH_SHARDS` shards the planner plans,
    /// and keeps the reference block's 43 shards one batch, its leading
    /// windows not split off.
    #[test]
    fn the_default_budget_cuts_what_its_tables_do_not_hold() {
        let wide = vec![shape(family::POSEIDON2, 20); MAX_BATCH_SHARDS as usize];
        assert!(root_successor(&wide).expect("a ceiling batch plans") > DEFAULT_BATCH_BUDGET);
        let batches = ranges(&wide, 0, BatchCut::DEFAULT);
        assert_partition(&batches, wide.len(), MAX_BATCH_SHARDS);
        assert!(batches.len() > 1, "{batches:?}");
        for [a, b] in batches {
            let len = root_successor(&wide[a as usize..b as usize]).unwrap();
            assert!(len <= DEFAULT_BATCH_BUDGET, "[{a}, {b}): {len}");
        }
        assert_eq!(
            ranges(&reference(), REFERENCE_LEAD, BatchCut::DEFAULT),
            [[0, 43]]
        );
    }

    const GIB: u64 = 1 << 30;

    /// **The machine's cut is a pure function of its three inputs**, the
    /// memory, the cores and the in-flight window (`docs/spec/streaming.md`
    /// §2): the formula's values at three machines and at its floors, the
    /// same cut for the same inputs, and never a finer cut for more memory or
    /// cores, nor a coarser one for a wider window.
    #[test]
    fn the_machine_cut_is_a_function_of_memory_cores_and_window() {
        // The machine stage A measured on: 48 GiB and 18 cores, 26 GiB in
        // flight. 16 GiB are left, 2^29 entries at 32 bytes.
        assert_eq!(
            BatchCut::for_machine(48 * GIB, 18, 26 * GIB),
            BatchCut {
                per: 72,
                budget: 1 << 29,
                menu: None,
            }
        );
        // A production server: 1 TiB, 64 cores, 128 GiB in flight.
        assert_eq!(
            BatchCut::for_machine(1024 * GIB, 64, 128 * GIB),
            BatchCut {
                per: MAX_BATCH_SHARDS,
                budget: (768 * GIB / 32) as usize,
                menu: None,
            }
        );
        // A window past the memory, and two cores: both floors.
        assert_eq!(
            BatchCut::for_machine(8 * GIB, 2, 16 * GIB),
            BatchCut {
                per: CUT_PER_FLOOR,
                budget: CUT_BUDGET_FLOOR,
                menu: None,
            }
        );
        assert_eq!(BatchCut::for_machine(0, 0, 0).per, CUT_PER_FLOOR);
        assert_eq!(
            BatchCut::for_machine(u64::MAX, usize::MAX, 0).per,
            MAX_BATCH_SHARDS
        );

        let memories = [0, GIB, 16 * GIB, 48 * GIB, 256 * GIB, 4096 * GIB];
        let cores = [1, 8, 16, 18, 32, 64, 128];
        let windows = [0, GIB, 26 * GIB, 200 * GIB];
        for &m in &memories {
            for &c in &cores {
                for &w in &windows {
                    let cut = BatchCut::for_machine(m, c, w);
                    assert_eq!(cut, BatchCut::for_machine(m, c, w), "{m} {c} {w}");
                    assert!(
                        (CUT_PER_FLOOR..=MAX_BATCH_SHARDS).contains(&cut.per)
                            && cut.budget >= CUT_BUDGET_FLOOR,
                        "{m} {c} {w}: {cut:?}"
                    );
                    let more = BatchCut::for_machine(m.saturating_mul(2), 2 * c, w);
                    assert!(
                        more.per >= cut.per && more.budget >= cut.budget,
                        "{m} {c} {w}: {more:?} below {cut:?}"
                    );
                    let wider = BatchCut::for_machine(m, c, w.saturating_mul(2).max(1));
                    assert!(
                        wider.per == cut.per && wider.budget <= cut.budget,
                        "{m} {c} {w}: {wider:?} above {cut:?}"
                    );
                }
            }
        }
    }

    /// `max_window` is `for_machine`'s budget read backwards: at the window
    /// it gives, the budget holds the entries, and one byte more it does
    /// not; a class within the floor is held at any window, and one whose
    /// opening is past the usable memory at none. On 64 GiB the usable 56
    /// GiB less a `2^30` class's 32 GiB is a window of 24 GiB.
    #[test]
    fn the_largest_window_a_budget_holds() {
        assert_eq!(BatchCut::max_window(64 * GIB, 1 << 30), Some(24 * GIB));
        assert_eq!(BatchCut::max_window(64 * GIB, 7 << 28), Some(0));
        assert_eq!(BatchCut::max_window(64 * GIB, (7 << 28) + 1), None);
        assert_eq!(
            BatchCut::max_window(0, CUT_BUDGET_FLOOR),
            Some(u64::MAX),
            "the floor, at any window"
        );
        let memories = [GIB, 16 * GIB, 64 * GIB, 96 * GIB, 1024 * GIB];
        let classes = [CUT_BUDGET_FLOOR + 1, 1 << 27, 1 << 29, 1 << 30, 1 << 33];
        for &m in &memories {
            for &e in &classes {
                match BatchCut::max_window(m, e) {
                    Some(w) => {
                        assert!(BatchCut::for_machine(m, 18, w).budget >= e, "{m} {e}");
                        assert!(BatchCut::for_machine(m, 18, w + 1).budget < e, "{m} {e}");
                    }
                    None => assert!(BatchCut::for_machine(m, 18, 0).budget < e, "{m} {e}"),
                }
            }
        }
    }

    /// On the machine stage A measured on, whose budget is `2^29` entries,
    /// the reference block is one batch exactly when its root successor's
    /// class is within it, as it is within the default's `2^30`; otherwise
    /// batch 0 is its seven leading window shards, and the budget cuts the
    /// rest, every batch within it. Which, its class decides:
    /// `the_reference_blocks_class_is_recorded` records it.
    #[test]
    fn the_reference_block_on_the_measuring_machine() {
        let cut = BatchCut::for_machine(48 * GIB, 18, 26 * GIB);
        assert_eq!(
            cut,
            BatchCut {
                per: 72,
                budget: 1 << 29,
                menu: None,
            }
        );
        let shapes = reference();
        let class = root_successor(&shapes).expect("the reference block plans");
        assert!(class <= DEFAULT_BATCH_BUDGET, "class {class}");
        let batches = ranges(&shapes, REFERENCE_LEAD, cut.clone());
        assert_partition(&batches, shapes.len(), cut.per);
        if class <= cut.budget {
            assert_eq!(batches, [[0, 43]]);
        } else {
            assert_eq!(batches[0], [0, REFERENCE_LEAD as u32]);
            assert!(batches.len() > 1, "class {class}: {batches:?}");
            for &[a, b] in &batches {
                let (a, b) = (a as usize, b as usize);
                assert!(
                    b - a == 1 || root_successor(&shapes[a..b]).unwrap() <= cut.budget,
                    "[{a}, {b})"
                );
            }
        }
    }

    /// The reference block's root successor class, which decides how the
    /// measuring machine cuts it, and that cut. B4's alignment pads a digit
    /// plane of `δ` to `δ̂`, at most `32/22` of it, over stage A's 4.4·10^8
    /// entries, so the class is `2^29` or `2^30`; the values are placeholders
    /// until they are recorded.
    #[test]
    #[ignore = "record at the first dev-server run"]
    fn the_reference_blocks_class_is_recorded() {
        const CLASS: usize = 1 << 29;
        const ON_THE_MEASURING_MACHINE: &[[u32; 2]] = &[[0, 43]];
        assert_eq!(root_successor(&reference()), Some(CLASS));
        assert_eq!(
            ranges(
                &reference(),
                REFERENCE_LEAD,
                BatchCut::for_machine(48 * GIB, 18, 26 * GIB)
            ),
            ON_THE_MEASURING_MACHINE
        );
    }

    /// **`WHOLE` is one batch** (`docs/spec/orchestration.md` §1): the
    /// ceiling and no budget, so a statement of at most `MAX_BATCH_SHARDS`
    /// shards the planner plans is one batch, its leading windows not split
    /// off, the reference block's 43 and 256 small ones alike. One shard
    /// past the ceiling, it cannot be: the leading windows are then a batch,
    /// and the rest another.
    #[test]
    fn whole_is_one_batch() {
        assert_eq!(BatchCut::WHOLE.per, MAX_BATCH_SHARDS);
        assert_eq!(BatchCut::WHOLE.budget, usize::MAX);
        assert_eq!(
            ranges(&reference(), REFERENCE_LEAD, BatchCut::WHOLE),
            [[0, 43]]
        );
        let m = MAX_BATCH_SHARDS as usize;
        assert_eq!(
            ranges(&led(3, m - 4), 4, BatchCut::WHOLE),
            [[0, MAX_BATCH_SHARDS]]
        );
        assert_eq!(
            ranges(&led(3, m - 3), 4, BatchCut::WHOLE),
            [[0, 4], [4, MAX_BATCH_SHARDS + 1]]
        );
        // A batch past the default's budget, which that cut splits.
        let wide = vec![shape(family::POSEIDON2, 20); m];
        assert!(root_successor(&wide).expect("a ceiling batch plans") > DEFAULT_BATCH_BUDGET);
        assert_eq!(ranges(&wide, 0, BatchCut::WHOLE), [[0, MAX_BATCH_SHARDS]]);
    }

    /// The cut `cut`, a cut with a menu, makes of `kinds`, each batch's
    /// range and shape, every batch embedded in its shape, a shape of the
    /// menu, and the batches a partition of at most `cut.per` shards each.
    fn under_menu(kinds: &[Kind], cut: &BatchCut) -> Vec<([u32; 2], BatchShape)> {
        let menu = cut.menu.as_ref().expect("a cut with a menu");
        let batches = opening_batches(kinds, 0, cut).expect("a shape fits every run");
        assert_partition(&PlannedBatch::ranges(&batches), kinds.len(), cut.per);
        batches
            .into_iter()
            .map(|b| {
                let shape = b.shape.expect("under a menu, every batch has a shape");
                let [a, end] = b.range;
                assert!(menu.contains(&shape.kinds), "[{a}, {end}): a menu shape");
                assert_eq!(shape.embeds(&kinds[a as usize..end as usize]), Ok(()));
                (b.range, shape)
            })
            .collect()
    }

    /// Three kinds no two alike: `PUBLIC_INPUT` at `2^12`, `INIT_TEARDOWN`
    /// and the driver `ADD_SUB_LUI_AUIPC` at `2^16`.
    fn three() -> [Kind; 3] {
        let k = [
            small(),
            shape(family::INIT_TEARDOWN, 16),
            shape(family::ADD_SUB_LUI_AUIPC, 16),
        ];
        assert!(k[0] != k[1] && k[1] != k[2] && k[0] != k[2], "{k:?}");
        k
    }

    /// **`for_leaf` is the machine's cut under the profiles' shapes**, each
    /// once, by ascending root class, and **`for_node` is `WHOLE` under the
    /// node's one shape** (`docs/spec/orchestration.md` §1.1, §4); neither
    /// moves `per` or the budget it is given, and the override keeps a menu.
    #[test]
    fn for_leaf_and_for_node_carry_a_menu() {
        let [a, b, _] = three();
        let machine = BatchCut::for_machine(48 * GIB, 18, 26 * GIB);
        let leaf = BatchCut::for_leaf(vec![reference(), vec![a, b], reference()], machine.clone());
        assert_eq!(
            leaf,
            BatchCut {
                menu: Some(vec![vec![a, b], reference()]),
                ..machine.clone()
            }
        );
        assert_eq!(
            BatchCut::for_node(vec![a, b]),
            BatchCut {
                per: MAX_BATCH_SHARDS,
                budget: usize::MAX,
                menu: Some(vec![vec![a, b]]),
            }
        );
        assert_eq!(
            leaf.clone().overridden("per=8").map(|c| (c.per, c.menu)),
            Ok((8, leaf.menu.clone()))
        );
        assert_eq!(
            BatchCut::for_leaf(Vec::new(), machine).menu,
            Some(Vec::new())
        );
    }

    /// **The cut for recursion** (`docs/spec/streaming.md` §2): each batch is
    /// the longest run a shape of the menu embeds, opened under the first
    /// shape that embeds that much, its mask the leftmost embedding; `per`
    /// bounds the shards a batch and not its positions.
    #[test]
    fn the_menu_cut_is_the_longest_run_under_the_first_shape() {
        let [a, b, c] = three();
        let menu = vec![vec![a, b], vec![a, b, c], vec![a, c]];
        let cut = BatchCut::for_leaf(menu.clone(), BatchCut::DEFAULT);
        // By ascending root class: `[a, b]`, then `[a, b, c]` and `[a, c]`,
        // of one class, in the order given.
        assert_eq!(cut.menu.as_ref(), Some(&menu));
        let at = |kinds: &[Kind], mask: &[bool]| BatchShape {
            kinds: kinds.to_vec(),
            mask: mask.to_vec(),
        };
        // `[a, b, c]` embeds three; then `[a, c]` is embedded by the second
        // and third shapes alike, and the second, the first on the menu of
        // the two, takes it with `b` padded.
        let batches = under_menu(&[a, b, c, a, c], &cut);
        let abc = [a, b, c];
        assert_eq!(
            batches,
            [
                ([0, 3], at(&abc, &[true, true, true])),
                ([3, 5], at(&abc, &[true, false, true])),
            ]
        );
        // At two shards a batch: the run stops at `per`, at `[a, b]`, and is
        // opened under the first shape that embeds it, `[a, b]` itself, the
        // least class — not under `[a, b, c]`, which embeds the statement past
        // `per`. The shape does not stop at `per`: `[c]` is opened under
        // `[a, b, c]`, three positions for its one shard.
        let two = BatchCut {
            per: 2,
            ..cut.clone()
        };
        assert_eq!(
            under_menu(&[a, b, c], &two),
            [
                ([0, 2], at(&[a, b], &[true, true])),
                ([2, 3], at(&abc, &[false, false, true])),
            ]
        );
        // The leading window shards are not split off: the menu ends batches.
        let windows = [shape(family::INIT_TEARDOWN, 16), small()];
        let led = BatchCut::for_leaf(vec![windows.to_vec()], BatchCut::DEFAULT);
        assert_eq!(
            opening_batches(&windows, 1, &led).map(|b| PlannedBatch::ranges(&b)),
            Ok(vec![[0, 2]])
        );
        // No shard, no batch, whatever the menu.
        assert_eq!(opening_batches(&[], 0, &cut), Ok(Vec::new()));
    }

    /// **A statement no shape fits is refused**, `ProverError::Menu`, naming
    /// the position a batch could not start at and its kind: a kind on no
    /// shape, an empty menu, and a budget no shape's class is within.
    #[test]
    fn a_statement_no_shape_fits_is_refused() {
        let [a, b, c] = three();
        let cut = BatchCut::for_leaf(vec![vec![a, b]], BatchCut::DEFAULT);
        assert_eq!(
            opening_batches(&[a, b, c], 0, &cut),
            Err(ProverError::Menu {
                position: 2,
                kind: c
            })
        );
        let none = BatchCut::for_leaf(Vec::new(), BatchCut::DEFAULT);
        assert_eq!(
            opening_batches(&[a], 0, &none),
            Err(ProverError::Menu {
                position: 0,
                kind: a
            })
        );
        let class = root_successor(&[a, b]).expect("two shards plan");
        let tight = BatchCut::for_leaf(
            vec![vec![a, b]],
            BatchCut {
                budget: class - 1,
                ..BatchCut::DEFAULT
            },
        );
        assert_eq!(
            opening_batches(&[a], 0, &tight),
            Err(ProverError::Menu {
                position: 0,
                kind: a
            })
        );
    }

    /// **The reference block under its menu** (`docs/spec/orchestration.md`
    /// §1.2): its own statement is one batch, every position marked; five
    /// `ZERO_WINDOWS` shards in place of six, or three `FALCON_DECODE` in
    /// place of four, one batch with one position padded, of that kind; two
    /// `ADD_SUB_LUI_AUIPC` shards two batches, `[0, 8)` padded at 35 of its
    /// 43 positions and `[8, 44)` at 7. The profile's shape is the list the
    /// cut tests use, and the default budget holds its class.
    #[test]
    fn the_reference_block_under_its_menu() {
        let reference = reference();
        assert_eq!(
            verifier_core::Profile::reference().shape(),
            Some(reference.clone())
        );
        let cut = BatchCut::for_leaf(vec![reference.clone()], BatchCut::DEFAULT);
        assert_eq!(
            under_menu(&reference, &cut),
            [([0, 43], BatchShape::whole(reference.clone()))]
        );
        let zero = shape(family::ZERO_WINDOWS, 16);
        let decode = shape(family::FALCON_DECODE, 16);
        for (dropped, kind) in [(6, zero), (39, decode)] {
            assert_eq!(reference[dropped], kind);
            let mut fewer = reference.clone();
            fewer.remove(dropped);
            let batches = under_menu(&fewer, &cut);
            assert_eq!(batches.len(), 1, "{kind:?}");
            let (range, shape) = &batches[0];
            assert_eq!(*range, [0, 42]);
            assert_eq!(shape.padding().collect::<Vec<_>>(), [&kind]);
        }
        let mut two = reference.clone();
        two.insert(8, reference[7]);
        let batches = under_menu(&two, &cut);
        assert_eq!(
            batches
                .iter()
                .map(|(range, shape)| (*range, shape.len() - shape.marked()))
                .collect::<Vec<_>>(),
            [([0, 8], 35), ([8, 44], 7)]
        );
    }

    /// **A zero opener is what `pcs::commit` makes of zero columns**
    /// (`docs/spec/proof.md` §5.3): the same commitment, inner images, outer
    /// images, quotients and chains, formed with no product, at two kinds'
    /// root levels and each of their groups.
    #[test]
    fn a_zero_opener_is_the_commitment_of_zero_columns() {
        let setup = pcs::shared_setup();
        for kind in [small(), shape(family::INIT_TEARDOWN, 16)] {
            let root = kind.shape().root().expect("a root level");
            let rows = 1usize << kind.num_vars;
            let zero = MultilinearPoly::new(PolyBacking::U1(vec![0; rows.div_ceil(64)], rows));
            for columns in kind.columns.into_iter().filter(|&c| c > 0) {
                let sources = vec![&zero; columns];
                let made = pcs::commit(&setup.0, &root, &Source::Columns(&sources));
                let formed = zero_opener(&root, kind.num_vars, columns);
                assert_eq!(formed.commitment, made.commitment, "{kind:?}");
                assert_eq!(formed.inner, made.inner, "{kind:?}");
                assert_eq!(formed.slices.len(), made.slices.len(), "{kind:?}");
                let chain = |s: &Slice| {
                    s.chain.as_ref().map(|c| {
                        let bits = (c.bits1.clone(), c.bits2.clone());
                        (bits, c.q1.clone(), c.q2.clone(), c.payload.clone())
                    })
                };
                for (f, m) in formed.slices.iter().zip(&made.slices) {
                    assert_eq!((&f.image, &f.quotient), (&m.image, &m.quotient));
                    assert_eq!(chain(f), chain(m), "{kind:?}");
                }
            }
        }
    }

    /// The reference profile's shape with `count` `ADD_SUB_LUI_AUIPC` shards
    /// at `2^22`: at 25 the review's 67-position shape, the reference block
    /// padded at 24 positions under a profile routed to the larger class.
    fn with_add_sub(count: u32) -> Vec<Kind> {
        let mut profile = verifier_core::Profile::reference();
        for f in profile.families.iter_mut() {
            if f.0 == family::ADD_SUB_LUI_AUIPC {
                f.2 = count;
            }
        }
        profile.shape().expect("the profile's shape")
    }

    /// **An opening's model is its peak's allocations**
    /// (`docs/spec/pcs.md` §8.1, `docs/spec/streaming.md` §2). At the
    /// reference shape and the review's 67-position one, the root's layout
    /// is the review's: its class, its end `L` and its binary run `B`. The
    /// four buffers the review counts at the root's fused sumcheck as it was
    /// — the witness, the witness's table over the class bound, the dense
    /// weights beside their binding and the binary weights — are 21.80 and
    /// 65.30 GiB. Now that moment is the witness and `26·L + 16·B`, the
    /// witness's table over the layout, the dense and binary weights and the
    /// dense weights' binding, beside the root's partials and their digits,
    /// its response and its successor's opener, term for term; it is the
    /// opening's peak, 15.03 and 53.88 GiB, and with the padding shards'
    /// openers and columns, the model's own term, 15.09 and 53.94.
    #[test]
    fn an_openings_model_is_its_peak_allocations() {
        let gib = |b: u64| format!("{:.2}", b as f64 / GIB as f64);
        for (kinds, layout, reviewed, peak, padded) in [
            (
                reference(),
                [1 << 30, 570_657_792, 2_944_000],
                "21.80",
                "15.03",
                "15.09",
            ),
            (
                with_add_sub(25),
                [1 << 31, 2_109_775_360, 9_268_736],
                "65.30",
                "53.88",
                "53.94",
            ),
        ] {
            let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
            let s = Schedule::new(&shapes, pcs::GROUPING).expect("the shape plans");
            let parts = s.parts(0);
            let lay = Layout::new(&parts);
            let [class, len, binary] =
                [lay.class(), lay.len, lay.len - lay.c1.start].map(|x| x as u64);
            assert_eq!([class, len, binary], layout, "{} positions", kinds.len());
            assert_eq!(gib(class + 8 * class + 24 * len + 16 * binary), reviewed);

            let l = parts[0].0;
            let partials = lay.blocks as u64 * l.d_op() as u64 * (8 + l.open_digits as u64);
            let response: u64 = parts
                .iter()
                .map(|(g, _)| (g.m * g.src_digits * g.d_a) as u64)
                .sum();
            let successor = pcs::commit::opener_bytes(&s.levels[0], class);
            let moments = pcs::open_moments(&s);
            let fused = moments
                .iter()
                .find(|m| (m.fold, m.at) == (Some(0), "fused"))
                .expect("the root's fused sumcheck");
            assert_eq!(
                fused.bytes,
                class + 26 * len + 16 * binary + partials + 8 * response + successor
            );
            assert_eq!(pcs::open_bytes(&s), fused.bytes, "the opening's peak");
            assert_eq!(gib(fused.bytes), peak);
            let model = opening_bytes_of(&kinds);
            assert_eq!(model, fused.bytes + padding_bytes(&kinds));
            assert_eq!(gib(model), padded);
        }
        assert_eq!(opening_bytes_of(&[]), u64::MAX, "no batch of no shard");
    }

    /// **A shape's padding is what `open_batch` builds for it**
    /// (`docs/spec/streaming.md` §2): under the reference shape with no
    /// position marked, every distinct kind padding, the zero openers, zero
    /// columns and zeros [`PaddingOpeners`] holds are [`padding_bytes`].
    #[test]
    fn a_shapes_padding_is_what_open_batch_builds() {
        let kinds = reference();
        let shape = BatchShape {
            mask: vec![false; kinds.len()],
            kinds: kinds.clone(),
        };
        let padding = PaddingOpeners::new(&shape);
        let openers: usize = padding
            .kinds
            .iter()
            .flat_map(|(_, openers)| openers)
            .map(|(o, _)| opener_bytes(o))
            .sum();
        let columns: usize = padding
            .columns
            .iter()
            .map(|(_, c)| match c.backing() {
                PolyBacking::U1(limbs, _) => 8 * limbs.len(),
                _ => panic!("a zero column is bits"),
            })
            .sum();
        let zeros = 16 * padding.zeros.len();
        assert_eq!((openers + columns + zeros) as u64, padding_bytes(&kinds));
    }

    /// **An opening's model never falls as its shape grows**
    /// (`docs/spec/pcs.md` §8.1): every prefix of the reference shape and of
    /// the review's 67-position one holds at most the next, and the
    /// reference shape, which the other embeds, at most it.
    #[test]
    fn an_openings_model_grows_with_its_shape() {
        let (reference, wide) = (reference(), with_add_sub(25));
        for kinds in [&reference, &wide] {
            let model: Vec<u64> = (1..=kinds.len())
                .map(|k| opening_bytes_of(&kinds[..k]))
                .collect();
            assert!(model.windows(2).all(|w| w[0] <= w[1]), "{model:?}");
        }
        assert_eq!(embedding(&wide, &reference).len(), reference.len());
        assert!(opening_bytes_of(&reference) < opening_bytes_of(&wide));
    }

    /// `APOGEE_BATCH_CUT`'s form replaces what it names and nothing else, and
    /// anything else is refused rather than read as something.
    #[test]
    fn the_override_replaces_what_it_names() {
        let machine = BatchCut {
            per: 100,
            budget: 5 << 30,
            menu: None,
        };
        assert_eq!(
            machine.clone().overridden("per=128,budget=1_073_741_824"),
            Ok(BatchCut {
                per: 128,
                budget: 1 << 30,
                menu: None,
            })
        );
        assert_eq!(
            machine.clone().overridden("per=8"),
            Ok(BatchCut {
                per: 8,
                ..machine.clone()
            })
        );
        assert_eq!(
            machine.clone().overridden(" budget = 4096 "),
            Ok(BatchCut {
                budget: 4096,
                ..machine.clone()
            })
        );
        assert_eq!(
            machine
                .clone()
                .overridden(&format!("per={MAX_BATCH_SHARDS}"))
                .map(|c| c.per),
            Ok(MAX_BATCH_SHARDS)
        );
        for bad in [
            "",
            " ",
            "per",
            "per=0",
            "per=-1",
            "per=x",
            "budget=",
            "budget=1e9",
            "shards=4",
            "per=4;budget=5",
            "per=8,",
        ] {
            assert!(machine.clone().overridden(bad).is_err(), "{bad:?}");
        }
        let past = format!("per={}", MAX_BATCH_SHARDS + 1);
        assert!(machine.clone().overridden(&past).is_err(), "{past}");
    }

    /// **`APOGEE_OPEN_DELAY_MS` is a whole number of milliseconds or
    /// nothing** (`docs/spec/streaming.md` §2, "The opening delay"), as
    /// `std::env::var` reads it: unset is no delay; a value is its
    /// milliseconds, `_`-grouped digits as `APOGEE_BATCH_CUT`'s, surrounding
    /// space ignored, 0 among them; and anything else, one not unicode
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

    /// A batch is 1 to `MAX_BATCH_SHARDS` shards long.
    #[test]
    #[should_panic(expected = "1 to MAX_BATCH_SHARDS shards, not 257")]
    fn a_batch_past_max_batch_shards_is_refused() {
        let _ = opening_batches(&[small()], 0, &cut(MAX_BATCH_SHARDS + 1));
    }

    /// No batch is empty.
    #[test]
    #[should_panic(expected = "1 to MAX_BATCH_SHARDS shards, not 0")]
    fn a_batch_of_no_shard_is_refused() {
        let _ = opening_batches(&[small()], 0, &cut(0));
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

    /// **A worker gives its jobs all but an eighth** (`docs/spec/streaming.md`
    /// §2): 56 GiB of 64, 84 of 96, the share `BatchCut::for_machine` cuts
    /// within and `BatchCut::max_window` reads back.
    #[test]
    fn a_worker_gives_its_jobs_all_but_an_eighth() {
        assert_eq!(usable_memory(64 * GIB), 56 * GIB);
        assert_eq!(usable_memory(96 * GIB), 84 * GIB);
        assert_eq!(usable_memory(0), 0);
        assert_eq!(usable_memory(7), 7, "an eighth of 7 bytes is none");
        assert_eq!(usable_memory(u64::MAX), u64::MAX - u64::MAX / 8);
        for m in [GIB, 64 * GIB, 96 * GIB] {
            let budget = usize::try_from(usable_memory(m) / CUT_BYTES_PER_ENTRY).unwrap();
            assert_eq!(
                BatchCut::for_machine(m, 18, 0).budget,
                budget.max(CUT_BUDGET_FLOOR),
                "{m}"
            );
            assert_eq!(
                BatchCut::max_window(m, 1 << 30),
                usable_memory(m).checked_sub(CUT_BYTES_PER_ENTRY << 30),
                "{m}"
            );
        }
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

    /// **A commitment's model is what `pcs::commit` holds**
    /// (`docs/spec/streaming.md` §1): for every group of every family of the
    /// reference profile, `commit_bytes` is the opener `pcs::commit` leaves,
    /// its inner images, slices and payloads as `zero_opener` forms them
    /// (`a_zero_opener_is_the_commitment_of_zero_columns` holds the two
    /// alike), and beside it the `A` views and the two primes' NTT tables
    /// `pcs::commit::inner_images` builds.
    #[test]
    fn a_commitments_model_is_its_opener_and_its_views() {
        let (_, registered, _) = reference_config();
        for f in &registered {
            let a = &f.circuit.artifact;
            let root = opening_shape(a)
                .root()
                .expect("a registered shape's root level");
            let views = 16 * root.d_a * root.n_a * root.m * root.src_digits + 2 * 4 * 8 * root.d_a;
            assert_eq!(pcs::commit::views_bytes(&root), views as u64);
            for columns in committed_groups(a).into_iter().filter(|&c| c > 0) {
                let opener = zero_opener(&root, a.trace_vars, columns);
                let entries = (columns as u64) << a.trace_vars;
                let name = program::family_name(f.family);
                assert_eq!(
                    commit_bytes(&root, entries),
                    (opener_bytes(&opener) + views) as u64,
                    "{name}, {columns} columns",
                );
                assert_eq!(
                    pcs::commit::opener_bytes(&root, entries),
                    opener_bytes(&opener) as u64,
                    "{name}, {columns} columns: the opener a held shard keeps"
                );
            }
        }
    }

    /// **What pass 2 holds is at most every shard held**
    /// (`docs/spec/streaming.md` §2). A family's `held_bytes` is its committed
    /// columns at 8 bytes an entry and its `M` and `W` openers, and a
    /// statement's bound is every shard at once. The reference block, one
    /// batch, holds its whole statement at any schedule, within the 16 bytes
    /// an entry of its class the cut prices the held shards at; a block of
    /// many batches may hold more than the 32 bytes an entry of its largest
    /// batch's class that the cut and admission price for an opening and the
    /// held shards together. The page's figures are printed.
    #[test]
    fn what_pass_2_holds_is_at_most_every_shard_held() {
        let (config, registered, counts) = reference_config();
        let registration = |family: FamilyId| {
            registered
                .iter()
                .find(|f| f.family == family)
                .expect("a registered family")
        };
        for f in &registered {
            let a = &f.circuit.artifact;
            let root = opening_shape(a)
                .root()
                .expect("a registered shape's root level");
            let groups = committed_groups(a);
            let columns = (8 * groups.iter().sum::<usize>() as u64) << a.trace_vars;
            let openers: u64 = groups[..2]
                .iter()
                .filter(|&&c| c > 0)
                .map(|&c| pcs::commit::opener_bytes(&root, (c as u64) << a.trace_vars))
                .sum();
            assert_eq!(
                f.held_bytes(),
                columns + openers,
                "{}",
                program::family_name(f.family)
            );
        }
        let kinds = |counts: &[u32]| -> Vec<Kind> {
            statement_shards(&config, counts)
                .iter()
                .map(|&(family, _)| Kind::of(&registration(family).circuit.artifact))
                .collect()
        };
        let lead = |counts: &[u32]| {
            statement_shards(&config, counts)
                .iter()
                .take_while(|&&(f, _)| f == family::INIT_TEARDOWN || f == family::ZERO_WINDOWS)
                .count()
        };
        let gib = |b: u64| b as f64 / (1u64 << 30) as f64;

        let held = held_bytes_of(&registered, &config, &counts);
        let batches = opening_batches(&kinds(&counts), lead(&counts), &BatchCut::DEFAULT)
            .expect("the default cut plans the reference statement");
        assert_eq!(batches.len(), 1, "the reference block is one batch");
        let class = root_successor(&kinds(&counts)).expect("the reference batch plans") as u64;
        assert!(
            held <= 16 * class,
            "the reference block holds {held} bytes, its class {class} entries"
        );
        println!(
            "reference: 43 shards, held at most {:.2} GiB; its class 2^{} at 16 bytes an entry {:.2} GiB",
            gib(held),
            class.ilog2(),
            gib(16 * class)
        );

        // The reference statement with 64 `2^22` add/sub shards in place of
        // its one: the default cut cuts it into batches of a class within
        // `2^30`, and every shard held at once is more than an opening and
        // the held shards of the largest batch at 32 bytes an entry.
        let add = config
            .families
            .iter()
            .position(|&(f, _)| f == family::ADD_SUB_LUI_AUIPC)
            .expect("the reference config runs add/sub");
        let mut long = counts.clone();
        long[add] = 64;
        let batches = opening_batches(&kinds(&long), lead(&long), &BatchCut::DEFAULT)
            .expect("the default cut plans the long statement");
        let largest = batches
            .iter()
            .map(|b| {
                let [a, z] = b.range;
                root_successor(&kinds(&long)[a as usize..z as usize]).expect("a planned batch")
            })
            .max()
            .expect("a batch") as u64;
        let held = held_bytes_of(&registered, &config, &long);
        assert!(batches.len() > 2 && largest <= DEFAULT_BATCH_BUDGET as u64);
        assert!(
            held > CUT_BYTES_PER_ENTRY * largest,
            "64 add/sub shards hold {held} bytes, {} batches, the largest of class {largest}",
            batches.len()
        );
        println!(
            "long: {} shards in {} batches, held at most {:.2} GiB; the largest batch's class 2^{} \
             at 32 bytes an entry {:.2} GiB",
            statement_shards(&config, &long).len(),
            batches.len(),
            gib(held),
            largest.ilog2(),
            gib(CUT_BYTES_PER_ENTRY * largest)
        );
    }

    /// **The floor is the most reserved at a claim**
    /// (`docs/spec/streaming.md` §2, "The floor"), by hand. Four shards of a
    /// byte each in two batches, `[0, 2)` and `[2, 4)`: claimed in statement
    /// order, at most one batch is being claimed at once, and the floor is a
    /// batch, 2; claimed `0, 2, 1, 3`, the first batch's last claim finds the
    /// second's first reserved, 3. One batch behind, the batch last claimed
    /// whole is held beside the claims: 4 and 4. One batch is every shard at
    /// any order, and a shard a batch the largest shard; the floor never
    /// falls with `behind`.
    #[test]
    fn the_floor_is_the_most_reserved_at_a_claim() {
        let ones = [1u64; 4];
        let two = [[0, 2], [2, 4]];
        assert_eq!(floor_of(&ones, &[0, 1, 2, 3], &two, 0), 2);
        assert_eq!(floor_of(&ones, &[0, 2, 1, 3], &two, 0), 3);
        assert_eq!(floor_of(&ones, &[0, 1, 2, 3], &two, 1), 4);
        assert_eq!(floor_of(&ones, &[0, 2, 1, 3], &two, 1), 4);
        let held = [5u64, 1, 7, 2, 3];
        for order in [[0, 1, 2, 3, 4], [4, 3, 2, 1, 0], [2, 0, 4, 1, 3]] {
            assert_eq!(floor_of(&held, &order, &[[0, 5]], 0), 18, "{order:?}");
            let alone = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]];
            assert_eq!(floor_of(&held, &order, &alone, 0), 7, "{order:?}");
            for behind in 0..4 {
                assert!(
                    floor_of(&held, &order, &alone, behind)
                        <= floor_of(&held, &order, &alone, behind + 1)
                );
            }
        }
    }

    /// An order that misses a position, or names one twice, is the caller's
    /// bug.
    #[test]
    #[should_panic(expected = "the order does not name position 1 once")]
    fn an_order_that_names_a_position_twice_panics() {
        floor_of(&[1, 1, 1], &[0, 1, 1], &[[0, 3]], 0);
    }

    /// Batches that do not partition the statement are the caller's bug.
    #[test]
    #[should_panic(expected = "the batches do not partition the statement")]
    fn batches_that_do_not_partition_the_statement_panic() {
        floor_of(&[1, 1, 1], &[0, 1, 2], &[[0, 1], [2, 3]], 0);
    }

    /// A claim order for a statement of `config` and shard counts `counts`,
    /// as an execution that runs every family evenly fills it: each
    /// execution family's full shards spread through the run, the `i`-th of
    /// `c` at `(i + 1)/c` of it, ties in config order; its last, partial, at
    /// exit, in config order; then the window shards in statement order.
    fn even_fill(config: &VmConfig, counts: &[u32]) -> Vec<u32> {
        let rank = |f: FamilyId| {
            config
                .families
                .iter()
                .position(|&(g, _)| g == f)
                .expect("a config family")
        };
        let (mut mid, mut exit, mut windows) = (Vec::new(), Vec::new(), Vec::new());
        for (at, &(f, i)) in (0u32..).zip(&statement_shards(config, counts)) {
            match f {
                family::INIT_TEARDOWN
                | family::ZERO_WINDOWS
                | family::PUBLIC_INPUT
                | family::PUBLIC_OUTPUT
                | family::ADVICE_WINDOWS => windows.push(at),
                _ if i + 1 == counts[rank(f)] => exit.push((rank(f), at)),
                _ => mid.push((u64::from(i) + 1, u64::from(counts[rank(f)]), rank(f), at)),
            }
        }
        mid.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)).then(a.2.cmp(&b.2)));
        exit.sort_unstable();
        let mid = mid.into_iter().map(|m| m.3);
        mid.chain(exit.into_iter().map(|e| e.1))
            .chain(windows)
            .collect()
    }

    /// **The page's floors** (`docs/spec/streaming.md` §2, "The floor"). The
    /// reference block, one batch, closes at its last claim: its floor is
    /// every shard held, at any order, and so is the floor one batch behind.
    /// The reference statement with 64 `2^22` add/sub shards, 106 shards,
    /// which may hold every shard at once without a cap: claimed as an
    /// execution that runs every family evenly fills it, its floor under
    /// `BatchCut::DEFAULT`'s batches and under the reference deployment's
    /// pinned cut, its shape the menu over `WHOLE`, is far below that, and
    /// at least its largest batch. The figures are printed.
    #[test]
    fn the_pages_floors() {
        let (config, registered, counts) = reference_config();
        let kinds = |counts: &[u32]| -> Vec<Kind> {
            statement_shards(&config, counts)
                .iter()
                .map(|&(f, _)| {
                    let r = registered
                        .iter()
                        .find(|r| r.family == f)
                        .expect("registered");
                    Kind::of(&r.circuit.artifact)
                })
                .collect()
        };
        let lead = |counts: &[u32]| {
            statement_shards(&config, counts)
                .iter()
                .take_while(|&&(f, _)| f == family::INIT_TEARDOWN || f == family::ZERO_WINDOWS)
                .count()
        };
        let gib = |b: u64| b as f64 / GIB as f64;
        let shape = verifier_core::Profile::reference()
            .shape()
            .expect("the reference shape");
        let pinned = BatchCut::for_leaf(vec![shape], BatchCut::WHOLE);
        let floor = |counts: &[u32], order: &[u32], cut: &BatchCut, behind: usize| {
            let batches = opening_batches(&kinds(counts), lead(counts), cut).expect("it plans");
            let ranges = PlannedBatch::ranges(&batches);
            let f = held_floor_of(&registered, &config, counts, order, &ranges, behind);
            (f, ranges)
        };

        let held = held_bytes_of(&registered, &config, &counts);
        let order = even_fill(&config, &counts);
        let reversed: Vec<u32> = order.iter().rev().copied().collect();
        for order in [&order, &reversed] {
            for behind in [0, 1] {
                let (f, ranges) = floor(&counts, order, &pinned, behind);
                assert_eq!(ranges, [[0, 43]]);
                assert_eq!(f, held, "one batch holds every shard at its last claim");
            }
        }
        println!(
            "reference: 43 shards, one batch: floor {:.2} GiB",
            gib(held)
        );

        let add = config
            .families
            .iter()
            .position(|&(f, _)| f == family::ADD_SUB_LUI_AUIPC)
            .expect("the reference config runs add/sub");
        let mut long = counts.clone();
        long[add] = 64;
        let order = even_fill(&config, &long);
        let all = held_bytes_of(&registered, &config, &long);
        for (name, cut) in [("DEFAULT", BatchCut::DEFAULT), ("pinned", pinned.clone())] {
            let (least, ranges) = floor(&long, &order, &cut, 0);
            let (behind, _) = floor(&long, &order, &cut, 1);
            let bounds = held_bounds(&registered, &config, &long);
            let largest = ranges
                .iter()
                .map(|&[a, z]| bounds[a as usize..z as usize].iter().sum::<u64>())
                .max()
                .expect("a batch");
            assert!(ranges.len() > 2 && largest <= least && least <= behind && behind < all);
            if name == "pinned" {
                // The reference shape holds one add/sub shard: the lead and
                // the first, each later one alone, the last and the rest.
                let ones = &ranges[1..ranges.len() - 1];
                assert_eq!((ranges[0], ranges[63]), ([0, 8], [70, 106]));
                assert!(ones.iter().all(|&[a, z]| z == a + 1));
            }
            println!(
                "long, {name}: 106 shards in {} batches, every shard {:.2} GiB, the largest \
                 batch {:.2} GiB; floor {:.2} GiB, one batch behind {:.2} GiB",
                ranges.len(),
                gib(all),
                gib(largest),
                gib(least),
                gib(behind)
            );
        }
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
        let shards = statement_shards(&config, &counts).len();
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
