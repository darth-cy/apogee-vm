//! The prover: a program's verifying key, the statement an execution proves,
//! the global commit phase, and each shard's proof. `docs/spec/proof.md`
//! specifies what it proves, and `docs/spec/streaming.md` how a block is proved.
//!
//! ```text
//! ProverSetup::new        register every family of the program's VmConfig, build its key
//! prove_block_streaming   one execution as a block, in two passes, in runs of K, each batch handed over as it opens
//! Collect                 a standalone caller's hook: every batch kept, the block assembled from them
//! statement_inputs       an archive's statement, in the order a streaming run fills its shards in
//! global_commit_phase     run the global transcript over the statement, at a layer
//! prove_shard             one shard: lookup challenges, GKR, the shard digest
//! open_batch              one opening batch: every claim of its shards, as they stand, in one proof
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

mod eager;
mod fill;
mod streaming;

use constants::family;
use constants::transcript_tags as tags;
use constraints::PolyAddress;
use field::Fp2;
use gkr::{forward, prove, BaseLayer};
use loader::ProgramImage;
use pcs::{Commitment, Opener, Source, SETUP_VARS};
use poly::{MultilinearPoly, PolyBacking};
use program::{setup_commitment, setup_openers, DecodedTables, FamilyId};
use rayon::prelude::*;
use trace::{
    advice_window_count, build_boundary_finals, build_multiplicities, init_windows, plan_shards,
    TraceArchive,
};
use transcript::{Digest, Suite, Transcript, TranscriptEvent, TranscriptSnapshot};
use verifier_core::wrap::Record;
use verifier_core::{
    advice_first_window, batch_transcript, committed_groups, global_commit, identity_digest,
    opening_shape, shard_challenges, shard_transcript, statement_shards, window_height,
    BoundaryFinals, FamilyCircuit, GkrProof, OpeningBatch, PublicInputs, ShardProof, VerifyingKey,
    VmConfig,
};

pub use fill::{family_fill, Fill, ShardRows, ShardSource};
pub use streaming::{
    prove_block_streaming, witness_block_streaming, BatchReady, BlockSummary, ClosingInputs,
    Collect, Handover, Position, ShardWitness, StreamingReport, Strings, WitnessError,
    WitnessedBlock, DEFAULT_MAX_IN_FLIGHT,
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
    /// A `max_in_flight` of 0: refused before any work
    /// (`docs/spec/streaming.md` §1).
    Batch(String),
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
            ProverError::Batch(e) => write!(f, "the batch size: {e}"),
            ProverError::Layer { layer } => write!(
                f,
                "the layer {layer} is above {}: no proof is made at it",
                constants::MAX_LAYER
            ),
            ProverError::Rows { rows } => write!(
                f,
                "the statement has {rows} rows, more than 2^32: no verifier accepts it"
            ),
        }
    }
}

/// `layer`, if a proof is made at it: at most `constants::MAX_LAYER`, 256
/// (`docs/spec/proof.md` §2). The streaming prover checks it before any work.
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
    /// W's alone ([`ProverSetup::with_prefix`]): the opener of its key's
    /// prefix group.
    pub prefix: Option<Opener>,
}

impl ProverSetup {
    /// Register every family of `program`'s config and build its verifying
    /// key: every circuit, the setup columns' commitments and the identity
    /// that digests them, held to the key's own load rules
    /// (`docs/spec/proof.md` §7.2) before it is returned.
    pub fn new(program: Program) -> Result<ProverSetup, ProverError> {
        let families = register(&program.config)?;
        let code_version = program.tables.code_version;
        let circuits: Vec<FamilyCircuit> = families.iter().map(|f| f.circuit.clone()).collect();
        let pcs = pcs::Setup::shared();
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
            prefix: None,
        };
        vk.check().map_err(ProverError::Key)?;
        Ok(ProverSetup {
            program,
            families,
            vk,
            setup_openers,
            prefix: None,
        })
    }

    /// W's setup (`docs/spec/proof.md` §10.5): Akita-G's two fixed
    /// setup-prefix columns committed (`docs/spec/pcs.md` §9.1), their
    /// commitment the key's prefix group.
    pub fn with_prefix(mut self) -> ProverSetup {
        let setup = self.vk.pcs.prefix();
        let columns = pcs::prefix_columns(setup, SETUP_VARS);
        let refs: Vec<&MultilinearPoly> = columns.iter().collect();
        let shape = pcs::Shape {
            num_vars: SETUP_VARS as u32 - 1,
            columns: vec![2],
        };
        let root = shape.root().expect("the prefix's shape has a root level");
        let opener = pcs::commit(setup, &root, &Source::Columns(&refs));
        self.vk.prefix = Some(opener.commitment.clone());
        self.prefix = Some(opener);
        self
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
            .then(|| pcs::commit(self.vk.pcs.prefix(), &root, &Source::Columns(&columns)))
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

/// [`global_commit_of`] and, in the same pass over the positions, every
/// batch's boundary state, the runs of `K`, and the statement's end
/// (`verifier_core::global_commit_bounded`): the streaming prover's way into
/// it, once pass 1 has fixed the statement (`docs/spec/streaming.md` §2).
pub(crate) fn global_commit_bounded_of(
    vk: &VerifyingKey,
    statement: PublicInputs,
    layer: u32,
) -> (GlobalCommitState, verifier_core::Boundaries) {
    let (global, boundaries) =
        verifier_core::global_commit_bounded(vk, &statement, layer, constants::K);
    (global_state(statement, global), boundaries)
}

/// The state every shard's proof starts from, of the global transcript run
/// over `statement`.
fn global_state(
    statement: PublicInputs,
    global: verifier_core::GlobalTranscript,
) -> GlobalCommitState {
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

/// A shard after its GKR proof: what its proof and its opening need but its
/// columns, and the live shard transcript, whose digest is the shard digest.
pub(crate) struct ShardGkr {
    pub(crate) family: FamilyId,
    pub(crate) index: u32,
    pub(crate) witness_commitment: Commitment,
    pub(crate) outputs: Vec<Fp2>,
    pub(crate) gkr: GkrProof,
    /// The base claims' one point.
    pub(crate) point: Vec<Fp2>,
    pub(crate) transcript: Transcript,
}

impl ProvingContext<'_> {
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
        let suite = self.global.transcript.suite();
        let (mut t, g, beta) = shard_transcript(suite, self.global.digest, family, index, witness);
        let challenges = shard_challenges(
            &reg.circuit,
            index,
            &self.global.statement.windows,
            &self.global.memory_challenges,
            g,
            beta,
        );
        let (outputs, gkr, replay_from) = {
            let values = forward(artifact, base, &challenges);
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
        ShardGkr {
            family,
            index,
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
            global_digest: self.global.digest,
            witness_commitment,
            outputs,
            gkr,
        };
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
        .filter(|n| (1..=constants::K).contains(n))
        .and_then(|n| start.checked_add(n))
        .expect("an opening batch holds 1 to K shards");
    let order = statement_shards(&ctx.setup.vk.config, &ctx.global.statement);
    assert!(
        order
            .get(start as usize..end as usize)
            .is_some_and(|range| range.iter().zip(&shards).all(|(at, s)| *at == s.shard())),
        "open_batch: the shards are not the statement's at [{start}, {end})"
    );
    let digests: Vec<Digest> = shards.iter().map(|s| s.digest).collect();
    let suite = ctx.global.transcript.suite();
    let mut t = batch_transcript(suite, ctx.global.digest, start, end, &digests);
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
    // The suite picks the opening, as the verifier's step 11 does, and W's
    // opens its prefix group at its record's setup claim.
    let setup = ctx.setup.vk.pcs.prefix();
    let opening = match suite {
        Suite::A64 => pcs::open(&mut t, setup, &openers),
        Suite::P2BN254 => {
            let statement = &ctx.global.statement;
            let record = ctx.setup.prefix.as_ref().map(|_| {
                Record::read(&statement.input, &statement.output)
                    .expect("W's statement is a record")
            });
            let prefix = ctx.setup.prefix.as_ref().zip(record.as_ref());
            let prefix = prefix.map(|(opener, r)| (opener, &r.claim));
            pcs::open_g::<SETUP_VARS>(&mut t, setup, &openers, prefix)
        }
    };
    let batch = OpeningBatch {
        start,
        end,
        opening,
    };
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

/// A test hook: internal, and public only for the tamper harness and
/// `prover`'s own tests.
///
/// [`prove_shard`] over columns the caller supplies — the honest ones from
/// [`shard_columns`], or a tampered copy — with the shard held for its
/// opening batch, and the shard transcript's event log, which ends with the
/// GKR pass. The prover checks nothing about them: a wrong column makes a
/// proof the verifier refuses, a wrong `M` column one whose opening fails
/// against the statement's commitment.
#[doc(hidden)]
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
}
