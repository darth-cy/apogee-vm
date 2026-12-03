//! The prover's phase snapshots and resume, `docs/spec/streaming.md` §6:
//! the trace archive's four later sections, their schemas, and `advance`,
//! which fills them in order and reads back whatever an imported archive
//! already holds, keeping or rebuilding its openings as its caller chooses.

use std::time::{Duration, Instant};

use gkr::BaseLayer;
use rayon::prelude::*;
use trace::{plan_shards, Phase, PhaseTiming, ShardPlan, TraceArchive};
use transcript::{Transcript, TranscriptSnapshot};
use verifier_core::wire::{Read, Reader, Writer};
use verifier_core::{
    read_commitment, read_gkr, statement_shards, write_commitment, write_gkr, BatchShape,
    BlockProof, Kind, OpeningBatch, ProgramIdentity, PublicInputs, ShardProof, MAX_BATCH_SHARDS,
};

#[cfg(feature = "debug-info")]
use crate::debug;
use crate::eager::Eager;
use crate::{
    commitment_of, global_commit_phase, open_batch, public_inputs, shard_columns, statement_inputs,
    BatchCut, GlobalCommitState, PlannedBatch, ProverError, ProverSetup, ProvingContext, ShardGkr,
};

/// A transcript snapshot's fixed size under `postcard`, its wire form
/// (`docs/spec/transcript.md` §3).
const SNAPSHOT_BYTES: usize = 130;

fn write_snapshot(w: &mut Writer, s: &TranscriptSnapshot) {
    let mut buf = [0u8; SNAPSHOT_BYTES];
    let used = postcard::to_slice(s, &mut buf)
        .expect("a transcript snapshot fits its fixed size")
        .len();
    assert_eq!(
        used, SNAPSHOT_BYTES,
        "a transcript snapshot is {SNAPSHOT_BYTES} bytes"
    );
    w.raw(&buf);
}

fn read_snapshot(r: &mut Reader) -> Read<TranscriptSnapshot> {
    postcard::from_bytes(r.take(SNAPSHOT_BYTES)?)
        .map_err(|_| "a transcript snapshot does not decode")
}

// ---------------------------------------------------------------------------
// The four sections
// ---------------------------------------------------------------------------

/// What a `PostCommit` section was begun under, and a run that resumes it
/// must be under too (`docs/spec/streaming.md` §6): the two messages of the
/// global transcript its statement does not carry, G1's layer and G5's
/// identity, which binds G2's config and the rest of the key
/// (`docs/spec/proof.md` §2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Begun {
    layer: u32,
    identity: ProgramIdentity,
}

/// `PostCommit`: the layer and the key's identity it was begun under, the
/// statement, the global transcript, the five memory challenges, the
/// digest.
fn encode_global(begun: Begun, g: &GlobalCommitState) -> Vec<u8> {
    let mut w = Writer::new();
    w.u32(begun.layer);
    w.raw(&begun.identity.to_bytes());
    w.bytes(&g.statement.to_bytes());
    write_snapshot(&mut w, &g.transcript);
    for c in &g.memory_challenges {
        w.fp2(*c);
    }
    w.fp2(g.digest);
    w.bytes
}

fn decode_global(bytes: &[u8]) -> Read<(Begun, GlobalCommitState)> {
    let mut r = Reader::new(bytes);
    let layer = r.u32()?;
    let identity = ProgramIdentity::from_bytes(r.take(64)?.try_into().expect("64 bytes"))
        .ok_or("a field element is not canonical")?;
    let statement = PublicInputs::from_bytes(r.bytes()?)?;
    let transcript = read_snapshot(&mut r)?;
    let memory_challenges = [r.fp2()?, r.fp2()?, r.fp2()?, r.fp2()?, r.fp2()?];
    let digest = r.fp2()?;
    r.finish()?;
    let global = GlobalCommitState {
        statement,
        transcript,
        memory_challenges,
        digest,
    };
    Ok((Begun { layer, identity }, global))
}

/// The global commit state an archive's `PostCommit` holds, where it was
/// begun as `want` is (`docs/spec/streaming.md` §6): at the layer G1 absorbs
/// and under the key G5 absorbs. A section begun at another layer or under
/// another key is refused, `ProverError::Archive`, before any section after
/// it is read: its transcript is another's, and a block resumed from it is
/// refused at the layer and under the key its caller asked for.
fn resume_global(bytes: &[u8], want: Begun) -> Result<GlobalCommitState, ProverError> {
    let (begun, global) = decode_global(bytes).map_err(archive_error(Phase::PostCommit))?;
    if begun.layer != want.layer {
        return Err(ProverError::Archive(format!(
            "{:?}: begun at layer {}, resumed at layer {}",
            Phase::PostCommit,
            begun.layer,
            want.layer
        )));
    }
    if begun.identity != want.identity {
        return Err(ProverError::Archive(format!(
            "{:?}: begun under another key than the one resuming it",
            Phase::PostCommit
        )));
    }
    Ok(global)
}

/// What [`advance`] makes of an archive whose openings are not the batches
/// the requested cut plans for its statement (`docs/spec/streaming.md` §6):
/// its caller's choice, on a retry. The archive's openings are the cut's it
/// was opened under, which its `PostOpening` records, or, in the layout
/// before recorded cuts, does not; its shard proofs and GKR passes read no
/// cut, so every choice keeps them. Each reads of `PostOpening` only what it
/// needs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Resume {
    /// Keep openings that are the requested cut's batches, whatever cut
    /// recorded them, and refuse any other, `ProverError::Archive`, writing
    /// nothing, as a section that does not decode is refused: the default.
    #[default]
    Refuse,
    /// Finish under the archive's own cut, the one its openings were made
    /// under: the recorded cut is read first and the statement planned under
    /// it alone, never under the requested cut, and the openings are kept
    /// where they are its batches, the block that cut's; refused where not,
    /// the archive disagreeing with itself. A section of the layout before
    /// recorded cuts has no cut of its own: its openings are kept where they
    /// are the requested cut's batches, and otherwise refused as a section
    /// that predates recorded cuts, which [`Resume::Rebuild`] opens again.
    Archived,
    /// Keep openings that decode and are the requested cut's batches, and
    /// drop any other section, one that does not decode among them, with the
    /// final section, every batch opened again under the requested cut from
    /// `PostGkr`: the block is the requested cut's. It never needs
    /// `PostOpening` to decode.
    Rebuild,
}

/// What a resumed archive's openings come to.
#[derive(Debug, PartialEq, Eq)]
enum Reopen {
    /// Kept: the requested cut's batches, or under [`Resume::Archived`] their
    /// own recorded cut's.
    Keep,
    /// Dropped with the final section, every batch opened again as the
    /// requested cut plans them, these: [`Resume::Rebuild`].
    Rebuild(Vec<PlannedBatch>),
}

/// The refusal of a section of the layout before recorded cuts whose
/// openings are not the requested cut's, under [`Resume::Archived`].
const PREDATES: &str = "it predates recorded cuts, and its batches are not the ones the cut \
                        plans for the statement: Resume::Rebuild opens them again from PostGkr";

/// What `resume` makes of an archive's `PostOpening` section, `held` as it
/// decodes, its recorded cut, `None` in the layout before recorded cuts, and
/// its batches, or the refusal of a section that does not decode
/// (`docs/spec/streaming.md` §6). A batch is its range, its shape and its
/// mask, which its transcript reads, and batches are a plan's where they are
/// its batches in order. Each policy plans what it needs and no more:
/// `requested()` the requested cut's batches for the statement, `own(cut)` a
/// recorded cut's.
///
/// - [`Resume::Refuse`] keeps batches that are `requested()`'s and refuses
///   any other, `ProverError::Archive`, as it refuses a section that does
///   not decode.
/// - [`Resume::Archived`] keeps batches that are `own(cut)`'s for their
///   recorded `cut`, and never plans `requested()` then; it refuses them
///   where they are not, or where `own` refuses. A section that records no
///   cut keeps batches that are `requested()`'s and is refused as predating
///   recorded cuts where they are not; a section that does not decode is
///   refused.
/// - [`Resume::Rebuild`] keeps batches that decode and are `requested()`'s,
///   and rebuilds anything else under `requested()`'s.
///
/// `requested()`'s refusal, a menu that does not fit the statement
/// ([`ProverError::Menu`]), is returned as it is.
fn resumed_batches(
    held: Result<(Option<&BatchCut>, &[OpeningBatch]), ProverError>,
    requested: impl FnOnce() -> Result<Vec<PlannedBatch>, ProverError>,
    own: impl FnOnce(&BatchCut) -> Result<Vec<PlannedBatch>, ProverError>,
    resume: Resume,
) -> Result<Reopen, ProverError> {
    let planned = |openings: &[OpeningBatch], plan: &[PlannedBatch]| {
        openings.len() == plan.len()
            && openings
                .iter()
                .zip(plan)
                .all(|(o, p)| [o.start, o.end] == p.range && o.shape == p.shape)
    };
    let refused = |why: &str| {
        Err(ProverError::Archive(format!(
            "{:?}: {why}",
            Phase::PostOpening
        )))
    };
    let not = |whose: &str| {
        refused(&format!(
            "its batches are not the ones {whose} plans for the statement"
        ))
    };
    match resume {
        Resume::Refuse => {
            let (_, openings) = held?;
            match planned(openings, &requested()?) {
                true => Ok(Reopen::Keep),
                false => not("the cut"),
            }
        }
        Resume::Archived => match held? {
            (Some(cut), openings) => match own(cut) {
                Ok(plan) if planned(openings, &plan) => Ok(Reopen::Keep),
                _ => not("its own cut"),
            },
            (None, openings) => match planned(openings, &requested()?) {
                true => Ok(Reopen::Keep),
                false => refused(PREDATES),
            },
        },
        Resume::Rebuild => {
            let plan = requested()?;
            match held {
                Ok((_, openings)) if planned(openings, &plan) => Ok(Reopen::Keep),
                _ => Ok(Reopen::Rebuild(plan)),
            }
        }
    }
}

/// The cut an archive's openings were made under, as its `PostOpening`
/// records it (`docs/spec/streaming.md` §6): `per` `u32` and `budget` `u64`,
/// then the menu's presence byte and, present, its shapes, each a list of
/// kinds `(v u32, m u32, w u32, s u32)`, a batch shape's positions without
/// their mask byte (`docs/spec/proof.md` §9).
fn write_cut(w: &mut Writer, cut: &BatchCut) {
    w.u32(cut.per);
    w.u64(u64::try_from(cut.budget).expect("a budget is at most 64 bits"));
    w.flag(cut.menu.is_some());
    if let Some(menu) = &cut.menu {
        w.count(menu.len());
        for shape in menu {
            w.count(shape.len());
            for kind in shape {
                w.u32(kind.num_vars);
                for c in kind.columns {
                    w.u32(u32::try_from(c).expect("a kind's column count is a u32"));
                }
            }
        }
    }
}

/// [`write_cut`]'s inverse, refusing what no cut a batch was opened under
/// is: a budget past `usize`, a presence byte but 0 or 1, and any cut
/// [`BatchCut::check`] refuses, the check every entry point holds a caller's
/// cut to before any work (`docs/spec/streaming.md` §2) — a `per` outside 1
/// to `MAX_BATCH_SHARDS`, and a shape of no position, of more than
/// `MAX_BATCH_SHARDS` or with a kind not bounded. A count the bytes left
/// cannot hold, and a `per` or a shape's count the check refuses, are
/// refused before anything is reserved.
fn read_cut(r: &mut Reader) -> Read<BatchCut> {
    let cut = read_cut_fields(r)?;
    cut.check()?;
    Ok(cut)
}

/// The unmarked cut's reading of its cut (`docs/spec/streaming.md` §6):
/// [`read_cut`] with the menu's shapes of no position dropped before the
/// check. The revision that wrote the unmarked cut took a menu holding one
/// beside shapes it planned, and its planner passed over it, as over any
/// shape it did not plan, so the cut it opened its batches under is the menu
/// without it.
fn read_unmarked_cut(r: &mut Reader) -> Read<BatchCut> {
    let mut cut = read_cut_fields(r)?;
    if let Some(menu) = &mut cut.menu {
        menu.retain(|shape| !shape.is_empty());
    }
    cut.check()?;
    Ok(cut)
}

/// A cut as [`write_cut`] writes it, unchecked but for what is refused
/// before anything is reserved ([`read_cut`]).
fn read_cut_fields(r: &mut Reader) -> Read<BatchCut> {
    let per = r.u32()?;
    if !(1..=MAX_BATCH_SHARDS).contains(&per) {
        return Err("a cut's per is not 1 to MAX_BATCH_SHARDS");
    }
    let budget = usize::try_from(r.u64()?).map_err(|_| "a cut's budget is past usize")?;
    let menu = match r.flag()? {
        false => None,
        // A shape is its count at least, a kind four `u32`s.
        true => Some(
            (0..r.count(4)?)
                .map(|_| {
                    let n = r.count(4 * 4)?;
                    if n > MAX_BATCH_SHARDS as usize {
                        return Err("a cut's shape has more than MAX_BATCH_SHARDS positions");
                    }
                    (0..n)
                        .map(|_| {
                            let num_vars = r.u32()?;
                            let columns = [r.u32()? as usize, r.u32()? as usize, r.u32()? as usize];
                            Ok(Kind { num_vars, columns })
                        })
                        .collect()
                })
                .collect::<Read<_>>()?,
        ),
    };
    Ok(BatchCut { per, budget, menu })
}

/// `PostGkr`: one entry per statement shard, in statement order.
fn encode_gkrs(shards: &[ShardGkr]) -> Vec<u8> {
    let mut w = Writer::new();
    w.count(shards.len());
    for s in shards {
        encode_gkr(&mut w, s);
    }
    w.bytes
}

/// One shard's `PostGkr` entry, written when its GKR pass ends: the eager
/// region's openings consume the [`ShardGkr`] before the section is whole.
fn encode_gkr(w: &mut Writer, s: &ShardGkr) {
    w.u32(s.family);
    w.u32(s.index);
    w.u64(s.ts_window[0]);
    w.u64(s.ts_window[1]);
    write_commitment(w, &s.witness_commitment);
    w.fp2s(&s.outputs);
    write_gkr(w, &s.gkr);
    w.fp2s(&s.point);
    write_snapshot(w, &s.transcript.snapshot());
}

fn decode_gkrs(bytes: &[u8]) -> Read<Vec<ShardGkr>> {
    let mut r = Reader::new(bytes);
    let n = r.count(8)?;
    let mut out = Vec::new();
    for _ in 0..n {
        let family = r.u32()?;
        let index = r.u32()?;
        let ts_window = [r.u64()?, r.u64()?];
        let witness_commitment = read_commitment(&mut r)?;
        let outputs = r.fp2s()?;
        let gkr = read_gkr(&mut r)?;
        let point = r.fp2s()?;
        let transcript = Transcript::restore(&read_snapshot(&mut r)?);
        out.push(ShardGkr {
            family,
            index,
            ts_window,
            witness_commitment,
            outputs,
            gkr,
            point,
            transcript,
        });
    }
    r.finish()?;
    Ok(out)
}

/// Every shard's proof, in statement order.
fn encode_proofs(w: &mut Writer, proofs: &[ShardProof]) {
    w.count(proofs.len());
    for p in proofs {
        w.bytes(&p.to_bytes());
    }
}

fn decode_proofs(r: &mut Reader) -> Read<Vec<ShardProof>> {
    let n = r.count(4)?;
    (0..n).map(|_| ShardProof::from_bytes(r.bytes()?)).collect()
}

/// Every opening batch, in order, as `BlockProof::to_bytes` writes its
/// `openings` (`verifier_core::write_openings`): the count, then per batch
/// `start` and `end` as `u32`s, its shape if it has one, and the opening as a
/// length-prefixed byte string.
fn encode_openings(w: &mut Writer, openings: &[OpeningBatch]) {
    verifier_core::write_openings(w, openings);
}

/// [`encode_openings`]' inverse, an opening's bytes read whole by its own
/// reader, as `BlockProof::from_bytes` reads them.
fn decode_openings(r: &mut Reader) -> Read<Vec<OpeningBatch>> {
    verifier_core::read_openings(r)
}

/// The first four bytes of a `PostOpening` section that records its cut
/// (`docs/spec/streaming.md` §6): `u32::MAX`. The layout before recorded
/// cuts begins with its proofs' count, one a statement shard, and a
/// statement of at most `MAX_STATEMENT_ROWS` rows at heights of at least the
/// height menu's least has at most `2^20` shards; the unmarked cut begins
/// with its `per`, at most `MAX_BATCH_SHARDS`: no section of either begins
/// with this.
const OPENED_MARKER: u32 = u32::MAX;

/// The version of the layout [`OPENED_MARKER`] begins, after it: 1, the cut,
/// then the proofs and the batches.
const OPENED_VERSION: u32 = 1;

/// The most shards a statement has.
const MOST_SHARDS: u64 =
    verifier_core::MAX_STATEMENT_ROWS / constants::family::HEIGHT_MENU[0] as u64;

const _: () = assert!(OPENED_MARKER as u64 > MOST_SHARDS && OPENED_MARKER > MAX_BATCH_SHARDS);

// An unmarked section's two readings are told apart by the bytes they
// share (`docs/spec/streaming.md` §6), an argument that needs a statement's
// shards below `2^24`.
const _: () = assert!(MOST_SHARDS < 1 << 24);

/// `PostOpening`: the marker and the layout's version, the cut its batches
/// were opened under, every shard's proof, then every opening batch.
fn encode_opened(cut: &BatchCut, proofs: &[ShardProof], openings: &[OpeningBatch]) -> Vec<u8> {
    let mut w = Writer::new();
    w.u32(OPENED_MARKER);
    w.u32(OPENED_VERSION);
    write_cut(&mut w, cut);
    encode_proofs(&mut w, proofs);
    encode_openings(&mut w, openings);
    w.bytes
}

/// A `PostOpening` section's proofs and batches.
type Rest = (Vec<ShardProof>, Vec<OpeningBatch>);

/// A `PostOpening` section as read: its recorded cut, `None` in the layout
/// before recorded cuts, its proofs and its batches.
type Section = (Option<BatchCut>, Vec<ShardProof>, Vec<OpeningBatch>);

/// [`encode_opened`]'s inverse, which reads the two layouts before it too
/// (`docs/spec/streaming.md` §6), for a statement whose shards are
/// `positions`, in statement order, which only an unmarked section's trial
/// reads. A section that begins with [`OPENED_MARKER`] is the current
/// layout, its cut `Some`, and one of another version is refused. Any other
/// is read by trial ([`by_trial`]): as the layout before recorded cuts, its
/// proofs and batches with no cut, `None`, and as the **unmarked cut**, the
/// current layout without its marker and version, which one revision wrote,
/// its cut `Some`.
fn decode_opened(bytes: &[u8], positions: &[(u32, u32)]) -> Read<Section> {
    if !bytes.starts_with(&OPENED_MARKER.to_le_bytes()) {
        return by_trial(bytes, positions);
    }
    let mut r = Reader::new(bytes);
    r.u32()?;
    if r.u32()? != OPENED_VERSION {
        return Err("its layout's version is not 1");
    }
    let cut = read_cut(&mut r)?;
    let (proofs, openings) = read_rest(&mut r)?;
    Ok((Some(cut), proofs, openings))
}

/// The proofs and batches every layout of `PostOpening` ends with, and
/// nothing after them.
fn read_rest(r: &mut Reader) -> Read<Rest> {
    let proofs = decode_proofs(r)?;
    let openings = decode_openings(r)?;
    r.finish()?;
    Ok((proofs, openings))
}

/// An unmarked `PostOpening` section read by trial
/// (`docs/spec/streaming.md` §6): as the layout before recorded cuts, its
/// proofs and batches, and as the unmarked cut, its cut, which
/// [`read_unmarked_cut`] holds to [`BatchCut::check`] once its menu's empty
/// shapes are dropped, then the same. A reading holds where it consumes the
/// section whole and is the statement's ([`of_statement`]), and
/// [`one_reading`] takes the one that holds.
fn by_trial(bytes: &[u8], positions: &[(u32, u32)]) -> Read<Section> {
    let holds = |(proofs, openings): &Rest| of_statement(positions, proofs, openings);
    let before = read_rest(&mut Reader::new(bytes)).ok().filter(holds);
    let mut r = Reader::new(bytes);
    let unmarked = read_unmarked_cut(&mut r)
        .and_then(|cut| Ok((cut, read_rest(&mut r)?)))
        .ok()
        .filter(|(_, rest)| holds(rest));
    one_reading(before, unmarked)
}

/// Whether `proofs` and `openings` are those of the statement whose shards
/// are `positions`, in statement order, as a run writes them: one proof a
/// shard, each of its shard's family and index, and batches consecutive from
/// position 0 to the last, each nonempty. What an unmarked section's trial
/// holds each reading to (`docs/spec/streaming.md` §6).
fn of_statement(
    positions: &[(u32, u32)],
    proofs: &[ShardProof],
    openings: &[OpeningBatch],
) -> bool {
    let shards = proofs.len() == positions.len()
        && proofs
            .iter()
            .zip(positions)
            .all(|(p, &shard)| (p.family, p.shard_index) == shard);
    let mut next = 0;
    let consecutive = openings.iter().all(|batch| {
        let follows = batch.start == next && batch.end > batch.start;
        next = batch.end;
        follows
    });
    shards && consecutive && next as usize == positions.len()
}

/// An unmarked section that is the statement's in neither layout before the
/// marker.
const NEITHER: &str = "it is unmarked, and the statement's in neither layout before the marker";

/// An unmarked section that is the statement's in both: none is
/// (`docs/spec/streaming.md` §6), and one would be refused.
const BOTH: &str = "it is unmarked, and the statement's in both layouts before the marker";

/// What an unmarked section's trial takes (`docs/spec/streaming.md` §6): the
/// one reading that holds, `before` the layout before recorded cuts', with
/// no cut, or `unmarked` the unmarked cut's, with its own. A section neither
/// holds for does not decode, and nor does one both hold for, which none is.
fn one_reading(before: Option<Rest>, unmarked: Option<(BatchCut, Rest)>) -> Read<Section> {
    match (before, unmarked) {
        (Some((proofs, openings)), None) => Ok((None, proofs, openings)),
        (None, Some((cut, (proofs, openings)))) => Ok((Some(cut), proofs, openings)),
        (None, None) => Err(NEITHER),
        (Some(_), Some(_)) => Err(BOTH),
    }
}

/// `Final`: the complete statement, then every proof, then every opening
/// batch.
fn encode_final(
    public: &PublicInputs,
    proofs: &[ShardProof],
    openings: &[OpeningBatch],
) -> Vec<u8> {
    let mut w = Writer::new();
    w.bytes(&public.to_bytes());
    encode_proofs(&mut w, proofs);
    encode_openings(&mut w, openings);
    w.bytes
}

fn decode_final(bytes: &[u8]) -> Read<(PublicInputs, Vec<ShardProof>, Vec<OpeningBatch>)> {
    let mut r = Reader::new(bytes);
    let public = PublicInputs::from_bytes(r.bytes()?)?;
    let proofs = decode_proofs(&mut r)?;
    let openings = decode_openings(&mut r)?;
    r.finish()?;
    Ok((public, proofs, openings))
}

// ---------------------------------------------------------------------------
// advance
// ---------------------------------------------------------------------------

/// The results of a parallel step, in order, or the **first** of them that
/// failed.
///
/// `collect::<Result<Vec<_>, _>>()` on a parallel iterator returns *some*
/// error when more than one fails, and which one is not deterministic — rayon
/// says so. Every other refusal this prover makes names a cycle or a family,
/// and one that named a different cycle on a different machine would be a
/// diagnostic nobody could reproduce. So the parallel step collects in order
/// and the first failure is picked here, sequentially.
fn first_error<T>(results: Vec<Result<T, ProverError>>) -> Result<Vec<T>, ProverError> {
    results.into_iter().collect()
}

/// One batch's opening as the archived path makes it: its shards' proofs and
/// the batch, or the first column a rebuild refused.
type Opened = Result<(Vec<ShardProof>, OpeningBatch), ProverError>;

fn archive_error(phase: Phase) -> impl Fn(&'static str) -> ProverError {
    move |e| ProverError::Archive(format!("{phase:?}: {e}"))
}

/// The shape batch `start` of `planned` is opened under, if it has one.
fn shape_at(planned: &[PlannedBatch], start: u32) -> Option<BatchShape> {
    planned
        .iter()
        .find(|b| b.range[0] == start)
        .and_then(|b| b.shape.clone())
}

fn fill(
    archive: &mut TraceArchive,
    phase: Phase,
    content: Vec<u8>,
    wall: Duration,
) -> Result<(), ProverError> {
    let timing = PhaseTiming {
        wall_nanos: wall.as_nanos() as u64,
    };
    archive
        .fill(phase, content, timing)
        .map_err(ProverError::Archive)
}

/// Prove the archived execution up to and including phase `until`, filling
/// each later phase of `archive` in order and timing it; a phase `archive`
/// already holds is read back instead of recomputed. **Resume** is
/// `TraceArchive::import` and this: an archive exported after any phase
/// finishes to the same bytes as an uninterrupted run under the same `cut`,
/// the opening batches the post-opening phase opens (`docs/spec/streaming.md`
/// §2), which the streaming path takes too.
///
/// **The openings are eager** where this call makes both the GKR passes and
/// the openings: a batch is opened as soon as its shards' GKR passes are
/// done, by the rayon task whose shard closed it, beside the later shards',
/// one opening at a time (`docs/spec/streaming.md` §6). `PostGkr` is filled
/// when the last GKR pass is done and `PostOpening` when the last opening
/// is, each timed over its own span. An archive that holds `PostGkr` has
/// every batch closed, and opens them one at a time in batch order: the
/// openings at the end, which are the eager ones byte for byte.
///
/// The columns are never stored. A phase that needs them rebuilds them from
/// the post-execution section and `setup`, which is deterministic.
///
/// **The block is proved at `layer`**, the caller's (`docs/spec/proof.md`
/// §2), one above `constants::MAX_LAYER` refused before any work, **under
/// `setup`'s key and `cut`**, one no batch is opened under refused before
/// any work too, `ProverError::Cut` ([`BatchCut::check`]: its whole menu,
/// since `PostOpening` records it). An archive resumes only at the layer
/// and under the key it was begun with (`docs/spec/streaming.md` §6): its
/// `PostCommit` records the layer G1 absorbed and the key's identity G5
/// absorbed, and one begun at another layer or under another key is
/// refused, `ProverError::Archive`, before any later section is read.
///
/// **Its openings resume as `resume` says.** Its `PostOpening` holds the
/// batches the batch transcripts read and the cut they were opened under,
/// or, in the layout before recorded cuts, no cut. [`Resume::Refuse`] keeps
/// them where they are the batches `cut` plans for the statement and
/// refuses them where not, `ProverError::Archive`; [`Resume::Archived`]
/// plans the statement under their recorded cut alone, never under `cut`,
/// and keeps them where they are its batches, the block that cut's; and
/// [`Resume::Rebuild`] keeps them where they decode and are `cut`'s, and
/// otherwise empties `PostOpening` and `Final` and opens every batch again
/// under `cut` from `PostGkr`, which reads no cut. An archive that holds no
/// openings opens under `cut` whatever `resume` says. So the same `cut` and
/// `layer` finish to the same bytes.
pub fn advance(
    setup: &ProverSetup,
    archive: &mut TraceArchive,
    until: Phase,
    cut: BatchCut,
    resume: Resume,
    layer: u32,
) -> Result<(), ProverError> {
    crate::check_layer(layer)?;
    crate::check_cut(&cut)?;
    if until == Phase::PostExecution {
        return Ok(());
    }
    // PostCommit, held to the layer and the key it was begun under.
    let begun = Begun {
        layer,
        identity: setup.vk.identity,
    };
    let global = match archive.content(Phase::PostCommit) {
        Some(bytes) => resume_global(bytes, begun)?,
        None => {
            let since = Instant::now();
            let inputs = statement_inputs(setup, archive)?;
            let global = global_commit_phase(&setup.vk, &inputs, layer);
            let content = encode_global(begun, &global);
            fill(archive, Phase::PostCommit, content, since.elapsed())?;
            global
        }
    };
    if until == Phase::PostCommit {
        return Ok(());
    }
    let ctx = ProvingContext { setup, global };
    let shards = statement_shards(&setup.vk.config, &ctx.global.statement.shard_counts);
    let windows = ctx.global.statement.windows.clone();
    // The base layer of one shard, built inside that shard's own rayon task:
    // no shared state, and the columns are dropped with the task that made
    // them.
    let base =
        |archive: &TraceArchive, (family, index): (u32, u32)| -> Result<BaseLayer, ProverError> {
            let columns = shard_columns(setup, archive, family, index, &windows)?;
            Ok(BaseLayer::new(columns))
        };

    // PostGkr. Shard proving is the block's one parallel step, and it starts
    // only after the global phase has closed: each task forks its transcript
    // from the same global state, builds its own slice of the archive, proves
    // it and drops it, so the shards share no prover state and the schedule
    // cannot reach a challenge. `map` over an indexed parallel iterator
    // collects in order, so the result is statement order whatever the thread
    // count (`docs/spec/streaming.md` §5).
    //
    // Where this call makes the openings too, they are made in the same
    // region, by `docs/spec/streaming.md` §2's rule (§6): a batch is opened
    // as soon as its shards' GKR passes are done, by the task whose shard
    // closed it, beside the later shards', one opening at a time.
    let eagerly = until >= Phase::PostOpening
        && archive.content(Phase::PostGkr).is_none()
        && archive.content(Phase::PostOpening).is_none();
    // The batches `cut` plans for the statement, planned where they are
    // needed: before any shard is proved where this call proves them, a menu
    // no shape fits refused there, and where it opens under `cut`. An
    // archive's openings kept under `Resume::Archived` are their own cut's,
    // and `cut` is never planned for them (`docs/spec/streaming.md` §6).
    let counts = &ctx.global.statement.shard_counts;
    let requested = || setup.statement_batches(counts, &cut);
    // A batch's opening over shards whose GKR passes are done, under the
    // shape it was planned under, if any: each shard's columns rebuilt from
    // the archive and its `M` and `W` commitments' openers recomputed from
    // them, in parallel; its proof its GKR pass's; then the batch opened, its
    // columns dropped with it.
    let open = |archive: &TraceArchive,
                start: u32,
                shape: Option<BatchShape>,
                gkrs: Vec<ShardGkr>|
     -> Opened {
        let proved = first_error(
            gkrs.into_par_iter()
                .map(|gkr| {
                    let base = base(archive, (gkr.family, gkr.index))?;
                    let memory = setup.commit_group(gkr.family, &base, 0);
                    let witness = setup.commit_group(gkr.family, &base, 1);
                    Ok(ctx.proof_part(gkr, base, memory, witness))
                })
                .collect(),
        )?;
        let (proofs, held): (Vec<ShardProof>, Vec<_>) = proved.into_iter().unzip();
        Ok((proofs, open_batch(&ctx, start, shape, held).0))
    };
    let mut opened_early: Option<(Vec<ShardProof>, Vec<OpeningBatch>, Instant)> = None;
    let gkrs = match archive.content(Phase::PostGkr) {
        Some(bytes) => decode_gkrs(bytes).map_err(archive_error(Phase::PostGkr))?,
        None => {
            // The cut, planned once the statement is known and before any
            // shard is proved: under a menu no shape fits, refused here.
            let planned = requested()?;
            let since = Instant::now();
            let read_only: &TraceArchive = archive;
            // **The peak-setting moment of a whole block.** Every shard rayon
            // has started holds its forward pass here — a worker parked in a
            // nested join may start another — so a run that is about to be OOM
            // killed is killed between this line and the one after it, and the
            // `begin` lines with no `done` name the shards that were in flight.
            dlog!(
                Phase,
                "apogee block    gkr region begin shards={} rayon-threads={} openings={}",
                shards.len(),
                rayon::current_num_threads(),
                if eagerly { "eager" } else { "later" }
            );
            let gkr = |(family, index): (u32, u32)| -> Result<ShardGkr, ProverError> {
                let base = base(read_only, (family, index))?;
                let witness = setup.commit_group(family, &base, 1);
                Ok(ctx.gkr_part(family, index, &base, &commitment_of(witness.as_ref())))
            };
            if eagerly {
                // Each task writes its shard's entry of the section before the
                // shard is placed, since the opening that takes the shard
                // consumes it. Nothing is held between the two but the GKR
                // pass's output: the opening rebuilds the columns.
                let batches: Eager<ShardGkr, Opened> =
                    Eager::new(PlannedBatch::ranges(&planned), shards.len());
                let open_here = |start: u32, gkrs: Vec<ShardGkr>| {
                    open(read_only, start, shape_at(&planned, start), gkrs)
                };
                let entries = first_error(
                    shards
                        .par_iter()
                        .enumerate()
                        .map(|(at, &shard)| {
                            let gkr = gkr(shard)?;
                            let mut entry = Writer::new();
                            encode_gkr(&mut entry, &gkr);
                            batches.place(at, gkr, 0, &open_here);
                            Ok(entry.bytes)
                        })
                        .collect(),
                )?;
                dlog!(
                    Phase,
                    "apogee block    gkr region done shards={}",
                    entries.len()
                );
                let (opened, measured) = batches.finish();
                let gkr_done = measured.all_placed.unwrap_or(since);
                let mut content = Writer::new();
                content.count(entries.len());
                for entry in &entries {
                    content.raw(entry);
                }
                fill(
                    archive,
                    Phase::PostGkr,
                    content.bytes,
                    gkr_done.duration_since(since),
                )?;
                let mut proofs = Vec::with_capacity(shards.len());
                let mut openings = Vec::with_capacity(opened.len());
                for batch in opened {
                    let (batch_proofs, opening) = batch?;
                    proofs.extend(batch_proofs);
                    openings.push(opening);
                }
                opened_early = Some((proofs, openings, gkr_done));
                Vec::new()
            } else {
                let gkrs = first_error(shards.par_iter().map(|&shard| gkr(shard)).collect())?;
                dlog!(
                    Phase,
                    "apogee block    gkr region done shards={}",
                    gkrs.len()
                );
                let content = encode_gkrs(&gkrs);
                fill(archive, Phase::PostGkr, content, since.elapsed())?;
                gkrs
            }
        }
    };
    if until == Phase::PostGkr {
        return Ok(());
    }

    // PostOpening. Its openings were made in the region above, or, where the
    // archive held `PostGkr`, every batch is closed and they are made now,
    // one batch at a time in batch order, under the streaming path's cut
    // (`docs/spec/streaming.md` §2, §6). Held, in any layout, they are what
    // `resume` makes of them, reading only what it needs: kept as `cut`'s
    // batches or, under `Resume::Archived`, their own recorded cut's;
    // refused; or dropped with the final section and made again now under
    // `cut`, a section that does not decode among them. An unmarked section
    // is read by trial, as the statement's.
    let mut rebuilt = None;
    let held = match archive.content(Phase::PostOpening) {
        Some(bytes) => {
            let section = decode_opened(bytes, &shards).map_err(archive_error(Phase::PostOpening));
            let decoded = section
                .as_ref()
                .map(|(own, _, openings)| (own.as_ref(), &openings[..]))
                .map_err(Clone::clone);
            let own = |own: &BatchCut| setup.statement_batches(counts, own);
            match resumed_batches(decoded, requested, own, resume)? {
                Reopen::Keep => {
                    let (_, proofs, openings) = section?;
                    Some((proofs, openings))
                }
                Reopen::Rebuild(planned) => {
                    dlog!(
                        Phase,
                        "apogee block    openings rebuilt held={} planned={}",
                        section
                            .as_ref()
                            .map_or("undecoded".to_string(), |(.., o)| o.len().to_string()),
                        planned.len()
                    );
                    archive
                        .truncate(Phase::PostOpening)
                        .map_err(ProverError::Archive)?;
                    rebuilt = Some(planned);
                    None
                }
            }
        }
        None => None,
    };
    let (proofs, openings) = match held {
        Some(kept) => kept,
        None => {
            let (proofs, openings, since) = match opened_early {
                Some(made) => made,
                None => {
                    let planned = match rebuilt {
                        Some(planned) => planned,
                        None => requested()?,
                    };
                    let since = Instant::now();
                    let read_only: &TraceArchive = archive;
                    let mut gkrs = gkrs.into_iter();
                    let mut proofs = Vec::with_capacity(shards.len());
                    let mut openings = Vec::new();
                    for batch in planned {
                        let [start, end] = batch.range;
                        let shards: Vec<ShardGkr> =
                            gkrs.by_ref().take((end - start) as usize).collect();
                        let (batch_proofs, opening) = open(read_only, start, batch.shape, shards)?;
                        proofs.extend(batch_proofs);
                        openings.push(opening);
                    }
                    (proofs, openings, since)
                }
            };
            dlog!(
                Phase,
                "apogee block    openings done shards={} batches={}",
                proofs.len(),
                openings.len()
            );
            let content = encode_opened(&cut, &proofs, &openings);
            fill(archive, Phase::PostOpening, content, since.elapsed())?;
            (proofs, openings)
        }
    };
    if until == Phase::PostOpening {
        return Ok(());
    }

    // Final.
    if archive.content(Phase::Final).is_none() {
        let since = Instant::now();
        let public = public_inputs(&ctx.global, &proofs);
        let content = encode_final(&public, &proofs, &openings);
        fill(archive, Phase::Final, content, since.elapsed())?;
    }
    Ok(())
}

/// Prove one archived execution as a **block**: `docs/spec/streaming.md` §6.
///
/// `plan` is the execution's own shard plan and is checked against the
/// archive's cycle profile — a plan for another execution is refused rather
/// than silently proving a different shard set. The rest is [`advance`] to
/// `Phase::Final` and [`finish`]: the global commit phase once, at `layer`,
/// every shard proved from its own forked transcript, every opening batch of
/// `cut` opened in its own, and the five phase sections left in `archive`, so
/// a killed run resumes to the same bytes, only under the key and `layer` it
/// was begun with, its openings another cut's refused, kept or rebuilt as
/// `resume` says ([`advance`]); a final section whose block
/// `BlockProof::shape` refuses is refused, `ProverError::Archive`. Under the
/// same `cut` and `layer` the block is the streaming path's over the same
/// execution, byte for byte; kept under [`Resume::Archived`], it is the
/// archive's own cut's.
///
/// The window families run no cycles, so `plan` counts 0 for each; their
/// shards — exactly one `INIT_TEARDOWN`, one `ZERO_WINDOWS` per touched
/// window, one of each public window, one per advice window — are the
/// statement's, `docs/spec/memory.md` §3 and `docs/spec/streaming.md` §4.
pub fn prove_block(
    setup: &ProverSetup,
    archive: &mut TraceArchive,
    plan: &ShardPlan,
    cut: BatchCut,
    resume: Resume,
    layer: u32,
) -> Result<BlockProof, ProverError> {
    crate::check_layer(layer)?;
    crate::check_cut(&cut)?;
    debug_only!(debug::banner("prove_block"));
    dlog!(
        Phase,
        "apogee block    begin families={} plan={:?}",
        setup.families.len(),
        plan.shards
    );
    #[cfg(feature = "debug-info")]
    let block_clock = debug::Clock::start();
    let derived = plan_shards(archive.cycle_profile(), &setup.program.config);
    if *plan != derived {
        return Err(ProverError::Trace(format!(
            "the shard plan {:?} is not the archived execution's {:?}",
            plan.shards, derived.shards
        )));
    }
    advance(setup, archive, Phase::Final, cut, resume, layer)?;
    let (statement, shards, openings) = finish(archive)?;
    let block = BlockProof {
        config: setup.vk.config.clone(),
        statement,
        shards,
        openings,
    };
    // This run's final section is the statement's shards in statement order,
    // its batches the cut's; an imported one may not be, and is refused as
    // what it is rather than by a panic (`docs/spec/streaming.md` §6).
    block.shape().map_err(archive_error(Phase::Final))?;
    dlog!(
        Phase,
        "apogee block    done shards={} bytes={} ms={}",
        block.shards.len(),
        block.to_bytes().len(),
        block_clock.ms()
    );
    Ok(block)
}

/// The statement, every shard's proof and every opening batch, from an archive
/// whose final phase is filled.
pub fn finish(
    archive: &TraceArchive,
) -> Result<(PublicInputs, Vec<ShardProof>, Vec<OpeningBatch>), ProverError> {
    let bytes = archive
        .content(Phase::Final)
        .ok_or(ProverError::Archive("the final phase is empty".into()))?;
    decode_final(bytes).map_err(archive_error(Phase::Final))
}

#[cfg(test)]
mod tests {
    use super::*;
    use field::{Fp, Fp2};
    use verifier_core::{BatchShape, BoundaryFinals, Kind, VmConfig};

    fn global() -> GlobalCommitState {
        let statement = PublicInputs {
            input: vec![1],
            output: vec![],
            exit_status: 0,
            shard_counts: vec![1, 1, 0],
            windows: vec![],
            boundary: BoundaryFinals {
                reg_ts: [0; 32],
                pc_ts: 4,
                reg_values: [0; 31],
            },
            memory_commitments: vec![verifier_core::Commitment(vec![vec![Fp::ONE; 16]; 2])],
            memory_roots: vec![],
        };
        let mut t = Transcript::new();
        t.append_scalar(9, Fp::from_u64(3));
        GlobalCommitState {
            statement,
            transcript: t.snapshot(),
            memory_challenges: [1, 2, 3, 4, 5].map(|x| Fp2::from(Fp::from_u64(x))),
            digest: Fp2::from(Fp::from_u64(5)),
        }
    }

    /// The layer and the key a section is begun under, a layer and a key of
    /// no particular run.
    fn begun() -> Begun {
        Begun {
            layer: 3,
            identity: ProgramIdentity(core::array::from_fn(|i| Fp::from_u64(11 + i as u64))),
        }
    }

    /// The post-commit section reads back exactly what it wrote, and nothing
    /// longer or shorter: a resumed archive is refused, not half-read.
    #[test]
    fn the_post_commit_section_is_its_encoding_exactly() {
        let g = global();
        let bytes = encode_global(begun(), &g);
        let (at, back) = decode_global(&bytes).expect("the section decodes");
        assert_eq!(at, begun());
        assert_eq!(back.statement, g.statement);
        assert_eq!(back.transcript, g.transcript);
        assert_eq!(back.memory_challenges, g.memory_challenges);
        assert_eq!(back.digest, g.digest);
        let mut long = bytes.clone();
        long.push(0);
        assert!(decode_global(&long).is_err(), "a trailing byte");
        assert!(
            decode_global(&bytes[..bytes.len() - 1]).is_err(),
            "a byte short"
        );
    }

    /// **A post-commit section resumes only as it was begun**
    /// (`docs/spec/streaming.md` §6): begun at layer 3 under a key, it
    /// resumes there and under it, and is refused, `ProverError::Archive`,
    /// at layers 0, 2, 4 and `MAX_LAYER` and under another key; a section
    /// without the two, the format before them, is refused too.
    #[test]
    fn a_post_commit_section_resumes_only_as_it_was_begun() {
        let g = global();
        let bytes = encode_global(begun(), &g);
        assert_eq!(resume_global(&bytes, begun()), Ok(g));
        for layer in [0, 2, 4, constants::MAX_LAYER] {
            assert_eq!(
                resume_global(&bytes, Begun { layer, ..begun() }),
                Err(ProverError::Archive(format!(
                    "PostCommit: begun at layer 3, resumed at layer {layer}"
                )))
            );
        }
        let mut other = begun();
        other.identity.0[7] = Fp::from_u64(99);
        assert_eq!(
            resume_global(&bytes, other),
            Err(ProverError::Archive(
                "PostCommit: begun under another key than the one resuming it".into()
            ))
        );
        assert!(matches!(
            resume_global(&bytes[4 + 64..], begun()),
            Err(ProverError::Archive(_))
        ));
    }

    /// The plan that is `openings`' batches exactly.
    fn plan(openings: &[OpeningBatch]) -> Vec<PlannedBatch> {
        openings
            .iter()
            .map(|b| PlannedBatch {
                range: [b.start, b.end],
                shape: b.shape.clone(),
            })
            .collect()
    }

    fn small() -> Kind {
        Kind {
            num_vars: 12,
            columns: [3, 0, 0],
        }
    }

    /// A batch shape of `small` kinds under `mask`.
    fn shaped(mask: Vec<bool>) -> Option<BatchShape> {
        Some(BatchShape {
            kinds: vec![small(); mask.len()],
            mask,
        })
    }

    fn refused(whose: &str) -> Result<Reopen, ProverError> {
        Err(ProverError::Archive(format!(
            "PostOpening: its batches are not the ones {whose} plans for the statement"
        )))
    }

    fn predates() -> Result<Reopen, ProverError> {
        Err(ProverError::Archive(format!("PostOpening: {PREDATES}")))
    }

    /// The decision under `resume` over batches `held` that decode, recorded
    /// under a cut whose plan for the statement is `own`, or under none,
    /// `None`, the layout before recorded cuts; the requested cut plans
    /// `requested`.
    fn decided(
        held: &[OpeningBatch],
        requested: &[PlannedBatch],
        own: Option<&[PlannedBatch]>,
        resume: Resume,
    ) -> Result<Reopen, ProverError> {
        let recorded = own.map(|_| BatchCut::DEFAULT);
        resumed_batches(
            Ok((recorded.as_ref(), held)),
            || Ok(requested.to_vec()),
            |_| Ok(own.expect("a recorded cut is planned").to_vec()),
            resume,
        )
    }

    /// A plan no policy may make: the decision reads no more than it needs.
    fn unplanned() -> Result<Vec<PlannedBatch>, ProverError> {
        unreachable!("this policy plans no such cut here")
    }

    /// **A post-opening section's batches are the requested cut's or another
    /// cut's** (`docs/spec/streaming.md` §6): the same ranges in order, each
    /// under the same shape and mask, or not: another range, a batch fewer
    /// or more, a shape where the plan has none or none where it has one,
    /// another mask. The requested cut's are kept under `Refuse` and
    /// `Rebuild` without a look at their own, and under `Archived` where the
    /// section records no cut; the default refuses another's,
    /// `ProverError::Archive`, as `advance` always did.
    #[test]
    fn a_post_opening_section_is_its_cuts_or_another_cuts() {
        let held = batches();
        for resume in [Resume::Refuse, Resume::Rebuild] {
            let cut = BatchCut::DEFAULT;
            for recorded in [Some(&cut), None] {
                let requested = || Ok(plan(&held));
                let kept =
                    resumed_batches(Ok((recorded, &held)), requested, |_| unplanned(), resume);
                assert_eq!(kept, Ok(Reopen::Keep), "{resume:?}, {recorded:?}");
            }
        }
        let requested = || Ok(plan(&held));
        let kept = resumed_batches(
            Ok((None, &held)),
            requested,
            |_| unplanned(),
            Resume::Archived,
        );
        assert_eq!(kept, Ok(Reopen::Keep), "Archived, no recorded cut");
        assert_eq!(Resume::default(), Resume::Refuse);
        let mut moved = plan(&held);
        moved[0].range = [0, 2];
        moved[1].range = [2, 3];
        let one = vec![PlannedBatch {
            range: [0, 3],
            shape: None,
        }];
        let mut more = plan(&held);
        more[1].range = [1, 2];
        more.push(PlannedBatch {
            range: [2, 3],
            shape: None,
        });
        let mut under = plan(&held);
        under[1].shape = shaped(vec![true, true]);
        for cut in [moved, one, more, under] {
            let resumed = decided(&held, &cut, Some(&plan(&held)), Resume::Refuse);
            assert_eq!(resumed, refused("the cut"), "{cut:?}");
        }

        let mut padded = batches();
        padded[1].shape = shaped(vec![true, true, false]);
        let resumed = decided(&padded, &plan(&padded), Some(&[]), Resume::Refuse);
        assert_eq!(resumed, Ok(Reopen::Keep));
        let mut remasked = plan(&padded);
        remasked[1].shape = shaped(vec![true, false, true]);
        let mut bare = plan(&padded);
        bare[1].shape = None;
        for cut in [remasked, bare] {
            let resumed = decided(&padded, &cut, Some(&plan(&padded)), Resume::Refuse);
            assert_eq!(resumed, refused("the cut"), "{cut:?}");
        }
    }

    /// **A retry chooses what another cut's openings come to**
    /// (`docs/spec/streaming.md` §6): an archive opened at two batches,
    /// resumed under a cut of one, is refused by default; kept under
    /// `Archived` where its batches are its own cut's plan, and refused where
    /// they are not, its own cut's batches being the ones it holds whatever
    /// the cut asked, or where its own cut plans nothing for the statement;
    /// and rebuilt under `Rebuild`, under the cut's batches, whatever its own
    /// cut says.
    #[test]
    fn a_retry_refuses_keeps_or_rebuilds_another_cuts_openings() {
        let held = batches();
        let one = vec![PlannedBatch {
            range: [0, 3],
            shape: None,
        }];
        let own = plan(&held);
        assert_eq!(
            decided(&held, &one, Some(&own), Resume::Refuse),
            refused("the cut")
        );
        assert_eq!(
            decided(&held, &one, Some(&own), Resume::Archived),
            Ok(Reopen::Keep)
        );
        for requested in [&one, &own] {
            assert_eq!(
                decided(&held, requested, Some(&one), Resume::Archived),
                refused("its own cut"),
                "an archive whose openings are not its own cut's"
            );
        }
        let menu = || {
            Err(ProverError::Menu {
                position: 0,
                kind: small(),
            })
        };
        let cut = BatchCut::DEFAULT;
        assert_eq!(
            resumed_batches(
                Ok((Some(&cut), &held)),
                unplanned,
                |_| menu(),
                Resume::Archived
            ),
            refused("its own cut"),
            "an archive whose own cut plans no batches for the statement"
        );
        for own in [own, one.clone()] {
            assert_eq!(
                decided(&held, &one, Some(&own), Resume::Rebuild),
                Ok(Reopen::Rebuild(one.clone()))
            );
        }
    }

    /// **An upgrade strands no checkpoint** (`docs/spec/streaming.md` §6). A
    /// section of the layout before recorded cuts has batches and no cut:
    /// each policy keeps them where they are the requested cut's batches;
    /// where not, `Refuse` refuses them, `Archived` refuses them as a section
    /// that predates recorded cuts, and `Rebuild` opens the requested cut's
    /// again. A section that does not decode is refused under `Refuse` and
    /// `Archived` as it was, and under `Rebuild` is opened again too, which
    /// never needed it: no policy looks at a cut it has no use for.
    #[test]
    fn a_section_before_recorded_cuts_is_kept_refused_or_rebuilt() {
        let held = batches();
        let one = vec![PlannedBatch {
            range: [0, 3],
            shape: None,
        }];
        for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
            let requested = || Ok(plan(&held));
            let kept = resumed_batches(Ok((None, &held)), requested, |_| unplanned(), resume);
            assert_eq!(kept, Ok(Reopen::Keep), "{resume:?}");
        }
        let at = |resume| decided(&held, &one, None, resume);
        assert_eq!(at(Resume::Refuse), refused("the cut"));
        assert_eq!(at(Resume::Archived), predates());
        assert_eq!(at(Resume::Rebuild), Ok(Reopen::Rebuild(one.clone())));

        let truncated = ProverError::Archive("PostOpening: truncated".into());
        let undecoded = || Err(truncated.clone());
        for resume in [Resume::Refuse, Resume::Archived] {
            let resumed = resumed_batches(undecoded(), unplanned, |_| unplanned(), resume);
            assert_eq!(resumed, Err(truncated.clone()), "{resume:?}");
        }
        let requested = || Ok(one.clone());
        let resumed = resumed_batches(undecoded(), requested, |_| unplanned(), Resume::Rebuild);
        assert_eq!(resumed, Ok(Reopen::Rebuild(one.clone())));
    }

    /// **`Archived` plans under the archive's own cut alone**
    /// (`docs/spec/streaming.md` §6): where the section records a cut, the
    /// requested cut is never planned, so a requested cut the statement does
    /// not plan under — a budget too small for its first shard, which the
    /// planner refuses as `ProverError::Menu` at position 0 — refuses
    /// nothing, and the archive's batches are kept where they are its own
    /// cut's. `Refuse` and `Rebuild`, which plan under the requested cut,
    /// return its refusal as it is.
    #[test]
    fn archived_plans_under_its_own_cut_alone() {
        let held = batches();
        let own = BatchCut::DEFAULT;
        let menu = ProverError::Menu {
            position: 0,
            kind: small(),
        };
        let kept = resumed_batches(
            Ok((Some(&own), &held)),
            unplanned,
            |cut| {
                assert_eq!(*cut, own, "the recorded cut");
                Ok(plan(&held))
            },
            Resume::Archived,
        );
        assert_eq!(kept, Ok(Reopen::Keep));
        for resume in [Resume::Refuse, Resume::Rebuild] {
            let resumed = resumed_batches(
                Ok((Some(&own), &held)),
                || Err(menu.clone()),
                |_| unplanned(),
                resume,
            );
            assert_eq!(resumed, Err(menu.clone()), "{resume:?}");
        }
    }

    /// **The recorded cut is its encoding exactly** (`docs/spec/streaming.md`
    /// §6): the default cut, `WHOLE`'s budget of `usize::MAX`, a node's cut
    /// of one shape and a leaf's of two read back as they were written, and
    /// a byte too many or too few is refused; so is a `per` of 0 or past
    /// `MAX_BATCH_SHARDS`, a presence byte but 0 or 1, and a shape of more
    /// than `MAX_BATCH_SHARDS` positions. A `PostOpening` section carries it
    /// after the marker and the version, then the bytes of the layout before
    /// recorded cuts exactly, which still reads, as a section with no cut,
    /// of the statement its proofs and batches are; a marked section of
    /// another version does not.
    #[test]
    fn the_recorded_cut_is_its_encoding_exactly() {
        let wide = Kind {
            num_vars: 20,
            columns: [27, 51, 11],
        };
        let node = BatchCut::for_node(vec![small(), wide, small()]);
        let leaf = BatchCut::for_leaf(vec![vec![wide], vec![small(); 3]], BatchCut::DEFAULT);
        let one = BatchCut {
            per: 1,
            budget: 1 << 26,
            menu: Some(Vec::new()),
        };
        let encoded = |cut: &BatchCut| {
            let mut w = Writer::new();
            write_cut(&mut w, cut);
            w.bytes
        };
        let read = |bytes: &[u8]| {
            let mut r = Reader::new(bytes);
            read_cut(&mut r).and_then(|cut| r.finish().map(|()| cut))
        };
        for cut in [BatchCut::DEFAULT, BatchCut::WHOLE, node, leaf, one] {
            let bytes = encoded(&cut);
            assert_eq!(read(&bytes), Ok(cut.clone()), "{cut:?}");
            let mut long = bytes.clone();
            long.push(0);
            assert!(read(&long).is_err(), "{cut:?}: a trailing byte");
            assert!(
                read(&bytes[..bytes.len() - 1]).is_err(),
                "{cut:?}: a byte short"
            );
        }
        for per in [0, MAX_BATCH_SHARDS + 1] {
            let bytes = encoded(&BatchCut {
                per,
                ..BatchCut::DEFAULT
            });
            assert_eq!(
                read(&bytes),
                Err("a cut's per is not 1 to MAX_BATCH_SHARDS")
            );
        }
        let mut flag = encoded(&BatchCut::DEFAULT);
        flag[12] = 2;
        assert_eq!(read(&flag), Err("a presence byte is not 0 or 1"));
        let long = BatchCut::for_node(vec![small(); MAX_BATCH_SHARDS as usize + 1]);
        assert_eq!(
            read(&encoded(&long)),
            Err("a cut's shape has more than MAX_BATCH_SHARDS positions")
        );

        let shards = three();
        let proofs = stand_ins(&shards);
        let section = encode_opened(&BatchCut::WHOLE, &proofs, &batches());
        assert_eq!(
            decode_opened(&section, &shards),
            Ok((Some(BatchCut::WHOLE), proofs.clone(), batches()))
        );
        let mut before = Writer::new();
        encode_proofs(&mut before, &proofs);
        encode_openings(&mut before, &batches());
        let marked = [
            &u32::MAX.to_le_bytes()[..],
            &1u32.to_le_bytes(),
            &encoded(&BatchCut::WHOLE),
            &before.bytes,
        ]
        .concat();
        assert_eq!(
            section, marked,
            "the marker, the version, the cut, the rest"
        );
        assert_eq!(
            decode_opened(&before.bytes, &shards),
            Ok((None, proofs, batches())),
            "a section without its cut, the layout before it"
        );
        let mut long = before.bytes.clone();
        long.push(0);
        assert!(
            decode_opened(&long, &shards).is_err(),
            "the layout before: a trailing byte"
        );
        assert!(
            decode_opened(&before.bytes[..before.bytes.len() - 1], &shards).is_err(),
            "the layout before: a byte short"
        );
        let mut later = section.clone();
        later[4] = 2;
        assert_eq!(
            decode_opened(&later, &shards),
            Err("its layout's version is not 1")
        );
    }

    /// A statement's three shards, in statement order: `INIT_TEARDOWN`'s and
    /// two add/sub shards, what [`batches`] partitions.
    fn three() -> Vec<(u32, u32)> {
        use constants::family;
        vec![
            (family::INIT_TEARDOWN, 0),
            (family::ADD_SUB_LUI_AUIPC, 0),
            (family::ADD_SUB_LUI_AUIPC, 1),
        ]
    }

    /// A stand-in proof of each shard of `shards`, in order: its family and
    /// index, which an unmarked section's trial reads, and nothing a proof
    /// is checked by.
    fn stand_ins(shards: &[(u32, u32)]) -> Vec<ShardProof> {
        shards
            .iter()
            .map(|&(family, shard_index)| ShardProof {
                family,
                shard_index,
                ts_window: verifier_core::TRIVIAL_TS_WINDOW,
                global_digest: Fp2::from(Fp::from_u64(5)),
                witness_commitment: verifier_core::Commitment(vec![vec![Fp::ONE; 2]]),
                outputs: vec![Fp2::from(Fp::from_u64(7))],
                gkr: verifier_core::GkrProof { layers: Vec::new() },
            })
            .collect()
    }

    /// Two opening batches with empty openings: what the sections' encoding of
    /// `openings` carries, whatever an opening holds.
    fn batches() -> Vec<OpeningBatch> {
        [[0, 1], [1, 3]]
            .map(|[start, end]| OpeningBatch {
                start,
                end,
                shape: None,
                opening: verifier_core::Opening::default(),
            })
            .to_vec()
    }

    /// The post-GKR, post-opening and final sections refuse a trailing byte
    /// the same way, and the last two read back their opening batches.
    #[test]
    fn the_later_sections_refuse_trailing_bytes() {
        let mut gkrs = encode_gkrs(&[]);
        assert!(decode_gkrs(&gkrs).unwrap().is_empty());
        gkrs.push(0);
        assert!(decode_gkrs(&gkrs).is_err());
        // A marked section needs no statement: only an unmarked one's trial
        // reads its shards.
        let mut opened = encode_opened(&BatchCut::DEFAULT, &[], &batches());
        let (cut, proofs, openings) =
            decode_opened(&opened, &[]).expect("the post-opening section decodes");
        assert_eq!(
            (cut, proofs.len(), openings),
            (Some(BatchCut::DEFAULT), 0, batches())
        );
        opened.push(0);
        assert!(decode_opened(&opened, &[]).is_err());
        let g = global();
        let mut last = encode_final(&g.statement, &[], &batches());
        let (public, proofs, openings) = decode_final(&last).expect("the final section decodes");
        assert_eq!(
            (public, proofs.len(), openings),
            (g.statement, 0, batches())
        );
        last.push(0);
        assert!(decode_final(&last).is_err());
        assert!(
            decode_final(&last[..last.len() - 2]).is_err(),
            "a byte short"
        );
    }

    /// The sections write the opening batches exactly as a block does: the
    /// bytes after a block's shards are [`encode_openings`]'.
    #[test]
    fn the_sections_encode_the_batches_as_a_block_does() {
        let g = global();
        let block = BlockProof {
            config: verifier_core::VmConfig {
                families: vec![],
                bytecode_size_words: 0,
            },
            statement: g.statement,
            shards: vec![],
            openings: batches(),
        };
        let mut w = Writer::new();
        encode_openings(&mut w, &block.openings);
        assert!(block.to_bytes().ends_with(&w.bytes));
        let mut r = Reader::new(&w.bytes);
        assert_eq!(decode_openings(&mut r), Ok(batches()));
        assert_eq!(r.finish(), Ok(()));
    }

    /// A config of four families, one shard of each: `INIT_TEARDOWN`'s,
    /// `ADD_SUB_LUI_AUIPC`'s at `2^20` and the two public windows', its counts
    /// in config order. A guest that fills one add/sub shard has its
    /// statement.
    fn four() -> (VmConfig, Vec<u32>) {
        use constants::family;
        let config = VmConfig {
            families: vec![
                (family::ADD_SUB_LUI_AUIPC, 1 << 20),
                (family::INIT_TEARDOWN, 1 << 16),
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            ],
            bytecode_size_words: 0,
        };
        (config, vec![1; 4])
    }

    /// A setup of `config` that is no program's: its families registered,
    /// its key's config and its identity `begun()`'s, and nothing else — no
    /// image, no circuit in its key, no setup opener. `advance` reads no more
    /// of a setup until it opens a batch, so it resumes an archive's sections
    /// and plans its batches over this one; and it proves nothing, so a call
    /// that reached any work over it would fail by another refusal.
    fn standin(config: VmConfig) -> ProverSetup {
        ProverSetup {
            program: crate::Program {
                image: loader::ProgramImage {
                    entry: 0,
                    segments: Vec::new(),
                    slot_base: 0,
                    slots: Vec::new(),
                    delegations: Vec::new(),
                    rx: Vec::new(),
                },
                tables: program::DecodedTables {
                    code_version: 0,
                    families: Vec::new(),
                },
                config: config.clone(),
            },
            families: crate::register(&config).expect("every family registers"),
            vk: verifier_core::VerifyingKey {
                code_version: 0,
                config,
                entry_pc: 0,
                identity: begun().identity,
                setup_commitments: Vec::new(),
                circuits: Vec::new(),
                pcs: verifier_core::Setup(std::sync::Arc::from(Vec::new())),
            },
            setup_openers: Vec::new(),
        }
    }

    /// The archive of an execution of no cycle: whatever its later sections
    /// hold is a test's, written by hand.
    fn empty_archive() -> TraceArchive {
        TraceArchive::from_execution(
            trace::FamilyTraces {
                families: Vec::new(),
                delegations: Vec::new(),
            },
            trace::MemoryEventLog::new(),
            trace::CycleProfile {
                counts: Vec::new(),
                whole_calls: Vec::new(),
            },
            trace::IoStreams {
                input: Vec::new(),
                output: Vec::new(),
            },
            Vec::new(),
            PhaseTiming { wall_nanos: 1 },
        )
    }

    /// A recorded cut read back whole: [`read_cut`], then nothing after it.
    fn read_back(cut: &BatchCut) -> Read<BatchCut> {
        let mut w = Writer::new();
        write_cut(&mut w, cut);
        let mut r = Reader::new(&w.bytes);
        read_cut(&mut r).and_then(|cut| r.finish().map(|()| cut))
    }

    /// **A cut is checked before any work, and when it is read back**
    /// (`docs/spec/streaming.md` §2, §6). `BatchCut::check` admits the cuts
    /// the prover makes and refuses a `per` of 0 or past `MAX_BATCH_SHARDS`
    /// and, under a menu, a shape of no position, of more than
    /// `MAX_BATCH_SHARDS` positions or with a kind out of bounds. A usable
    /// shape beside a long one is no excuse: the planner passes over the long
    /// one and plans by the other, but the record holds both. Every entry
    /// point that takes a caller's cut refuses it, `ProverError::Cut`, before
    /// it reads the archive or runs the guest, over a setup of no program;
    /// and the reader holds a recorded cut to the same check, with the same
    /// reason.
    #[test]
    fn a_bad_menu_is_refused_before_any_work_and_when_read_back() {
        let (config, counts) = four();
        let setup = standin(config);
        let usable = setup.statement_kinds(&counts);
        let at = MAX_BATCH_SHARDS as usize;
        let long = vec![usable[1]; at + 1];
        let bad = BatchCut::for_leaf(vec![usable.clone(), long], BatchCut::WHOLE);
        let planned = setup
            .statement_batches(&counts, &bad)
            .expect("the planner passes over the long shape");
        assert_eq!(PlannedBatch::ranges(&planned), [[0, 4]]);

        let admitted = [
            BatchCut::DEFAULT,
            BatchCut::WHOLE,
            BatchCut::for_node(usable.clone()),
            BatchCut::for_leaf(vec![usable.clone(), vec![usable[1]; at]], BatchCut::DEFAULT),
            BatchCut {
                menu: Some(Vec::new()),
                ..BatchCut::DEFAULT
            },
        ];
        for cut in admitted {
            assert_eq!(cut.check(), Ok(()), "{cut:?}");
            assert_eq!(read_back(&cut), Ok(cut.clone()), "{cut:?}");
        }
        let wide = Kind {
            num_vars: 20,
            columns: [verifier_core::MAX_KIND_COLUMNS, 1, 0],
        };
        let short = Kind {
            num_vars: 11,
            columns: [3, 0, 0],
        };
        let positions = "a cut's shape has more than MAX_BATCH_SHARDS positions";
        let refused = [
            (bad.clone(), positions),
            (
                BatchCut {
                    per: 0,
                    ..BatchCut::DEFAULT
                },
                "a cut's per is not 1 to MAX_BATCH_SHARDS",
            ),
            (
                BatchCut {
                    per: MAX_BATCH_SHARDS + 1,
                    ..BatchCut::WHOLE
                },
                "a cut's per is not 1 to MAX_BATCH_SHARDS",
            ),
            (
                BatchCut::for_leaf(vec![usable.clone(), Vec::new()], BatchCut::WHOLE),
                "a cut's shape has no position",
            ),
            (
                BatchCut::for_leaf(vec![usable.clone(), vec![short]], BatchCut::WHOLE),
                "a batch shape's kind has fewer rows than 2^12 or more than 2^22",
            ),
            (
                BatchCut::for_node(vec![usable[0], wide]),
                "a batch shape's kind has more than MAX_KIND_COLUMNS columns",
            ),
        ];
        for (cut, why) in refused {
            assert_eq!(cut.check(), Err(why), "{cut:?}");
            assert_eq!(read_back(&cut), Err(why), "{cut:?}: read back");
        }

        let mut archive = empty_archive();
        let refused = || Err(ProverError::Cut(positions.into()));
        for until in [Phase::PostCommit, Phase::Final] {
            for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
                let advanced = advance(&setup, &mut archive, until, bad.clone(), resume, 0);
                assert_eq!(advanced, refused(), "{until:?}, {resume:?}");
            }
        }
        // Refused before the plan is held to the archive's profile.
        let plan = ShardPlan { shards: Vec::new() };
        let block = prove_block(&setup, &mut archive, &plan, bad.clone(), Resume::Refuse, 0);
        assert_eq!(block.map(|_| ()), refused());
        assert!(
            archive.content(Phase::PostCommit).is_none(),
            "no global phase was committed"
        );
        let io = emulator::GuestIo {
            input: Vec::new(),
            advice: Vec::new(),
        };
        let streamed = crate::prove_block_streaming_batched(&setup, &io, 1, bad, 0);
        assert_eq!(streamed.map(|_| ()), refused());
    }

    /// `plan`'s batches as an archive holds them, each with an empty opening.
    fn opened(plan: &[PlannedBatch]) -> Vec<OpeningBatch> {
        plan.iter()
            .map(|b| OpeningBatch {
                start: b.range[0],
                end: b.range[1],
                shape: b.shape.clone(),
                opening: verifier_core::Opening::default(),
            })
            .collect()
    }

    /// A `PostOpening` section of the layout before recorded cuts: a
    /// stand-in proof of each shard of `shards`, then `openings`.
    fn before(shards: &[(u32, u32)], openings: &[OpeningBatch]) -> Vec<u8> {
        let mut w = Writer::new();
        encode_proofs(&mut w, &stand_ins(shards));
        encode_openings(&mut w, openings);
        w.bytes
    }

    /// The same section in the unmarked cut, recording `cut`: the marked
    /// section without its marker and version.
    fn unmarked(cut: &BatchCut, shards: &[(u32, u32)], openings: &[OpeningBatch]) -> Vec<u8> {
        encode_opened(cut, &stand_ins(shards), openings)[8..].to_vec()
    }

    /// An archive of the statement of `counts` under `setup`'s config,
    /// resumed after its openings: its `PostCommit` begun at layer 0 under
    /// `setup`'s key, a `PostGkr` of no entry, which an archive that keeps
    /// its openings never reads, and `section` as its `PostOpening`.
    fn opened_archive(setup: &ProverSetup, counts: &[u32], section: Vec<u8>) -> TraceArchive {
        let mut g = global();
        g.statement.shard_counts = counts.to_vec();
        let begun = Begun {
            layer: 0,
            identity: setup.vk.identity,
        };
        let at = PhaseTiming { wall_nanos: 1 };
        let mut archive = empty_archive();
        archive
            .fill(Phase::PostCommit, encode_global(begun, &g), at)
            .and_then(|()| archive.fill(Phase::PostGkr, encode_gkrs(&[]), at))
            .and_then(|()| archive.fill(Phase::PostOpening, section, at))
            .expect("the sections fill in order");
        archive
    }

    /// **An upgrade resumes a checkpoint of the layout before recorded cuts**
    /// (`docs/spec/streaming.md` §6), over a setup of no program, which
    /// proves nothing. An archive of four shards whose `PostOpening` is that
    /// layout's, its batches the requested cut's, resumes to `PostOpening`
    /// under every policy and keeps them, the section as it was; under
    /// another cut `Refuse` refuses them and `Archived` refuses them as a
    /// section that predates recorded cuts, writing nothing. `Rebuild` never
    /// needs the section to decode: a section that is truncated, one of the
    /// unmarked cut and one of the layout before, the two of the four shards'
    /// statement, are each emptied with `Final` and opened again from
    /// `PostGkr`, the cut recorded — here for a statement of no shard, whose
    /// rebuild opens no batch — where `Refuse` refuses the first two as not
    /// decoding, the unmarked one the statement's in neither layout.
    #[test]
    fn an_upgrade_resumes_a_checkpoint_of_the_layout_before() {
        let (config, counts) = four();
        let setup = standin(config);
        let cut = BatchCut {
            per: 2,
            ..BatchCut::DEFAULT
        };
        let planned = setup
            .statement_batches(&counts, &cut)
            .expect("the cut plans the statement");
        assert_eq!(PlannedBatch::ranges(&planned), [[0, 1], [1, 3], [3, 4]]);
        let shards = statement_shards(&setup.vk.config, &counts);
        let legacy = before(&shards, &opened(&planned));
        for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
            let mut archive = opened_archive(&setup, &counts, legacy.clone());
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                cut.clone(),
                resume,
                0,
            );
            assert_eq!(resumed, Ok(()), "{resume:?}");
            assert_eq!(
                archive.content(Phase::PostOpening),
                Some(&legacy[..]),
                "{resume:?}: kept as it was"
            );
        }
        let not = "its batches are not the ones the cut plans for the statement";
        for (resume, why) in [(Resume::Refuse, not), (Resume::Archived, PREDATES)] {
            let mut archive = opened_archive(&setup, &counts, legacy.clone());
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                BatchCut::WHOLE,
                resume,
                0,
            );
            let refusal = ProverError::Archive(format!("PostOpening: {why}"));
            assert_eq!(resumed, Err(refusal), "{resume:?}");
            assert_eq!(
                archive.content(Phase::PostOpening),
                Some(&legacy[..]),
                "{resume:?}: nothing written"
            );
        }

        let none = vec![0; counts.len()];
        let truncated = vec![0xff; 7];
        let cut_first = unmarked(&cut, &shards, &opened(&planned));
        let neither = ProverError::Archive(format!("PostOpening: {NEITHER}"));
        for section in [truncated.clone(), cut_first.clone()] {
            let mut archive = opened_archive(&setup, &none, section.clone());
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                cut.clone(),
                Resume::Refuse,
                0,
            );
            assert!(
                matches!(&resumed, Err(ProverError::Archive(_))),
                "{resumed:?}: refused as it does not decode"
            );
            if section == cut_first {
                assert_eq!(resumed, Err(neither.clone()));
            }
            assert_eq!(archive.content(Phase::PostOpening), Some(&section[..]));
        }
        for section in [truncated, cut_first, legacy] {
            let mut archive = opened_archive(&setup, &none, section);
            archive
                .fill(Phase::Final, vec![1, 2, 3], PhaseTiming { wall_nanos: 1 })
                .expect("a final section");
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                cut.clone(),
                Resume::Rebuild,
                0,
            );
            assert_eq!(resumed, Ok(()));
            let rebuilt = encode_opened(&cut, &[], &[]);
            assert_eq!(archive.content(Phase::PostOpening), Some(&rebuilt[..]));
            assert_eq!(
                archive.content(Phase::Final),
                None,
                "the final section emptied"
            );
        }
    }

    /// **`Archived` finishes under the archive's own cut, whatever the cut
    /// asked** (`docs/spec/streaming.md` §6), over a setup of no program. An
    /// archive of four shards opened as one batch under a menu, resumed to
    /// `PostOpening` under the same menu at a budget too small for any of its
    /// shapes — a cut the statement does not plan under, `ProverError::Menu`
    /// at its first shard — keeps its openings under `Archived`, which plans
    /// under the recorded cut alone; `Refuse` and `Rebuild`, which plan under
    /// the cut asked, return its refusal, writing nothing.
    #[test]
    fn archived_finishes_under_its_own_cut_whatever_the_cut_asked() {
        let (config, counts) = four();
        let setup = standin(config);
        let kinds = setup.statement_kinds(&counts);
        let own = BatchCut::for_leaf(vec![kinds.clone()], BatchCut::WHOLE);
        let planned = setup
            .statement_batches(&counts, &own)
            .expect("the menu plans the statement");
        assert_eq!(PlannedBatch::ranges(&planned), [[0, 4]]);
        let tight = BatchCut {
            budget: 1,
            ..own.clone()
        };
        let menu = ProverError::Menu {
            position: 0,
            kind: kinds[0],
        };
        assert_eq!(setup.statement_batches(&counts, &tight), Err(menu.clone()));
        let section = encode_opened(&own, &[], &opened(&planned));
        let mut archive = opened_archive(&setup, &counts, section.clone());
        let resumed = advance(
            &setup,
            &mut archive,
            Phase::PostOpening,
            tight.clone(),
            Resume::Archived,
            0,
        );
        assert_eq!(resumed, Ok(()));
        assert_eq!(archive.content(Phase::PostOpening), Some(&section[..]));
        for resume in [Resume::Refuse, Resume::Rebuild] {
            let mut archive = opened_archive(&setup, &counts, section.clone());
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                tight.clone(),
                resume,
                0,
            );
            assert_eq!(resumed, Err(menu.clone()), "{resume:?}");
            assert_eq!(archive.content(Phase::PostOpening), Some(&section[..]));
        }
    }

    /// The batches of `ranges`, in order, under no shape, each with an empty
    /// opening.
    fn ranged(ranges: &[[u32; 2]]) -> Vec<OpeningBatch> {
        let plan: Vec<PlannedBatch> = ranges
            .iter()
            .map(|&range| PlannedBatch { range, shape: None })
            .collect();
        opened(&plan)
    }

    /// **An unmarked section is read by trial** (`docs/spec/streaming.md`
    /// §6). One section over a statement of four shards, in the three
    /// layouts — marked; the unmarked cut, the marked one without its marker
    /// and version; and the layout before recorded cuts, without its cut too
    /// — reads back as written, its cut recorded in the first two, at two a
    /// batch, under a node's menu and under `WHOLE`, and a byte too many or
    /// too few is refused in each. The bytes the argument that no section
    /// reads both ways reads are what it says. An unmarked section that is
    /// the statement's in neither older layout does not decode: read for
    /// another statement, its proofs out of statement order, a batch skipped
    /// or empty, or, in the unmarked cut, a cut the check refuses.
    #[test]
    fn an_unmarked_section_is_read_by_trial() {
        let (config, counts) = four();
        let shards = statement_shards(&config, &counts);
        let proofs = stand_ins(&shards);
        let batches = ranged(&[[0, 1], [1, 3], [3, 4]]);
        let two = BatchCut {
            per: 2,
            ..BatchCut::DEFAULT
        };
        let node = BatchCut::for_node(vec![small(); 4]);
        let legacy = before(&shards, &batches);
        assert_eq!(
            decode_opened(&legacy, &shards),
            Ok((None, proofs.clone(), batches.clone())),
            "the layout before"
        );
        for cut in [two.clone(), node.clone(), BatchCut::WHOLE] {
            let marked = encode_opened(&cut, &proofs, &batches);
            let cut_first = unmarked(&cut, &shards, &batches);
            assert_eq!(marked[8..], cut_first[..], "{cut:?}");
            for (section, layout) in [(marked, "marked"), (cut_first, "the unmarked cut")] {
                assert_eq!(
                    decode_opened(&section, &shards),
                    Ok((Some(cut.clone()), proofs.clone(), batches.clone())),
                    "{layout}, {cut:?}"
                );
                let mut long = section.clone();
                long.push(0);
                assert!(
                    decode_opened(&long, &shards).is_err(),
                    "{layout}, {cut:?}: a trailing byte"
                );
                assert!(
                    decode_opened(&section[..section.len() - 1], &shards).is_err(),
                    "{layout}, {cut:?}: a byte short"
                );
            }
        }
        let mut long = legacy.clone();
        long.push(0);
        assert_eq!(decode_opened(&long, &shards), Err(NEITHER));
        assert_eq!(
            decode_opened(&legacy[..legacy.len() - 1], &shards),
            Err(NEITHER)
        );

        // §6's argument: the layout before's first proof is position 0's,
        // its index 0 at bytes 12–15, so the unmarked cut would read no menu
        // and a count of a multiple of 2^24 at bytes 13–16; and the unmarked
        // cut puts its presence byte, then its count's low three bytes,
        // where the layout before reads that index: 1 at the low byte under
        // a menu, `2^8·N` without one.
        let word = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().expect("4"));
        assert_eq!(word(&legacy, 12), 0);
        assert_eq!(word(&legacy, 13) % (1 << 24), 0);
        assert_eq!(
            word(&unmarked(&two, &shards, &batches), 12),
            (shards.len() as u32) << 8
        );
        assert_eq!(unmarked(&node, &shards, &batches)[12], 1);

        let mut swapped = shards.clone();
        swapped.swap(1, 2);
        let skipped = ranged(&[[0, 1], [3, 4]]);
        let empty = ranged(&[[0, 1], [1, 1], [1, 3], [3, 4]]);
        // Each: the shards proved, the batches held, the statement read for.
        for (proved, held, statement, what) in [
            (&shards[..], &batches, &shards[..3], "another statement"),
            (&swapped[..], &batches, &shards[..], "proofs out of order"),
            (&shards[..], &skipped, &shards[..], "a batch skipped"),
            (&shards[..], &empty, &shards[..], "a batch empty"),
        ] {
            for section in [unmarked(&two, proved, held), before(proved, held)] {
                assert_eq!(decode_opened(&section, statement), Err(NEITHER), "{what}");
            }
        }
        let unbounded = BatchCut::for_node(vec![Kind {
            num_vars: 11,
            columns: [1, 0, 0],
        }]);
        assert_eq!(
            unbounded.check(),
            Err("a batch shape's kind has fewer rows than 2^12 or more than 2^22")
        );
        assert_eq!(
            decode_opened(&unmarked(&unbounded, &shards, &batches), &shards),
            Err(NEITHER),
            "a cut the check refuses"
        );
    }

    /// **The unmarked cut drops its menu's empty shapes**
    /// (`docs/spec/streaming.md` §6), the review's checkpoint over a setup of
    /// no program, which proves nothing. The revision that wrote the unmarked
    /// cut took a menu of a usable shape and an empty one, and its planner
    /// passed over the empty one. An archive of four shards opened as one
    /// batch under the usable shape, the statement's kinds, its `PostOpening`
    /// in the unmarked cut recording the menu with the empty shape after the
    /// usable one or before it, reads back its cut without the empty shape,
    /// and resumes to `PostOpening` under the menu without it, every policy
    /// keeping its openings, the section as it was. A marked section that
    /// records an empty shape, which no cut the check holds writes, is
    /// refused still.
    #[test]
    fn the_unmarked_cut_drops_its_menus_empty_shapes() {
        let (config, counts) = four();
        let setup = standin(config);
        let shards = statement_shards(&setup.vk.config, &counts);
        let usable = setup.statement_kinds(&counts);
        let cut = BatchCut::for_leaf(vec![usable.clone()], BatchCut::DEFAULT);
        let planned = setup
            .statement_batches(&counts, &cut)
            .expect("the shape plans the statement");
        assert_eq!(PlannedBatch::ranges(&planned), [[0, 4]]);
        for menu in [vec![usable.clone(), Vec::new()], vec![Vec::new(), usable]] {
            let recorded = BatchCut {
                menu: Some(menu),
                ..cut.clone()
            };
            assert_eq!(recorded.check(), Err("a cut's shape has no position"));
            let section = unmarked(&recorded, &shards, &opened(&planned));
            assert_eq!(
                decode_opened(&section, &shards),
                Ok((Some(cut.clone()), stand_ins(&shards), opened(&planned))),
                "{recorded:?}: read back without its empty shape"
            );
            for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
                let mut archive = opened_archive(&setup, &counts, section.clone());
                let resumed = advance(
                    &setup,
                    &mut archive,
                    Phase::PostOpening,
                    cut.clone(),
                    resume,
                    0,
                );
                assert_eq!(resumed, Ok(()), "{recorded:?}, {resume:?}");
                assert_eq!(
                    archive.content(Phase::PostOpening),
                    Some(&section[..]),
                    "{recorded:?}, {resume:?}: the section as it was"
                );
            }
            let marked = encode_opened(&recorded, &stand_ins(&shards), &opened(&planned));
            assert_eq!(
                decode_opened(&marked, &shards),
                Err("a cut's shape has no position"),
                "{recorded:?}: a marked section"
            );
        }
    }

    /// **An unmarked section takes exactly one reading**
    /// (`docs/spec/streaming.md` §6): the layout before's, with no cut, or
    /// the unmarked cut's, with its own. A section neither holds for does not
    /// decode, and nor does one both hold for, which no section is: the
    /// trial refuses it rather than choose.
    #[test]
    fn an_unmarked_section_takes_exactly_one_reading() {
        let shards = three();
        let rest = || (stand_ins(&shards), batches());
        let cut = BatchCut::DEFAULT;
        assert_eq!(
            one_reading(Some(rest()), None),
            Ok((None, stand_ins(&shards), batches()))
        );
        assert_eq!(
            one_reading(None, Some((cut.clone(), rest()))),
            Ok((Some(cut.clone()), stand_ins(&shards), batches()))
        );
        assert_eq!(one_reading(None, None), Err(NEITHER));
        assert_eq!(one_reading(Some(rest()), Some((cut, rest()))), Err(BOTH));
    }

    /// **A checkpoint of the unmarked cut resumes as a marked one does**
    /// (`docs/spec/streaming.md` §6), over a setup of no program, which
    /// proves nothing. An archive of four shards opened at two a batch, its
    /// `PostOpening` in the unmarked cut, resumes to `PostOpening` under that
    /// cut and every policy, keeping its openings. Under `WHOLE`, another
    /// cut, `Refuse` refuses them and `Archived` keeps them, its recorded
    /// cut's batches, where the layout before, which records none, is
    /// refused as predating recorded cuts. One whose recorded cut, at one a
    /// batch, plans other batches than it holds is refused under `Archived`,
    /// as a marked one is. Each leaves the section as it was.
    #[test]
    fn an_unmarked_cut_resumes_as_a_marked_one() {
        let (config, counts) = four();
        let setup = standin(config);
        let two = BatchCut {
            per: 2,
            ..BatchCut::DEFAULT
        };
        let planned = setup
            .statement_batches(&counts, &two)
            .expect("the cut plans the statement");
        let shards = statement_shards(&setup.vk.config, &counts);
        let section = unmarked(&two, &shards, &opened(&planned));
        let resumed = |section: &[u8], cut: &BatchCut, resume: Resume| {
            let mut archive = opened_archive(&setup, &counts, section.to_vec());
            let resumed = advance(
                &setup,
                &mut archive,
                Phase::PostOpening,
                cut.clone(),
                resume,
                0,
            );
            assert_eq!(
                archive.content(Phase::PostOpening),
                Some(section),
                "{resume:?}: the section as it was"
            );
            resumed
        };
        for resume in [Resume::Refuse, Resume::Archived, Resume::Rebuild] {
            assert_eq!(resumed(&section, &two, resume), Ok(()), "{resume:?}");
        }
        let not = |whose: &str| {
            Err(ProverError::Archive(format!(
                "PostOpening: its batches are not the ones {whose} plans for the statement"
            )))
        };
        let whole = BatchCut::WHOLE;
        assert_eq!(resumed(&section, &whole, Resume::Refuse), not("the cut"));
        assert_eq!(resumed(&section, &whole, Resume::Archived), Ok(()));
        let legacy = before(&shards, &opened(&planned));
        assert_eq!(
            resumed(&legacy, &whole, Resume::Archived),
            Err(ProverError::Archive(format!("PostOpening: {PREDATES}")))
        );
        let one = BatchCut {
            per: 1,
            ..BatchCut::DEFAULT
        };
        let misrecorded = unmarked(&one, &shards, &opened(&planned));
        assert_eq!(
            resumed(&misrecorded, &two, Resume::Archived),
            not("its own cut")
        );
        let marked = encode_opened(&one, &stand_ins(&shards), &opened(&planned));
        assert_eq!(
            resumed(&marked, &two, Resume::Archived),
            not("its own cut"),
            "a marked one"
        );
    }
}
