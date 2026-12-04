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
    read_commitment, read_gkr, runs_of, statement_shards, write_commitment, write_gkr, BlockProof,
    OpeningBatch, ProgramIdentity, PublicInputs, ShardProof, MAX_BATCH_SHARDS,
};

#[cfg(feature = "debug-info")]
use crate::debug;
use crate::eager::Eager;
use crate::{
    commitment_of, global_commit_phase, open_batch, shard_columns, statement_inputs,
    GlobalCommitState, ProverError, ProverSetup, ProvingContext, ShardGkr,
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
/// the requested `K` cuts its statement into (`docs/spec/streaming.md` §6): its
/// caller's choice, on a retry. The batch transcripts read the batches'
/// ranges, which `PostOpening` holds with the `K` that cut them; nothing
/// before them reads `K`, so every choice keeps the shard proofs and the GKR
/// passes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Resume {
    /// Keep openings that are `K`'s batches, whatever `K` recorded them, and
    /// refuse any other, `ProverError::Archive`, as a section that does not
    /// decode is refused: the default.
    #[default]
    Refuse,
    /// Keep openings that decode and are `K`'s batches, and empty any other
    /// section, one that does not decode among them, with the final section,
    /// every batch opened again under `K` from `PostGkr`, one at a time in
    /// batch order. It never needs `PostOpening` to decode.
    Rebuild,
}

/// What a resumed archive's openings come to.
#[derive(Debug, PartialEq, Eq)]
enum Reopen {
    /// Kept: `K`'s batches.
    Keep,
    /// Dropped with the final section, every batch opened again under `K`:
    /// [`Resume::Rebuild`].
    Rebuild,
}

/// What `resume` makes of an archive's `PostOpening` section, `held` its
/// batches' ranges as it decodes, or the refusal of a section that does not
/// decode, against `runs`, the runs of `K` the statement is cut into
/// (`docs/spec/streaming.md` §6).
fn resumed_batches(
    held: Result<Vec<[u32; 2]>, ProverError>,
    runs: &[[u32; 2]],
    resume: Resume,
) -> Result<Reopen, ProverError> {
    match (resume, held) {
        (Resume::Refuse, Ok(ranges)) if ranges == runs => Ok(Reopen::Keep),
        (Resume::Refuse, Ok(_)) => Err(ProverError::Archive(format!(
            "{:?}: its batches are not the runs of K the statement is cut into",
            Phase::PostOpening
        ))),
        (Resume::Refuse, Err(e)) => Err(e),
        (Resume::Rebuild, Ok(ranges)) if ranges == runs => Ok(Reopen::Keep),
        (Resume::Rebuild, _) => Ok(Reopen::Rebuild),
    }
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
/// `start` and `end` as `u32`s and the opening as a length-prefixed byte
/// string.
fn encode_openings(w: &mut Writer, openings: &[OpeningBatch]) {
    verifier_core::write_openings(w, openings);
}

/// [`encode_openings`]' inverse, an opening's bytes read whole by its own
/// reader, as `BlockProof::from_bytes` reads them.
fn decode_openings(r: &mut Reader) -> Read<Vec<OpeningBatch>> {
    verifier_core::read_openings(r)
}

/// The first four bytes of a `PostOpening` section (`docs/spec/streaming.md`
/// §6): `u32::MAX`. The layout before recorded cuts began with its proofs'
/// count, one a statement shard, and a statement of at most
/// `MAX_STATEMENT_ROWS` rows at heights of at least the height menu's least
/// has at most `2^20` shards: no section of it begins with this.
const OPENED_MARKER: u32 = u32::MAX;

/// The version of the layout [`OPENED_MARKER`] begins, after it: 2, `K`, then
/// the proofs and the batches. 1, the cut's layout, and every layout before
/// it, is refused.
const OPENED_VERSION: u32 = 2;

/// The most shards a statement has.
const MOST_SHARDS: u64 =
    verifier_core::MAX_STATEMENT_ROWS / constants::family::HEIGHT_MENU[0] as u64;

const _: () = assert!(OPENED_MARKER as u64 > MOST_SHARDS);

/// `PostOpening`: the marker and the layout's version, the `K` its batches
/// were cut by, every shard's proof, then every opening batch.
fn encode_opened(k: u32, proofs: &[ShardProof], openings: &[OpeningBatch]) -> Vec<u8> {
    let mut w = Writer::new();
    w.u32(OPENED_MARKER);
    w.u32(OPENED_VERSION);
    w.u32(k);
    encode_proofs(&mut w, proofs);
    encode_openings(&mut w, openings);
    w.bytes
}

/// A `PostOpening` section as read: its `K`, its proofs and its batches.
type Section = (u32, Vec<ShardProof>, Vec<OpeningBatch>);

/// [`encode_opened`]'s inverse. A section without the marker, of another
/// version, or whose `K` is not from 1 to `MAX_BATCH_SHARDS` does not decode,
/// nor one with a byte too many or too few (`docs/spec/streaming.md` §6).
fn decode_opened(bytes: &[u8]) -> Read<Section> {
    let mut r = Reader::new(bytes);
    if r.u32()? != OPENED_MARKER {
        return Err("it does not begin with the marker: a layout before 2");
    }
    if r.u32()? != OPENED_VERSION {
        return Err("its layout's version is not 2");
    }
    let k = r.u32()?;
    if !(1..=MAX_BATCH_SHARDS).contains(&k) {
        return Err("its K is not 1 to MAX_BATCH_SHARDS");
    }
    let proofs = decode_proofs(&mut r)?;
    let openings = decode_openings(&mut r)?;
    r.finish()?;
    Ok((k, proofs, openings))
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
/// finishes to the same bytes as an uninterrupted run at the same `k`, the
/// statement's runs of `K` the post-opening phase opens
/// (`docs/spec/streaming.md` §2, §6), which the streaming path opens too.
///
/// **The statement is the streaming run's**: its order the order the
/// streaming run hands its shards over in, which the archive's execution
/// fixes (`statement_inputs`, `docs/spec/streaming.md` §6).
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
/// `setup`'s key and at `k`**, one outside 1 to `MAX_BATCH_SHARDS`
/// refused before any work too, `ProverError::Batch`. An archive resumes only
/// at the layer and under the key it was begun with (`docs/spec/streaming.md`
/// §6): its `PostCommit` records the layer G1 absorbed and the key's identity
/// G5 absorbed, and one begun at another layer or under another key, or whose
/// statement breaks the occurrence rule under the key's config — an archive
/// of a layout before 2 among them — is refused, `ProverError::Archive`,
/// before any later section is read.
///
/// **Its openings resume as `resume` says.** Its `PostOpening` holds the
/// batches the batch transcripts read and the `K` that cut them.
/// [`Resume::Refuse`] keeps them where they are `k`'s runs and refuses them
/// where not, `ProverError::Archive`; [`Resume::Rebuild`] keeps them where
/// they decode and are `k`'s runs, and otherwise empties `PostOpening` and
/// `Final` and opens every batch again at `k` from `PostGkr`, which reads no
/// `K`. An archive that holds no openings opens at `k` whatever `resume`
/// says. So the same `k` and `layer` finish to the same bytes.
pub fn advance(
    setup: &ProverSetup,
    archive: &mut TraceArchive,
    until: Phase,
    k: u32,
    resume: Resume,
    layer: u32,
) -> Result<(), ProverError> {
    crate::check_layer(layer)?;
    crate::streaming::check_batch(k, 1)?;
    if until == Phase::PostExecution {
        return Ok(());
    }
    // PostCommit, held to the layer and the key it was begun under, and its
    // statement to the occurrence rule under the key's config.
    let begun = Begun {
        layer,
        identity: setup.vk.identity,
    };
    let global = match archive.content(Phase::PostCommit) {
        Some(bytes) => {
            let global = resume_global(bytes, begun)?;
            let statement = &global.statement;
            let config = &setup.vk.config;
            if statement.shard_counts.len() != config.families.len() {
                return Err(ProverError::Archive(format!(
                    "{:?}: its statement has not one shard count per config family",
                    Phase::PostCommit
                )));
            }
            verifier_core::check_order(config, &statement.shard_counts, &statement.order)
                .map_err(archive_error(Phase::PostCommit))?;
            global
        }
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
    let shards = statement_shards(&setup.vk.config, &ctx.global.statement);
    let n = u32::try_from(shards.len()).expect("a statement has fewer than 2^32 positions");
    let runs = runs_of(n, k);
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
    // A batch's opening over shards whose GKR passes are done: each shard's
    // columns rebuilt from the archive and its `M` and `W` commitments'
    // openers recomputed from them, in parallel; its proof its GKR pass's;
    // then the batch opened, its columns dropped with it.
    let open = |archive: &TraceArchive, start: u32, gkrs: Vec<ShardGkr>| -> Opened {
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
        Ok((proofs, open_batch(&ctx, start, held).0))
    };
    let mut opened_early: Option<(Vec<ShardProof>, Vec<OpeningBatch>, Instant)> = None;
    let gkrs = match archive.content(Phase::PostGkr) {
        Some(bytes) => decode_gkrs(bytes).map_err(archive_error(Phase::PostGkr))?,
        None => {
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
                let batches: Eager<ShardGkr, Opened> = Eager::new(runs.clone(), shards.len());
                let open_here = |start: u32, gkrs: Vec<ShardGkr>| open(read_only, start, gkrs);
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
    // one batch at a time in batch order, at `k` (`docs/spec/streaming.md`
    // §2, §6). Held, they are what `resume` makes of them: kept as `k`'s
    // runs, refused, or dropped with the final section and made again now at
    // `k`, a section that does not decode among them.
    let held = match archive.content(Phase::PostOpening) {
        Some(bytes) => {
            let section = decode_opened(bytes).map_err(archive_error(Phase::PostOpening));
            let ranges = section
                .as_ref()
                .map_err(Clone::clone)
                .map(|(_, _, openings)| {
                    openings
                        .iter()
                        .map(|o| [o.start, o.end])
                        .collect::<Vec<_>>()
                });
            match resumed_batches(ranges, &runs, resume)? {
                Reopen::Keep => {
                    let (_, proofs, openings) = section?;
                    Some((proofs, openings))
                }
                Reopen::Rebuild => {
                    dlog!(
                        Phase,
                        "apogee block    openings rebuilt held={} runs={}",
                        section
                            .as_ref()
                            .map_or("undecoded".to_string(), |(.., o)| o.len().to_string()),
                        runs.len()
                    );
                    archive
                        .truncate(Phase::PostOpening)
                        .map_err(ProverError::Archive)?;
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
                    let since = Instant::now();
                    let read_only: &TraceArchive = archive;
                    let mut gkrs = gkrs.into_iter();
                    let mut proofs = Vec::with_capacity(shards.len());
                    let mut openings = Vec::new();
                    for &[start, end] in &runs {
                        let shards: Vec<ShardGkr> =
                            gkrs.by_ref().take((end - start) as usize).collect();
                        let (batch_proofs, opening) = open(read_only, start, shards)?;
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
            let content = encode_opened(k, &proofs, &openings);
            fill(archive, Phase::PostOpening, content, since.elapsed())?;
            (proofs, openings)
        }
    };
    if until == Phase::PostOpening {
        return Ok(());
    }

    // Final: the statement pass 1 fixed is the block's whole, its roots in
    // its shards' proofs.
    if archive.content(Phase::Final).is_none() {
        let since = Instant::now();
        let content = encode_final(&ctx.global.statement, &proofs, &openings);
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
/// over the statement in the streaming run's order, every shard proved from
/// its own forked transcript, every run of `k` opened in its own, and the five
/// phase sections left in `archive`, so a killed run resumes to the same
/// bytes, only under the key and `layer` it was begun with, its openings of
/// another `K` refused or rebuilt as `resume` says ([`advance`]); a final
/// section whose block `BlockProof::shape` refuses is refused,
/// `ProverError::Archive`. At the same `k` and `layer` the block is the
/// streaming path's over the same execution, byte for byte.
///
/// The window families run no cycles, so `plan` counts 0 for each; their
/// shards — exactly one `INIT_TEARDOWN`, one `ZERO_WINDOWS` per touched
/// window, one of each public window, one per advice window — are the
/// statement's, `docs/spec/memory.md` §3 and `docs/spec/streaming.md` §4.
pub fn prove_block(
    setup: &ProverSetup,
    archive: &mut TraceArchive,
    plan: &ShardPlan,
    k: u32,
    resume: Resume,
    layer: u32,
) -> Result<BlockProof, ProverError> {
    crate::check_layer(layer)?;
    crate::streaming::check_batch(k, 1)?;
    debug_only!(debug::banner("prove_block"));
    dlog!(
        Phase,
        "apogee block    begin families={} plan={:?} k={k}",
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
    advance(setup, archive, Phase::Final, k, resume, layer)?;
    let (statement, shards, openings) = finish(archive)?;
    let block = BlockProof {
        config: setup.vk.config.clone(),
        statement,
        shards,
        openings,
    };
    // This run's final section is the statement's shards in statement order,
    // its batches the runs of `k`; an imported one may not be, and is refused
    // as what it is rather than by a panic (`docs/spec/streaming.md` §6).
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
    use verifier_core::{BoundaryFinals, VmConfig};

    fn global() -> GlobalCommitState {
        let statement = PublicInputs {
            input: vec![1],
            output: vec![],
            exit_status: 0,
            shard_counts: vec![1, 1, 0],
            order: vec![3, 7],
            windows: vec![],
            boundary: BoundaryFinals {
                reg_ts: [0; 32],
                pc_ts: 4,
                reg_values: [0; 31],
            },
            memory_commitments: vec![verifier_core::Commitment(vec![vec![Fp::ONE; 16]; 2]); 2],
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

    /// The post-commit section reads back exactly what it wrote, its
    /// statement's order with it, and nothing longer or shorter: a resumed
    /// archive is refused, not half-read.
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

    /// A statement's three shards, in statement order: two add/sub shards
    /// the execution filled, then `INIT_TEARDOWN`'s at exit.
    fn three() -> Vec<(u32, u32)> {
        use constants::family;
        vec![
            (family::ADD_SUB_LUI_AUIPC, 0),
            (family::ADD_SUB_LUI_AUIPC, 1),
            (family::INIT_TEARDOWN, 0),
        ]
    }

    /// A stand-in proof of each shard of `shards`, in order: its family and
    /// index, and nothing a proof is checked by.
    fn stand_ins(shards: &[(u32, u32)]) -> Vec<ShardProof> {
        shards
            .iter()
            .map(|&(family, shard_index)| ShardProof {
                family,
                shard_index,
                ts_window: verifier_core::TRIVIAL_TS_WINDOW,
                global_digest: Fp2::from(Fp::from_u64(5)),
                witness_commitment: verifier_core::Commitment(vec![vec![Fp::ONE; 2]]),
                outputs: vec![Fp2::from(Fp::from_u64(7)); 2],
                gkr: verifier_core::GkrProof { layers: Vec::new() },
            })
            .collect()
    }

    /// Opening batches of `ranges` with empty openings: what the sections'
    /// encoding of `openings` carries, whatever an opening holds.
    fn ranged(ranges: &[[u32; 2]]) -> Vec<OpeningBatch> {
        ranges
            .iter()
            .map(|&[start, end]| OpeningBatch {
                start,
                end,
                opening: verifier_core::Opening::default(),
            })
            .collect()
    }

    /// **`PostOpening` is layout 2** (`docs/spec/streaming.md` §6): the
    /// marker, the version 2, `K`, the proofs, the batches, read back
    /// exactly; a section without the marker — the layouts before recorded
    /// cuts — of version 1, the cut's, or of a `K` outside 1 to
    /// `MAX_BATCH_SHARDS` does not decode, nor one a byte too long or short.
    #[test]
    fn the_post_opening_section_is_layout_2() {
        let proofs = stand_ins(&three());
        let openings = ranged(&[[0, 2], [2, 3]]);
        let bytes = encode_opened(2, &proofs, &openings);
        assert_eq!(bytes[..4], u32::MAX.to_le_bytes());
        assert_eq!(bytes[4..8], 2u32.to_le_bytes());
        assert_eq!(bytes[8..12], 2u32.to_le_bytes());
        assert_eq!(
            decode_opened(&bytes),
            Ok((2, proofs.clone(), openings.clone()))
        );
        let mut long = bytes.clone();
        long.push(0);
        assert!(decode_opened(&long).is_err(), "a trailing byte");
        assert!(
            decode_opened(&bytes[..bytes.len() - 1]).is_err(),
            "a byte short"
        );

        // The layout before recorded cuts: its proofs' count first.
        let mut before = Writer::new();
        encode_proofs(&mut before, &proofs);
        encode_openings(&mut before, &openings);
        assert_eq!(
            decode_opened(&before.bytes),
            Err("it does not begin with the marker: a layout before 2")
        );
        // Version 1, the cut's layout.
        let mut one = bytes.clone();
        one[4..8].copy_from_slice(&1u32.to_le_bytes());
        assert_eq!(decode_opened(&one), Err("its layout's version is not 2"));
        for k in [0, MAX_BATCH_SHARDS + 1] {
            let mut bad = bytes.clone();
            bad[8..12].copy_from_slice(&k.to_le_bytes());
            assert_eq!(
                decode_opened(&bad),
                Err("its K is not 1 to MAX_BATCH_SHARDS"),
                "K = {k}"
            );
        }
    }

    /// **A retry's openings** (`docs/spec/streaming.md` §6): `Refuse` keeps
    /// openings that are `K`'s runs, whatever `K` recorded them, and refuses
    /// any other or a section that does not decode; `Rebuild` keeps them
    /// where they decode and are `K`'s runs, and rebuilds anything else.
    #[test]
    fn a_retry_refuses_keeps_or_rebuilds_another_ks_openings() {
        let runs = runs_of(3, 2);
        let undecoded = || Err(ProverError::Archive("PostOpening: garbled".into()));
        assert_eq!(
            resumed_batches(Ok(runs.clone()), &runs, Resume::Refuse),
            Ok(Reopen::Keep)
        );
        assert_eq!(
            resumed_batches(Ok(runs_of(3, 1)), &runs, Resume::Refuse),
            Err(ProverError::Archive(
                "PostOpening: its batches are not the runs of K the statement is cut into".into()
            ))
        );
        assert_eq!(
            resumed_batches(undecoded(), &runs, Resume::Refuse),
            Err(ProverError::Archive("PostOpening: garbled".into()))
        );
        assert_eq!(
            resumed_batches(Ok(runs.clone()), &runs, Resume::Rebuild),
            Ok(Reopen::Keep)
        );
        assert_eq!(
            resumed_batches(Ok(runs_of(3, 3)), &runs, Resume::Rebuild),
            Ok(Reopen::Rebuild)
        );
        assert_eq!(
            resumed_batches(undecoded(), &runs, Resume::Rebuild),
            Ok(Reopen::Rebuild)
        );
        // Another `K` that cuts the statement the same way keeps them: the
        // batches, not the number, are what the transcripts read.
        assert_eq!(
            resumed_batches(Ok(runs_of(3, 4)), &runs_of(3, 3), Resume::Refuse),
            Ok(Reopen::Keep)
        );
    }

    /// The post-GKR and final sections refuse a trailing byte, and the final
    /// one reads back its opening batches.
    #[test]
    fn the_later_sections_refuse_trailing_bytes() {
        let mut gkrs = encode_gkrs(&[]);
        assert!(decode_gkrs(&gkrs).unwrap().is_empty());
        gkrs.push(0);
        assert!(decode_gkrs(&gkrs).is_err());
        let g = global();
        let batches = ranged(&[[0, 1], [1, 2]]);
        let mut last = encode_final(&g.statement, &[], &batches);
        let (public, proofs, openings) = decode_final(&last).expect("the final section decodes");
        assert_eq!((public, proofs.len(), openings), (g.statement, 0, batches));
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
        let batches = ranged(&[[0, 1], [1, 2]]);
        let block = BlockProof {
            config: VmConfig {
                families: vec![],
                bytecode_size_words: 0,
            },
            statement: g.statement,
            shards: vec![],
            openings: batches.clone(),
        };
        let mut w = Writer::new();
        encode_openings(&mut w, &block.openings);
        assert!(block.to_bytes().ends_with(&w.bytes));
        let mut r = Reader::new(&w.bytes);
        assert_eq!(decode_openings(&mut r), Ok(batches));
        assert_eq!(r.finish(), Ok(()));
    }

    /// A config of four families, one shard of each: `INIT_TEARDOWN`'s,
    /// `ADD_SUB_LUI_AUIPC`'s at `2^20` and the two public windows', its counts
    /// in config order.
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
    /// of a setup than its key's config and identity before it proves
    /// anything, so a call refused before any work refuses over this one.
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

    /// An archive of `empty_archive()`'s execution whose `PostCommit` holds
    /// `statement`, begun as `begun()`.
    fn committed(statement: PublicInputs) -> TraceArchive {
        let mut archive = empty_archive();
        let mut g = global();
        g.statement = statement;
        archive
            .fill(
                Phase::PostCommit,
                encode_global(begun(), &g),
                PhaseTiming { wall_nanos: 1 },
            )
            .expect("PostCommit fills after the execution");
        archive
    }

    /// **An archive of a layout before 2 is refused at `PostCommit`**
    /// (`docs/spec/streaming.md` §6), before any section after it is read:
    /// its statement has no order, and read as one its window list stands
    /// where the order does, which the occurrence rule refuses; and so is a
    /// statement whose order breaks the rule. A `K` outside 1 to
    /// `MAX_BATCH_SHARDS` is refused before any work.
    #[test]
    fn a_statement_that_breaks_the_occurrence_rule_is_refused_at_post_commit() {
        let (config, counts) = four();
        let setup = standin(config);
        let statement = |order: Vec<u32>| PublicInputs {
            input: vec![],
            output: vec![],
            exit_status: 0,
            shard_counts: counts.clone(),
            order,
            windows: vec![],
            boundary: global().statement.boundary,
            memory_commitments: vec![],
        };
        use constants::family;
        let good = vec![
            family::ADD_SUB_LUI_AUIPC,
            family::INIT_TEARDOWN,
            family::PUBLIC_INPUT,
            family::PUBLIC_OUTPUT,
        ];
        // Resumed to `PostCommit` alone, a statement that keeps the rule is
        // read back; one that does not is refused.
        let mut ok = committed(statement(good.clone()));
        assert_eq!(
            advance(&setup, &mut ok, Phase::PostCommit, 2, Resume::Refuse, 3),
            Ok(())
        );
        for (order, why) in [
            (
                good[..3].to_vec(),
                "the order has not one entry per shard the counts give",
            ),
            (
                vec![family::BITWISE, good[1], good[2], good[3]],
                "an order entry is not a family of the config",
            ),
            (
                vec![good[0], good[0], good[2], good[3]],
                "a family does not occur in the order exactly its count",
            ),
        ] {
            let mut archive = committed(statement(order));
            assert_eq!(
                advance(&setup, &mut archive, Phase::Final, 2, Resume::Refuse, 3),
                Err(ProverError::Archive(format!("PostCommit: {why}")))
            );
        }
        // The layout before 2 wrote no order: its window list, of no entry
        // here, stands where the order does, and its memory commitments'
        // count after it.
        let old = statement(Vec::new());
        let mut archive = committed(old);
        assert_eq!(
            advance(&setup, &mut archive, Phase::Final, 2, Resume::Refuse, 3),
            Err(ProverError::Archive(
                "PostCommit: the order has not one entry per shard the counts give".into()
            ))
        );
        for k in [0, MAX_BATCH_SHARDS + 1] {
            assert!(matches!(
                advance(
                    &setup,
                    &mut empty_archive(),
                    Phase::Final,
                    k,
                    Resume::Refuse,
                    0
                ),
                Err(ProverError::Batch(_))
            ));
        }
    }
}
