//! A batch's shards run natively, `docs/spec/recursion.md` §6.2: each call's
//! data laid out from the shard proofs and the statement as the plan lays it
//! out (§6.5), and its program ([`exec`]), which the node's run calls over
//! its ledger in the `BATCH` phase (`crate::node::run`).
//!
//! [`plan`] refuses, with `verify_shard_local`'s class, a proof the program
//! cannot read: one of another shape than its circuit's (step 6, after steps
//! 4 and 5 as the native order has them), or naming another shard than its
//! position's. Everything else is the programs' to accept or refuse.

use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::Digest as LaneDigest;
use verifier_core::{
    commitment_digest, key_path, opening_shape, position_window, public_io_words, BoundaryState,
    Commitment, GlobalChallenges, GlobalSponge, PublicInputs, ShardProof, VerifyError,
    VerifyingKey, VmConfig,
};

use super::{
    piece_words, public as public_window, shard, shard_end, statement, words, Batch, Left, Shape,
    Shard, KEY_DEPTH, STRING_AT,
};
use crate::builder::{Builder, Ledger};
use crate::programs::frame::Record;
use verifier_core::FamilyCircuit;

/// Bulk pieces of a string's walk: `8·2^j` lanes, at most this many, as
/// `OPEN`'s `STRING` cuts a string.
pub const PIECE_MAX: usize = 256;

/// One call: its program and parameters but the sponges' positions, which
/// the batch blob carries, and its data as raw lanes. `SHARD_END` reads
/// only the pending state its `SHARD` left, and `SHARD` the pending state
/// its `STATEMENT` left and the cursor beside `B`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Statement {
        ell: usize,
        data: Vec<u64>,
    },
    Shard {
        circuit: Box<FamilyCircuit>,
        data: Vec<u64>,
    },
    ShardEnd,
    Words {
        string: u64,
        lanes: usize,
        words: Vec<u64>,
        last: bool,
    },
}

impl Step {
    /// The program's name, as a refusal reports it: `at` the batch sponge's
    /// position, `g` the global sponge's.
    pub fn name(&self, at: u8, g: u8) -> String {
        match self {
            Step::Statement { ell, .. } => crate::table::names::statement(*ell, g),
            Step::Shard { circuit, .. } => {
                crate::table::names::shard(circuit.family, circuit.artifact.trace_vars)
            }
            Step::ShardEnd => crate::table::names::shard_end(at),
            Step::Words {
                string,
                lanes,
                last,
                ..
            } => crate::table::names::words(*string, *lanes, *last),
        }
    }
}

/// A statement position as a batch's handoff carries it
/// (`docs/spec/orchestration.md` §2): its family, its window and its memory
/// commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Position {
    pub family: u32,
    pub window: u32,
    pub memory: Commitment,
}

/// The positions `[start.position, end)` of `public` under `config`, their
/// windows by the cursor walked from `start`, as the handoff carries them.
pub fn positions(
    config: &VmConfig,
    public: &PublicInputs,
    start: &BoundaryState,
    end: u32,
) -> Vec<Position> {
    let mut counts = start.cursor.counts;
    (start.position..end)
        .map(|p| {
            let family = public.order[p as usize];
            let window = position_window(config, &public.windows, family, counts[family as usize]);
            counts[family as usize] += 1;
            Position {
                family,
                window,
                memory: public.memory_commitments[p as usize].clone(),
            }
        })
        .collect()
}

fn ext(x: Fp2) -> [u64; 2] {
    [x.c0.to_u64(), x.c1.to_u64()]
}

/// The data of a `SHARD` call for `proof` past its pending state and the
/// cursor: `d_S`, the key entry's path, then the proof as the program reads
/// it, and `len` for a public window. Refuses, as `verify_shard_local`
/// does, a proof of another shape than `c`'s: as step 5 where it fails
/// first, else as step 6.
pub fn shard_data(
    c: &FamilyCircuit,
    proof: &ShardProof,
    glob: &GlobalChallenges,
    d_s: &LaneDigest,
    path: &[LaneDigest; KEY_DEPTH],
    len: Option<usize>,
) -> Result<Vec<u64>, VerifyError> {
    let artifact = &c.artifact;
    let shape = Shape::of(artifact);
    let malformed = VerifyError::Malformed;
    let shaped = if !opening_shape(artifact).fits(&proof.witness_commitment, artifact.witness.len())
    {
        Err(malformed(
            "the witness commitment is not the circuit's witness columns' shape",
        ))
    } else if proof.outputs.len() != shape.outputs {
        Err(malformed("the outputs are not the circuit's output map"))
    } else if proof.gkr.layers.len() != shape.rounds.len()
        || proof
            .gkr
            .layers
            .iter()
            .zip(shape.rounds.iter().zip(&shape.claims))
            .any(|(l, (r, n))| l.rounds.len() != *r || l.final_evals.len() != *n)
    {
        Err(malformed("a GKR transition is not its layer's shape"))
    } else {
        Ok(())
    };
    if let Err(e) = shaped {
        if glob.digest != proof.global_digest {
            return Err(super::SEED);
        }
        return Err(e);
    }

    let mut out: Vec<u64> = d_s.iter().map(|x| x.to_u64()).collect();
    out.extend(path.iter().flatten().map(|x| x.to_u64()));
    out.extend(ext(proof.global_digest));
    out.extend(
        proof
            .witness_commitment
            .0
            .iter()
            .flatten()
            .map(|x| x.to_u64()),
    );
    out.extend(proof.outputs.iter().flat_map(|x| ext(*x)));
    for layer in proof.gkr.layers.iter().rev() {
        for g in &layer.rounds {
            out.extend(g.iter().flat_map(|x| ext(*x)));
        }
        out.extend(layer.final_evals.iter().flat_map(|x| ext(*x)));
    }
    if let Some(len) = len {
        out.push(len as u64);
    }
    Ok(out)
}

/// The `WORDS` calls of a public string: bulk pieces of `8·2^j` lanes, at
/// most [`PIECE_MAX`], then the last, below 8; each with the window's
/// payload words its lanes cover. A string longer than its window is the
/// statement's to refuse, before any batch.
pub fn words_steps(string: u64, bytes: &[u8]) -> Vec<Step> {
    let payload = &public_io_words(bytes)[1..];
    let mut lanes = bytes.len().div_ceil(7);
    let (mut at, mut out) = (0usize, Vec::new());
    loop {
        let last = lanes < 8;
        let n = if last {
            lanes
        } else {
            let mut n = PIECE_MAX;
            while n > lanes {
                n /= 2;
            }
            n
        };
        let count = piece_words(n, last);
        // Lane `at` starts at byte 7·at, a 28-byte boundary: word 7·at/4.
        let first = 7 * at / 4;
        out.push(Step::Words {
            string,
            lanes: n,
            words: payload[first..first + count]
                .iter()
                .map(|w| u64::from(*w))
                .collect(),
            last,
        });
        if last {
            return out;
        }
        at += n;
        lanes -= n;
    }
}

/// The calls of the shards `proofs` at `positions`, from the boundary
/// state `start`, under `vk` and `glob`: one `STATEMENT`, its `SHARD` and
/// that `SHARD_END` a position, a public window's followed by its `WORDS`
/// over `input` or `output`. Refuses before any call, with the native
/// verifier's class, a proof that is not its position's shard — of another
/// family, or naming another index than the cursor's — or of another shape
/// than its circuit's.
pub fn plan(
    vk: &VerifyingKey,
    positions: &[Position],
    [input, output]: [&[u8]; 2],
    glob: &GlobalChallenges,
    proofs: &[ShardProof],
    start: &BoundaryState,
) -> Result<Vec<Step>, VerifyError> {
    let not_its = VerifyError::Malformed("the proof names a shard the statement does not have");
    if proofs.len() != positions.len() {
        return Err(not_its);
    }
    let mut counts = start.cursor.counts;
    let mut steps = Vec::new();
    for (proof, position) in proofs.iter().zip(positions) {
        let f = position.family;
        let j = vk
            .config
            .families
            .iter()
            .position(|(g, _)| *g == f)
            .ok_or(not_its)?;
        if proof.family != f || proof.shard_index != counts[f as usize] {
            return Err(not_its);
        }
        counts[f as usize] += 1;
        let lanes: Vec<Fp> = position.memory.0.concat();
        let mut data = vec![u64::from(f), u64::from(position.window)];
        data.extend(lanes.iter().map(|x| x.to_u64()));
        steps.push(Step::Statement {
            ell: lanes.len(),
            data,
        });

        let circuit = vk.circuits[j].clone();
        let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j]);
        let path = key_path(vk, f).expect("a config family has a key slot");
        let walk = public_window(f);
        let string = walk.map(|(string, ..)| match string {
            super::INPUT_STRING => input,
            _ => output,
        });
        let data = shard_data(&circuit, proof, glob, &d_s, &path, string.map(<[u8]>::len))?;
        steps.push(Step::Shard {
            circuit: Box::new(circuit),
            data,
        });
        steps.push(Step::ShardEnd);
        if let (Some((s, ..)), Some(bytes)) = (walk, string) {
            steps.extend(words_steps(s, bytes));
        }
    }
    Ok(steps)
}

/// A global sponge as the batch blob carries it: its position, then its 16
/// lanes.
pub fn sponge_lanes(g: &GlobalSponge) -> Vec<Fp> {
    let mut out = vec![Fp::from_u64(g.at.into())];
    out.extend_from_slice(&g.lanes);
    out
}

/// The batch sponge's position in the batch blob's lanes `batch`.
pub fn batch_at(batch: &[Fp]) -> u8 {
    u8::try_from(batch[Batch::<()>::LANES - 1 - transcript::WIDTH].to_u64())
        .expect("a carried position is at most 8")
}

/// The global sponge's position at `s` in the batch blob's lanes `batch`.
pub fn global_at(batch: &[Fp]) -> u8 {
    u8::try_from(batch[super::G_S_AT].to_u64()).expect("a carried position is at most 8")
}

/// A call's lanes past `R`, as a prover lays them: `B`, then a `STATEMENT`'s
/// data; a `SHARD`'s pending state, the cursor and its data; a
/// `SHARD_END`'s pending state; a `WORDS`' pending blob and its words.
pub fn lay(
    record: &Record<Fp>,
    batch: &[Fp],
    pending: &[Fp],
    cursor: &[Fp],
    step: &Step,
) -> Vec<Fp> {
    let mut out = record.lanes();
    out.extend_from_slice(batch);
    let u = |x: &u64| Fp::from_u64(*x);
    match step {
        Step::Statement { data, .. } => out.extend(data.iter().map(u)),
        Step::Shard { data, .. } => {
            out.extend_from_slice(pending);
            out.extend_from_slice(cursor);
            out.extend(data.iter().map(u));
        }
        Step::ShardEnd => out.extend_from_slice(pending),
        Step::Words { words, .. } => {
            out.extend_from_slice(pending);
            out.extend(words.iter().map(u));
        }
    }
    out
}

/// `step`'s program over the builder: what it left and, for a `SHARD`, what
/// it computed.
pub fn exec<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    step: &Step,
    at: u8,
    g: u8,
) -> (Left<B::V>, Option<Shard<B::V>>) {
    match step {
        Step::Statement { ell, .. } => (statement(b, ledger, *ell, g), None),
        Step::Shard { circuit, .. } => {
            let s = shard(b, ledger, circuit);
            (s.left.clone(), Some(s))
        }
        Step::ShardEnd => (shard_end(b, ledger, at), None),
        Step::Words {
            string,
            lanes,
            last,
            ..
        } => (words(b, ledger, *string, *lanes, *last, STRING_AT), None),
    }
}
