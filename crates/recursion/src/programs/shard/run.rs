//! A batch's shards run natively, `docs/spec/recursion.md` §6.2: each call's
//! data laid out from the shard proofs and the statement as the plan lays it
//! out (§6.5), and a runner over one ledger in the `BATCH` phase.
//!
//! [`plan`] refuses, with `verify_shard_local`'s class, a proof the program
//! cannot read: one of another shape than its circuit's (step 6, after steps
//! 4 and 5 as the native order has them), or naming another shard than its
//! position's. Everything else is the programs' to accept or refuse.

use constants::guest_memory::ADVICE_ORIGIN;
use constants::memory::TS_BITS;
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::{Digest as LaneDigest, RATE};
use verifier_core::{
    commitment_digest, opening_shape, public_io_words, shard_window, statement_shards,
    GlobalChallenges, Kind, PublicInputs, ShardProof, VerifyError, VerifyingKey, ZERO_DIGEST,
};

use super::{
    piece_words, public as public_window, shard, shard_end, stage, words, Batch, Left, Pending,
    Shape, Shard,
};
use crate::builder::{Builder, Ledger, LANE_BYTES};
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{native_lanes, Record};
use verifier_core::FamilyCircuit;

/// Bulk pieces of a string's walk: `8·2^j` lanes, at most this many, as
/// `OPEN`'s `STRING` cuts a string.
pub const PIECE_MAX: usize = 256;

/// One call: its program and parameters but the batch sponge's position,
/// which the batch blob carries, and its data as raw lanes. `SHARD_END`
/// reads only the pending state its `SHARD` left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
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
    /// The program's name, as a refusal reports it.
    pub fn name(&self, at: u8) -> String {
        match self {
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

fn ext(x: Fp2) -> [u64; 2] {
    [x.c0.to_u64(), x.c1.to_u64()]
}

/// The data of a `SHARD` call for `proof` at its position: the module's
/// layout, `d_M` and `d_S` the statement's and the key's digests. Refuses,
/// as `verify_shard_local` does, a proof of another shape than `c`'s: as
/// step 4 or 5 where those fail first, else as step 6.
pub fn shard_data(
    c: &FamilyCircuit,
    proof: &ShardProof,
    public: &PublicInputs,
    glob: &GlobalChallenges,
    d_m: &LaneDigest,
    d_s: &LaneDigest,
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
        let [start, end] = proof.ts_window;
        if start > end || end > 1 << TS_BITS {
            return Err(super::TIME_WINDOW);
        }
        if glob.digest != proof.global_digest {
            return Err(super::SEED);
        }
        return Err(e);
    }

    let mut out = vec![u64::from(proof.shard_index)];
    if c.family == constants::family::ZERO_WINDOWS {
        let w = shard_window(
            c.family,
            proof.shard_index,
            &public.windows,
            artifact.trace_vars,
        )
        .expect("a ZERO_WINDOWS shard has a window");
        out.push(w.into());
    }
    out.extend(ext(proof.global_digest));
    out.extend(proof.ts_window);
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
    out.extend(d_m.iter().map(|x| x.to_u64()));
    out.extend(d_s.iter().map(|x| x.to_u64()));
    if let Some((string, ..)) = public_window(c.family) {
        let bytes = string_of(public, string);
        out.push(bytes.len() as u64);
    }
    Ok(out)
}

fn string_of(public: &PublicInputs, string: u64) -> &[u8] {
    match string {
        super::INPUT_STRING => &public.input,
        _ => &public.output,
    }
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

/// The calls of the shards `proofs`, at positions `start` on, under `vk`
/// and `public` whose global phase is `glob`: one `SHARD` and its
/// `SHARD_END` each, a public window's followed by its `WORDS`. `public` is a statement
/// `derive_global_phase` accepts under `vk`; anything else may panic.
pub fn plan(
    vk: &VerifyingKey,
    public: &PublicInputs,
    glob: &GlobalChallenges,
    proofs: &[ShardProof],
    start: u32,
) -> Result<Vec<Step>, VerifyError> {
    let shards = statement_shards(&vk.config, public);
    let mut steps = Vec::new();
    for (i, proof) in proofs.iter().enumerate() {
        let position = start as usize + i;
        if shards.get(position) != Some(&(proof.family, proof.shard_index)) {
            return Err(VerifyError::Malformed(
                "the proof names a shard the statement does not have",
            ));
        }
        let j = vk
            .config
            .families
            .iter()
            .position(|(f, _)| *f == proof.family)
            .expect("a statement shard's family is a config family");
        let circuit = vk.circuits[j].clone();
        let d_m = commitment_digest(
            tags::MEMORY_COMMITMENT,
            &public.memory_commitments[position],
        );
        let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j]);
        let data = shard_data(&circuit, proof, public, glob, &d_m, &d_s)?;
        let walk = public_window(circuit.family);
        steps.push(Step::Shard {
            circuit: Box::new(circuit),
            data,
        });
        steps.push(Step::ShardEnd);
        if let Some((string, ..)) = walk {
            steps.extend(words_steps(string, string_of(public, string)));
        }
    }
    Ok(steps)
}

/// The batch blob as `BATCH_BEGIN` leaves it for `[a, b)` of the block of
/// `identity` under `glob`, its chain at `h_a`, both its start and its
/// cursor: the shards' stage, `s = a`, products 1, no claim, no string, no
/// walk, and the batch transcript after O1 (`docs/spec/proof.md` §5.2).
pub fn begin(
    identity: &LaneDigest,
    glob: &GlobalChallenges,
    [a, b]: [u32; 2],
    h_a: &LaneDigest,
) -> Vec<Fp> {
    let mut native = Native::new(Tape::default());
    let saved = native
        .call("O1", ADVICE_ORIGIN, |n| {
            let mut sp = n.fresh();
            let lanes = [
                glob.digest.c0,
                glob.digest.c1,
                Fp::from_u64(a.into()),
                Fp::from_u64(b.into()),
            ]
            .map(Fp2::from);
            n.append_scalars(&mut sp, tags::OPENING_BATCH, &lanes);
            n.save(sp)
        })
        .expect("O1 asserts nothing");
    let u = |x: u64| Fp::from_u64(x);
    let mut out = vec![u(stage::SHARDS), u(a.into()), u(b.into()), u(a.into())];
    out.extend_from_slice(identity);
    for x in glob.memory.iter().chain([&glob.digest]) {
        out.extend([x.c0, x.c1]);
    }
    out.extend_from_slice(h_a);
    out.extend_from_slice(h_a);
    out.extend([Fp::ONE, Fp::ZERO, Fp::ONE, Fp::ZERO]);
    out.extend_from_slice(&ZERO_DIGEST);
    out.extend([Fp::ZERO; crate::programs::opening::generic::RUNNING_LANES]);
    out.extend([Fp::ZERO; 2 * (1 + RATE)]);
    out.extend_from_slice(&ZERO_DIGEST);
    out.push(u(saved.absorbed.into()));
    out.extend(saved.lanes.iter().map(|x| x.c0));
    assert_eq!(out.len(), Batch::<()>::LANES);
    out
}

/// A claim chain's link, natively: `seal(LINK, χ ++ [s, κ, d_M, d_W, d_S, u,
/// values])`, `κ` the shard's kind's four lanes (`Kind::lanes`), `u` and the
/// values two lanes each. `GROUP(𝔰, g)`'s consumer chain is held to the chain
/// these make (§3.5, §5.1 item 4).
pub fn claim_link(
    chain: &LaneDigest,
    s: u32,
    kind: &Kind,
    [d_m, d_w, d_s]: [&LaneDigest; 3],
    point: &[Fp2],
    values: &[Fp2],
) -> LaneDigest {
    let mut lanes = chain.to_vec();
    lanes.push(Fp::from_u64(s.into()));
    lanes.extend(kind.lanes());
    for d in [d_m, d_w, d_s] {
        lanes.extend_from_slice(d);
    }
    for x in point.iter().chain(values) {
        lanes.extend([x.c0, x.c1]);
    }
    verifier_core::seal(seal::LINK, &lanes)
}

/// `SHARD`, `SHARD_END` and `WORDS` over one ledger in the `BATCH` phase,
/// natively.
pub struct Runner {
    pub native: Native,
    pub ledger: Ledger,
    /// `R`, as the last call left it.
    pub record: Record<Fp>,
    /// The batch blob `R.batch` seals.
    pub batch: Vec<Fp>,
    /// The pending blob `B.pending` seals, empty when none is.
    pub pending: Vec<Fp>,
    /// A public window's walk blob, from its `SHARD` until its `SHARD_END`
    /// leaves its seal pending.
    pub walk: Vec<Fp>,
    /// The calls run.
    pub calls: usize,
}

impl Runner {
    /// A ledger in the `BATCH` phase over the batch blob `batch`: `R` holds
    /// its seal, and `Σ` at `LEDGER_IN` is `R`'s.
    pub fn new(ledger: Ledger, batch: Vec<Fp>) -> Runner {
        let record = Record {
            phase: Fp::from_u64(phase::BATCH),
            node: ZERO_DIGEST,
            ctx: [ZERO_DIGEST; 2],
            batch: verifier_core::seal(seal::BATCH, &batch),
        };
        let mut native = Native::new(Tape::default());
        let sigma = verifier_core::seal(seal::LEDGER, &record.lanes());
        for (j, &x) in sigma.iter().enumerate() {
            native.poke_lane(ledger.input + LANE_BYTES * j as u32, x);
        }
        Runner {
            native,
            ledger,
            record,
            batch,
            pending: Vec::new(),
            walk: Vec::new(),
            calls: 0,
        }
    }

    /// The batch blob, as values.
    pub fn blob(&self) -> Batch<Fp2> {
        Batch::from_lanes(&self.batch)
    }

    /// The batch sponge's position, which picks a `SHARD_END` call's
    /// variant.
    pub fn at(&self) -> u8 {
        u8::try_from(self.batch[Batch::<()>::LANES - 1 - transcript::WIDTH].to_u64())
            .expect("a carried position is at most 8")
    }

    /// One call: `step`'s program over `R`, the blobs it reads and its data.
    /// A `SHARD` call returns what it computed.
    pub fn step(&mut self, step: &Step) -> Result<Option<Shard<Fp2>>, Fail> {
        self.step_at(step, None)
    }

    /// [`Runner::step`], a `SHARD_END` call at the position `at` where
    /// given: the variant a prover who picks another runs.
    pub fn step_at(&mut self, step: &Step, at: Option<u8>) -> Result<Option<Shard<Fp2>>, Fail> {
        let mut advice: Vec<u64> = self.record.lanes().iter().map(|x| x.to_u64()).collect();
        advice.extend(self.batch.iter().map(|x| x.to_u64()));
        match step {
            Step::Shard { data, .. } => advice.extend_from_slice(data),
            Step::ShardEnd => advice.extend(self.pending.iter().map(|x| x.to_u64())),
            Step::Words { words, .. } => {
                advice.extend(self.pending.iter().map(|x| x.to_u64()));
                advice.extend_from_slice(words);
            }
        }
        let tape = self.native.tape_mut();
        tape.advice = advice.iter().flat_map(|x| x.to_le_bytes()).collect();
        tape.dp = ADVICE_ORIGIN;

        let ledger = self.ledger;
        let at = at.unwrap_or_else(|| self.at());
        let (left, computed): (Left<Fp2>, Option<Shard<Fp2>>) =
            self.native
                .call(step.name(at), ADVICE_ORIGIN, |b| match step {
                    Step::Shard { circuit, .. } => {
                        let s = shard(b, &ledger, circuit);
                        (s.left.clone(), Some(s))
                    }
                    Step::ShardEnd => (shard_end(b, &ledger, at), None),
                    Step::Words {
                        string,
                        lanes,
                        last,
                        ..
                    } => (words(b, &ledger, *string, *lanes, *last), None),
                })?;
        self.calls += 1;
        // FLIP: LEDGER_OUT to LEDGER_IN.
        for j in 0..RATE as u32 {
            let x = self.native.peek_lane(ledger.output + LANE_BYTES * j);
            self.native
                .poke_lane(ledger.input + LANE_BYTES * j, Fp::from_u64(x));
        }
        self.record = left.record.map(|v| {
            assert_eq!(v.c1, Fp::ZERO, "a record's lanes are base values");
            v.c0
        });
        self.batch = native_lanes(&left.batch);
        self.pending = left
            .pending
            .as_deref()
            .map(native_lanes)
            .unwrap_or_default();
        if let Some(s) = &computed {
            self.walk = s.walk.as_deref().map(native_lanes).unwrap_or_default();
        }
        if matches!(step, Step::ShardEnd) {
            self.pending = std::mem::take(&mut self.walk);
        }
        Ok(computed)
    }

    /// Every step in order: what each `SHARD` computed.
    pub fn run(&mut self, steps: &[Step]) -> Result<Vec<Shard<Fp2>>, Fail> {
        let mut out = Vec::new();
        for step in steps {
            if let Some(s) = self.step(step)? {
                out.push(s);
            }
        }
        Ok(out)
    }
}

/// Why a batch's shards were not accepted: the plan could not lay them out,
/// or a call refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    Plan(VerifyError),
    Call(Fail),
}

impl Refusal {
    /// The class: `verify_shard_local`'s, which the plan and the programs
    /// both name.
    pub fn class(&self) -> &VerifyError {
        match self {
            Refusal::Plan(class) => class,
            Refusal::Call(fail) => &fail.class,
        }
    }
}

/// The shards `proofs` of the batch `[start, start + len)` of `public` under
/// `vk`, planned and run natively from `BATCH_BEGIN`'s blob over `glob`, its
/// chain at `h_a`: the batch blob they leave, and what each `SHARD`
/// computed.
pub fn shards(
    ledger: Ledger,
    vk: &VerifyingKey,
    public: &PublicInputs,
    glob: &GlobalChallenges,
    proofs: &[ShardProof],
    start: u32,
    h_a: &LaneDigest,
) -> Result<(Batch<Fp2>, Vec<Shard<Fp2>>), Refusal> {
    let steps = plan(vk, public, glob, proofs, start).map_err(Refusal::Plan)?;
    let end = start + u32::try_from(proofs.len()).expect("a batch is at most 256 shards");
    let mut runner = Runner::new(ledger, begin(&vk.identity.0, glob, [start, end], h_a));
    let computed = runner.run(&steps).map_err(Refusal::Call)?;
    Ok((runner.blob(), computed))
}

/// The pending blob, as values, of a runner mid-walk: none between a
/// `SHARD` and its `SHARD_END`, whose pending state is not a walk's.
pub fn pending(runner: &Runner) -> Option<Pending<Fp2>> {
    (runner.pending.len() == Pending::<()>::LANES).then(|| Pending::from_lanes(&runner.pending))
}
