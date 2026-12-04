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
    commitment_digest, key_path, key_root, opening_shape, position_window, public_io_words,
    BoundaryState, Commitment, GlobalChallenges, GlobalSponge, Kind, PublicInputs, ShardProof,
    VerifyError, VerifyingKey, VmConfig, ZERO_DIGEST,
};

use super::{
    piece_words, public as public_window, shard, shard_end, stage, statement, words, Batch, Left,
    Pending, Shape, Shard, KEY_DEPTH,
};
use crate::builder::{Builder, Ledger, LANE_BYTES};
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{native_lanes, Record};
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
/// does, a proof of another shape than `c`'s: as step 4 or 5 where those
/// fail first, else as step 6.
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
        let [start, end] = proof.ts_window;
        if start > end || end > 1 << TS_BITS {
            return Err(super::TIME_WINDOW);
        }
        if glob.digest != proof.global_digest {
            return Err(super::SEED);
        }
        return Err(e);
    }

    let mut out: Vec<u64> = d_s.iter().map(|x| x.to_u64()).collect();
    out.extend(path.iter().flatten().map(|x| x.to_u64()));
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

/// The batch blob as `BATCH_BEGIN` leaves it for `[a, b)` of the block of
/// `identity` and key root `kt` under `glob`, from the boundary state
/// `start`: the shards' stage, `s = a`, the walk's state at `a` both its
/// start and its own, products 1, no claim, no string, no walk, and the
/// batch transcript after O1 (`docs/spec/proof.md` §5.2).
pub fn begin(
    identity: &LaneDigest,
    kt: &LaneDigest,
    glob: &GlobalChallenges,
    [a, b]: [u32; 2],
    start: &BoundaryState,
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
    out.extend_from_slice(kt);
    for x in glob.memory.iter().chain([&glob.digest]) {
        out.extend([x.c0, x.c1]);
    }
    for _ in 0..2 {
        out.extend(sponge_lanes(&start.global));
    }
    out.extend_from_slice(&start.seal);
    out.extend_from_slice(&start.seal);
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

/// A global sponge as the batch blob carries it: its position, then its 16
/// lanes.
pub fn sponge_lanes(g: &GlobalSponge) -> Vec<Fp> {
    let mut out = vec![Fp::from_u64(g.at.into())];
    out.extend_from_slice(&g.lanes);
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

/// `STATEMENT`, `SHARD`, `SHARD_END` and `WORDS` over one ledger in the
/// `BATCH` phase, natively.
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
    /// The cursor's lanes beside `B`, under `B.w_s`.
    pub cursor: Vec<Fp>,
    /// The calls run.
    pub calls: usize,
}

impl Runner {
    /// A ledger in the `BATCH` phase over the batch blob `batch` and the
    /// cursor's lanes `cursor` beside it: `R` holds its seal, and `Σ` at
    /// `LEDGER_IN` is `R`'s.
    pub fn new(ledger: Ledger, batch: Vec<Fp>, cursor: Vec<Fp>) -> Runner {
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
            cursor,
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
        batch_at(&self.batch)
    }

    /// The global sponge's position, which picks a `STATEMENT` call's.
    pub fn g(&self) -> u8 {
        global_at(&self.batch)
    }

    /// One call: `step`'s program over `R`, the blobs it reads and its data.
    /// A `SHARD` call returns what it computed.
    pub fn step(&mut self, step: &Step) -> Result<Option<Shard<Fp2>>, Fail> {
        self.step_at(step, None)
    }

    /// [`Runner::step`], a `SHARD_END` call at the position `at` where
    /// given: the variant a prover who picks another runs.
    pub fn step_at(&mut self, step: &Step, at: Option<u8>) -> Result<Option<Shard<Fp2>>, Fail> {
        let advice = lay(&self.record, &self.batch, &self.pending, &self.cursor, step);
        let tape = self.native.tape_mut();
        tape.advice = advice
            .iter()
            .flat_map(|x| x.to_u64().to_le_bytes())
            .collect();
        tape.dp = ADVICE_ORIGIN;

        let ledger = self.ledger;
        let at = at.unwrap_or_else(|| self.at());
        let g = self.g();
        let (left, computed) = self.native.call(step.name(at, g), ADVICE_ORIGIN, |b| {
            exec(b, &ledger, step, at, g)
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
        self.absorb(&left, computed.as_ref(), step);
        Ok(computed)
    }

    /// What a call left, taken as the next call reads it.
    pub fn absorb(&mut self, left: &Left<Fp2>, computed: Option<&Shard<Fp2>>, step: &Step) {
        self.batch = native_lanes(&left.batch);
        self.pending = left
            .pending
            .as_deref()
            .map(native_lanes)
            .unwrap_or_default();
        if let Some(cursor) = &left.cursor {
            self.cursor = cursor.iter().map(|x| x.c0).collect();
        }
        if let Some(s) = computed {
            self.walk = s.walk.as_deref().map(native_lanes).unwrap_or_default();
        }
        if matches!(step, Step::ShardEnd) {
            self.pending = std::mem::take(&mut self.walk);
        }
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
        } => (words(b, ledger, *string, *lanes, *last), None),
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

/// What [`shards`] leaves: the batch blob, the cursor's lanes beside it,
/// and what each `SHARD` computed.
pub type Ran = (Batch<Fp2>, Vec<Fp>, Vec<Shard<Fp2>>);

/// The shards `proofs` at `positions` of a block of `vk` under `glob`,
/// planned and run natively from `BATCH_BEGIN`'s blob at the boundary state
/// `start`: the batch blob they leave, the cursor's lanes beside it, and
/// what each `SHARD` computed.
pub fn shards(
    ledger: Ledger,
    vk: &VerifyingKey,
    positions: &[Position],
    strings: [&[u8]; 2],
    glob: &GlobalChallenges,
    proofs: &[ShardProof],
    start: &BoundaryState,
) -> Result<Ran, Refusal> {
    let steps = plan(vk, positions, strings, glob, proofs, start).map_err(Refusal::Plan)?;
    let end = start.position + u32::try_from(proofs.len()).expect("a batch is below 2^32 shards");
    let blob = begin(
        &vk.identity.0,
        &key_root(vk),
        glob,
        [start.position, end],
        start,
    );
    let mut runner = Runner::new(ledger, blob, start.cursor.lanes().to_vec());
    let computed = runner.run(&steps).map_err(Refusal::Call)?;
    Ok((runner.blob(), runner.cursor.clone(), computed))
}

/// The pending blob, as values, of a runner mid-walk: none between a
/// `SHARD` and its `SHARD_END`, whose pending state is not a walk's.
pub fn pending(runner: &Runner) -> Option<Pending<Fp2>> {
    (runner.pending.len() == Pending::<()>::LANES).then(|| Pending::from_lanes(&runner.pending))
}
