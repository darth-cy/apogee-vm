//! A batch's shards run natively one call at a time over one ledger in the
//! `BATCH` phase (`programs::shard::run`), as a node's run calls them, from
//! the batch blob `BATCH_BEGIN` leaves ([`begin`]); and a claim chain's link
//! natively ([`claim_link`]).

use constants::guest_memory::ADVICE_ORIGIN;
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use recursion::builder::{Ledger, LANE_BYTES};
use recursion::programs::frame::{native_lanes, Record};
use recursion::programs::opening::generic::RUNNING_LANES;
use recursion::programs::shard::run::{
    batch_at, exec, global_at, lay, plan, sponge_lanes, Position, Step,
};
use recursion::programs::shard::{stage, Batch, Left, Shard};
use recursion::{Builder, Fail, Native, Tape};
use transcript::{Digest as LaneDigest, RATE};
use verifier_core::{
    key_root, BoundaryState, GlobalChallenges, Kind, ShardProof, VerifyError, VerifyingKey,
    ZERO_DIGEST,
};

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
    out.extend([Fp::ZERO; RUNNING_LANES]);
    out.extend([Fp::ZERO; 2 * (1 + RATE)]);
    out.extend_from_slice(&ZERO_DIGEST);
    out.push(u(saved.absorbed.into()));
    out.extend(saved.lanes.iter().map(|x| x.c0));
    assert_eq!(out.len(), Batch::<()>::LANES);
    out
}

/// A claim chain's link, natively: `seal(LINK, χ ++ [s, κ, d_M, d_W, d_S, u,
/// values])`, `κ` the shard's kind's four lanes (`Kind::lanes`), `u` and the
/// values two lanes each. `GROUP(κ)`'s consumer chain is held to the chain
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
