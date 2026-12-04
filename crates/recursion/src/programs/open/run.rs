//! `OPEN`, run natively: the plan of its calls from a key and a statement,
//! and the calls run through [`Native`] over the ledger (`docs/spec/recursion.md`
//! §6.2, §6.5).
//!
//! [`plan`] lays out what each call reads past `R` and its blobs: the
//! statement's and the key's lanes, in each program's order, and the hints.
//! It refuses, as `derive_global_phase` does and with its class, a statement
//! whose lists the walk cannot lay out — counts not one a family, roots or
//! commitments not one a shard, a commitment not of its family's shape, a key
//! whose circuits are not its config's: the node reads a statement only as
//! its walk lays it out, so such a statement has no advice at all. Everything
//! else the statement says is the programs' to check.
//!
//! [`Runner`] runs the steps in order over one ledger: each call's advice is
//! `R`, the blobs it touches and its data ([`Step::advice`]); it picks each
//! walk program's variant from the positions the walk blob carries
//! ([`positions`]); it keeps a call's stores
//! only if the call accepts, and then flips `LEDGER_OUT` into `LEDGER_IN` as
//! `FLIP` does. Its steps are a list a test may reorder, drop or edit.

use constants::family;
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use transcript::RATE;
use verifier_core::{
    boundary_scalars, circuit_digest, commitment_digest, identity_digest, statement_shards,
    Commitment, Kind, NodeInput, ProgramIdentity, PublicInputs, VerifyError, VerifyingKey,
    ZERO_DIGEST,
};

use super::{lanes, parked, position, walk, Circuit, Frame, Left, WALK_LANES};
use crate::builder::LANE_BYTES;
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{
    initial_node, initial_record, native_lanes, Context, Record, BASE, NODE,
};
use constants::guest_memory::ADVICE_ORIGIN;

/// The input's bulk pieces: 7-byte lanes in runs of `8·2^j`, up to this
/// many, which keep each sponge's position; the rest is the last piece. The
/// output's are `crate::table::OUTPUT_BULK`'s.
pub const PIECE_MAX: usize = 256;

/// Window ids a `WINDOW` call takes at most.
pub const WINDOWS_MAX: usize = 8;

/// One call of `OPEN`: its program and parameters but the positions, which
/// the run reads from the walk blob, and its data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Header {
        families: usize,
        kind: u64,
        data: Vec<Fp>,
    },
    Window {
        ids: Vec<Fp>,
    },
    Identity {
        circuit: Circuit,
        data: Vec<Fp>,
    },
    Admit {
        families: usize,
        kind: u64,
        data: Vec<Fp>,
    },
    Input {
        lanes: Vec<Fp>,
        last: bool,
    },
    /// A child's whole input, `STRING(input, NODE)`: its 258 words.
    ChildInput {
        words: Vec<Fp>,
    },
    Output {
        lanes: Vec<Fp>,
        last: bool,
    },
    Global,
    /// `FAMILY(f)` of `INIT_TEARDOWN` or `ZERO_WINDOWS`, no data; or the one
    /// `FAMILY` of any other family, its data the key table's entry
    /// `[f, h, v, ℓ, d_S, count]`.
    Family {
        family: u32,
        data: Vec<Fp>,
    },
    /// `COMMITMENT(ℓ)`: the next shard's memory commitment, `ℓ` lanes.
    Commitment {
        lanes: Vec<Fp>,
    },
    /// `POSITION(f, h)` of a window family, or the one `POSITION` of any
    /// other: the shard's roots and, for `ZERO_WINDOWS`, its window id.
    Position {
        circuit: Circuit,
        data: Vec<Fp>,
    },
    /// `BOUNDARY`: the boundary's 95 scalars.
    Boundary {
        data: Vec<Fp>,
    },
    /// `STATEMENT_END`: its data the hand-off `BOUNDARY` left, the run's.
    End,
}

impl Step {
    /// The program's name, as a [`Fail`] reports it.
    pub fn name(&self) -> String {
        match self {
            Step::Header {
                families,
                kind: BASE,
                ..
            } => format!("HEADER({families})"),
            Step::Header { families, .. } => format!("HEADER({families}, NODE)"),
            Step::Window { ids } => format!("WINDOW({})", ids.len()),
            Step::Identity { circuit, .. } => {
                format!("IDENTITY({}, {})", circuit.family, circuit.height)
            }
            Step::Admit {
                families,
                kind: BASE,
                ..
            } => format!("ADMIT({families})"),
            Step::Admit { families, .. } => format!("ADMIT({families}, NODE)"),
            Step::Input { lanes, last } => format!("STRING(input, {}, {last})", lanes.len()),
            Step::ChildInput { .. } => "STRING(input, NODE)".into(),
            Step::Output { lanes, last } => format!("STRING(output, {}, {last})", lanes.len()),
            Step::Global => "GLOBAL".into(),
            Step::Family { family, .. } => format!("FAMILY({family})"),
            Step::Commitment { lanes } => format!("COMMITMENT({})", lanes.len()),
            Step::Position { circuit, .. } => {
                format!("POSITION({}, {})", circuit.family, circuit.height)
            }
            Step::Boundary { .. } => "BOUNDARY".into(),
            Step::End => "STATEMENT_END".into(),
        }
    }

    /// The table's name of this step's program opening `ctx_k`, its sponges
    /// `A`, `C` and `G` at `[a, c, g]` (`crate::table::names`): the name a
    /// node's run gives the call and its plan finds the program by. Only
    /// `HEADER`'s and `STATEMENT_END`'s name `k` (`docs/spec/recursion.md`
    /// §4.2).
    pub fn program(&self, k: usize, [a, c, g]: [u8; 3]) -> String {
        use crate::table::names;
        match self {
            Step::Header { families, kind, .. } => names::header(k, *kind, *families),
            Step::Window { ids } => names::window(ids.len(), g),
            Step::Identity { circuit, .. } => names::identity(circuit.family, circuit.height, a),
            Step::Admit { families, kind, .. } => names::admit(*kind, *families, a),
            Step::Input { lanes, last } => names::input(lanes.len(), a, *last),
            Step::ChildInput { .. } => names::child_input(a),
            Step::Output { lanes, last } => names::output(lanes.len(), a, c, *last),
            Step::Global => names::global(g),
            Step::Family { family, .. } => names::family(*family),
            Step::Commitment { lanes } => names::commitment(lanes.len(), g),
            Step::Position { circuit, .. } => names::position(circuit.family, circuit.height),
            Step::Boundary { .. } => names::boundary(g),
            Step::End => names::statement_end(k),
        }
    }

    /// The lanes the call reads past `R` and its blobs.
    pub fn data(&self) -> Vec<Fp> {
        match self {
            Step::Header { data, .. }
            | Step::Identity { data, .. }
            | Step::Admit { data, .. }
            | Step::Family { data, .. }
            | Step::Position { data, .. }
            | Step::Boundary { data } => data.clone(),
            Step::Window { ids } => ids.clone(),
            Step::Input { lanes, .. } | Step::Output { lanes, .. } | Step::Commitment { lanes } => {
                lanes.clone()
            }
            Step::ChildInput { words } => words.clone(),
            Step::Global | Step::End => Vec::new(),
        }
    }

    /// Whether the call is a body, which reads the work blob beside the walk
    /// blob (`docs/spec/recursion.md` §4.2): every program but `HEADER`, which
    /// makes both, and those of the walk blob alone, the input's bulk pieces,
    /// the output's pieces, `COMMITMENT` and `BOUNDARY`.
    pub fn is_body(&self) -> bool {
        !matches!(
            self,
            Step::Header { .. }
                | Step::Input { last: false, .. }
                | Step::Output { .. }
                | Step::Commitment { .. }
                | Step::Boundary { .. }
        )
    }

    /// The lanes a call of the step reads, in order: `R`; the walk blob, but
    /// for `HEADER`; the work blob, for a body; the node blob, for `ADMIT`
    /// and `STRING(input, NODE)`; then its data, which for `STATEMENT_END`
    /// is the hand-off `hand`.
    pub fn advice(
        &self,
        record: &Record<Fp>,
        walk: &[Fp],
        work: &[Fp],
        node: &[Fp],
        hand: &[Fp],
    ) -> Vec<Fp> {
        let mut out = record.lanes();
        if !matches!(self, Step::Header { .. }) {
            out.extend_from_slice(walk);
        }
        if self.is_body() {
            out.extend_from_slice(work);
        }
        if matches!(self, Step::Admit { .. } | Step::ChildInput { .. }) {
            out.extend_from_slice(node);
        }
        match self {
            Step::End => out.extend_from_slice(hand),
            _ => out.extend(self.data()),
        }
        out
    }

    /// The step's program over `b` in `fr`, the sponges `A`, `C` and `G` at
    /// the positions `[a, c, g]`.
    pub fn run<B: crate::Builder>(&self, b: &mut B, fr: &Frame, [a, c, g]: [u8; 3]) -> Left<B::V> {
        let l = &fr.ledger;
        match self {
            Step::Header { families, kind, .. } => super::header(b, fr, *kind, *families),
            Step::Window { ids } => super::window(b, l, ids.len(), g),
            Step::Identity { circuit, .. } => super::identity(b, l, circuit, a),
            Step::Admit { families, kind, .. } => super::admit(b, l, *kind, *families, a),
            Step::Input { lanes, last } => super::string_in(b, l, lanes.len(), a, *last),
            Step::ChildInput { .. } => super::child_input(b, l, a),
            Step::Output { lanes, last } => super::string_out(b, l, lanes.len(), a, c, *last),
            Step::Global => super::global(b, l, g),
            Step::Family { family, .. } => super::family(b, l, *family),
            Step::Commitment { lanes } => super::commitment(b, l, lanes.len(), g),
            Step::Position { circuit, .. } => super::position_shard(b, l, circuit),
            Step::Boundary { .. } => super::boundary(b, l, g),
            Step::End => super::statement_end(b, fr),
        }
    }
}

/// The positions of the sponges `A`, `C` and `G` the walk blob `walk`
/// carries, which pick a call's variant: `G`'s in the work blob `work` while
/// it is parked there and `C` holds its slot, and `C`'s 0 while it does not
/// (`docs/spec/recursion.md` §4.2); 0 where no walk blob is.
pub fn positions(walk: &[Fp], work: &[Fp]) -> [u8; 3] {
    if walk.len() != WALK_LANES {
        return [0; 3];
    }
    let a = position(walk, walk::SP_A);
    match parked(walk) {
        true => [a, position(walk, walk::SP_C), position(work, lanes::PARK)],
        false => [a, 0, position(walk, walk::SP_G)],
    }
}

fn digest_lanes(d: &transcript::Digest) -> Vec<Fp> {
    d.to_vec()
}

fn u(x: u64) -> Fp {
    Fp::from_u64(x)
}

/// The identity `OPEN` recomputes for `vk`: its config, entry pc and setup
/// commitments with the table's circuits, here the key's.
pub fn recomputed_identity(vk: &VerifyingKey) -> ProgramIdentity {
    identity_digest(
        family::CODE_VERSION,
        &vk.config,
        vk.entry_pc,
        &vk.setup_commitments,
        &vk.circuits,
    )
}

/// A commitment's lanes, its payloads concatenated, if it has `lanes` of them
/// in payloads of one length.
fn commitment_lanes(c: &Commitment, lanes: usize) -> Option<Vec<Fp>> {
    let flat = c.0.concat();
    let even = c.0.windows(2).all(|p| p[0].len() == p[1].len());
    (flat.len() == lanes && even).then_some(flat)
}

/// The pieces of the input's `lanes`: bulk runs of `8·2^j` lanes, at most
/// [`PIECE_MAX`], then the last piece, the remainder below 8.
fn pieces(lanes: &[Fp]) -> Vec<(Vec<Fp>, bool)> {
    let mut out = Vec::new();
    let mut rest = lanes;
    while rest.len() >= 8 {
        let mut n = PIECE_MAX;
        while n > rest.len() {
            n /= 2;
        }
        out.push((rest[..n].to_vec(), false));
        rest = &rest[n..];
    }
    out.push((rest.to_vec(), true));
    out
}

/// The pieces of the output's `lanes`, as `crate::table::output_pieces` cuts
/// them: bulk runs of 64 and 8 lanes, then the last piece, below 8.
fn output_pieces(lanes: &[Fp]) -> Vec<(Vec<Fp>, bool)> {
    let mut rest = lanes;
    crate::table::output_pieces(lanes.len())
        .into_iter()
        .map(|(n, last)| {
            let (piece, tail) = rest.split_at(n);
            rest = tail;
            (piece.to_vec(), last)
        })
        .collect()
}

/// The steps of `OPEN(k, BASE)` for statement `public` under `vk`, in a node
/// admitting `admitted`, or the class `derive_global_phase` refuses a
/// statement with whose lists the walk cannot lay out (the module's note).
pub fn plan(
    vk: &VerifyingKey,
    public: &PublicInputs,
    admitted: &[ProgramIdentity],
) -> Result<Vec<Step>, VerifyError> {
    plan_of(vk, public, admitted, None)
}

/// The steps of `OPEN(0, NODE)` for a child's statement `public` under its
/// key `vk`, proved at `layer`, in a node admitting `admitted`: as [`plan`],
/// but the header's layer, the identity's slot in `admitted` (0 where it is
/// none, which `ADMIT` refuses) and the input as its words, the bytes past
/// 1,032 dropped and those short of it 0 (which `HEADER` refuses).
pub fn plan_node(
    vk: &VerifyingKey,
    public: &PublicInputs,
    admitted: &[ProgramIdentity],
    layer: u32,
) -> Result<Vec<Step>, VerifyError> {
    plan_of(vk, public, admitted, Some(layer))
}

/// The words of `bytes` as lanes, four bytes a word, padded with zeros or
/// cut to `n` words.
pub fn words(bytes: &[u8], n: usize) -> Vec<Fp> {
    (0..n)
        .map(|i| {
            let mut w = [0u8; 4];
            for (j, x) in w.iter_mut().enumerate() {
                *x = bytes.get(4 * i + j).copied().unwrap_or(0);
            }
            u(u32::from_le_bytes(w).into())
        })
        .collect()
}

fn plan_of(
    vk: &VerifyingKey,
    public: &PublicInputs,
    admitted: &[ProgramIdentity],
    child: Option<u32>,
) -> Result<Vec<Step>, VerifyError> {
    let kind = match child {
        None => BASE,
        Some(_) => NODE,
    };
    let statement = VerifyError::Statement;
    let families = &vk.config.families;
    let m = families.len();
    if public.shard_counts.len() != m {
        return Err(statement(
            "the statement has not one shard count per config family",
        ));
    }
    if vk.circuits.len() != m
        || vk
            .circuits
            .iter()
            .zip(families)
            .any(|(c, (f, h))| c.family != *f || 1u64 << c.artifact.trace_vars != u64::from(*h))
    {
        return Err(statement(
            "the key's circuits are not its config's families",
        ));
    }
    let total: u64 = public.shard_counts.iter().map(|&c| u64::from(c)).sum();
    // The fixed statement order's walk records each position's roots, which
    // the statement no longer lists: each shard's proof carries its own
    // (`docs/spec/proof.md` §1.1). K-shard stage 4 replaces this walk with
    // the cursor's; until then it has no roots to walk, and refuses.
    let memory_roots: Vec<[field::Fp2; 2]> = Vec::new();
    if total != memory_roots.len() as u64 {
        return Err(statement("the statement has not one root pair per shard"));
    }
    if total != public.memory_commitments.len() as u64 {
        return Err(statement(
            "the statement has not one memory commitment per shard",
        ));
    }
    let circuits: Vec<Circuit> = vk.circuits.iter().map(Circuit::of).collect();
    let setups = vk
        .setup_commitments
        .iter()
        .zip(&circuits)
        .map(|(s, c)| commitment_lanes(s, c.setup_lanes))
        .collect::<Option<Vec<_>>>()
        .filter(|s| s.len() == m)
        .ok_or(statement(
            "the key's setup commitments are not its circuits' shapes",
        ))?;
    let shards = statement_shards(&vk.config, public);
    let memory = shards
        .iter()
        .zip(&public.memory_commitments)
        .map(|((f, _), c)| {
            let j = families
                .iter()
                .position(|(g, _)| g == f)
                .expect("a config family");
            commitment_lanes(c, circuits[j].memory_lanes)
        })
        .collect::<Option<Vec<_>>>()
        .ok_or(statement(
            "a memory commitment is not its family's memory columns' shape",
        ))?;

    let mut steps = Vec::new();

    // HEADER.
    let j0 = families
        .iter()
        .position(|(f, _)| *f == family::INIT_TEARDOWN)
        .unwrap_or(0);
    let mut data = vec![u(public.exit_status.into()), u(j0 as u64)];
    data.extend(families.iter().map(|(f, _)| u((*f).into())));
    data.extend(families.iter().map(|(_, h)| u((*h).into())));
    data.push(u(vk.config.bytecode_size_words.into()));
    data.push(u(vk.entry_pc.into()));
    data.extend(public.shard_counts.iter().map(|&c| u(c.into())));
    data.push(u(public.input.len() as u64));
    data.push(u(public.output.len() as u64));
    if let Some(layer) = child {
        data.push(u(layer.into()));
    }
    steps.push(Step::Header {
        families: m,
        kind,
        data,
    });

    // WINDOW.
    let ids: Vec<Fp> = public.windows.iter().map(|&id| u(id.into())).collect();
    for chunk in ids.chunks(WINDOWS_MAX) {
        steps.push(Step::Window {
            ids: chunk.to_vec(),
        });
    }

    // IDENTITY, one a family in config order.
    for (j, circuit) in circuits.iter().enumerate() {
        let mut data = vec![u(public.shard_counts[j].into())];
        data.extend_from_slice(&setups[j]);
        steps.push(Step::Identity {
            circuit: circuit.clone(),
            data,
        });
    }

    // ADMIT: the admitted list, a lane each slot differs at, the digests.
    let identity = recomputed_identity(vk);
    let mut data = vec![u(admitted.len() as u64)];
    let mut hints = Vec::with_capacity(16);
    for slot in 0..constants::recursion::FAM_MAX {
        let id = admitted.get(slot).map_or(ZERO_DIGEST, |id| id.0);
        data.extend_from_slice(&id);
        let lane = (0..RATE).find(|&l| id[l] != identity.0[l]).unwrap_or(0);
        hints.push(u(lane as u64));
    }
    match child {
        None => data.extend(hints),
        Some(_) => {
            let slot = admitted.iter().position(|id| *id == identity);
            data.push(u(slot.unwrap_or(0) as u64));
        }
    }
    for c in &vk.circuits {
        data.extend(digest_lanes(&circuit_digest(c)));
    }
    steps.push(Step::Admit {
        families: m,
        kind,
        data,
    });

    // STRING.
    match child {
        None => {
            for (lanes, last) in pieces(&super::byte_lanes(&public.input)) {
                steps.push(Step::Input { lanes, last });
            }
        }
        Some(_) => steps.push(Step::ChildInput {
            words: words(&public.input, super::INPUT_WORDS),
        }),
    }
    for (lanes, last) in output_pieces(&super::byte_lanes(&public.output)) {
        steps.push(Step::Output { lanes, last });
    }

    steps.push(Step::Global);

    // The statement walk.
    let mut position = 0;
    let order = statement_order(families);
    for j in order {
        let (f, _) = families[j];
        let count = public.shard_counts[j];
        // The key table's entry, (f, h, v, ℓ, d_S, count), but for the two
        // families whose entries the work blob keeps.
        let data = match super::is_kept(f) {
            true => Vec::new(),
            false => {
                let h = families[j].1;
                let mut e = vec![
                    u(f.into()),
                    u(h.into()),
                    u(h.trailing_zeros().into()),
                    u(circuits[j].memory_lanes as u64),
                ];
                e.extend(digest_lanes(&commitment_digest(
                    tags::SETUP_COMMITMENT,
                    &vk.setup_commitments[j],
                )));
                e.push(u(count.into()));
                debug_assert_eq!(e.len(), super::ENTRY_LANES);
                e
            }
        };
        steps.push(Step::Family { family: f, data });
        for index in 0..count as usize {
            steps.push(Step::Commitment {
                lanes: memory[position].clone(),
            });
            let mut data = Vec::with_capacity(5);
            for root in memory_roots[position] {
                data.extend(super::ext_lanes(root));
            }
            if f == family::ZERO_WINDOWS {
                // A window the header named, or 0 where it named too few:
                // the header chain refuses either.
                data.push(
                    public
                        .windows
                        .get(index)
                        .map_or(Fp::ZERO, |&id| u(id.into())),
                );
            }
            steps.push(Step::Position {
                circuit: circuits[j].clone(),
                data,
            });
            position += 1;
        }
    }

    steps.push(Step::Boundary {
        data: boundary_scalars(&public.boundary),
    });
    steps.push(Step::End);
    Ok(steps)
}

/// The config's indices in statement order (`docs/spec/proof.md` §1.2).
fn statement_order(families: &[(u32, u32)]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..families.len()).collect();
    order.sort_by_key(|&j| super::rank(families[j].0));
    order
}

/// `OPEN` over one ledger, natively.
pub struct Runner {
    pub native: Native,
    pub frame: Frame,
    /// `R`, as the last call left it.
    pub record: Record<Fp>,
    /// The node blob `R.node` seals.
    pub node: Vec<Fp>,
    /// The walk blob `R.batch` seals while `OPEN` runs; empty before and
    /// after.
    pub walk: Vec<Fp>,
    /// The work blob the walk blob seals.
    pub work: Vec<Fp>,
    /// The hand-off `BOUNDARY` sealed in the walk blob, which
    /// `STATEMENT_END` reads beside it.
    pub hand: Vec<Fp>,
    /// The context `R.ctx_k` seals once `STATEMENT_END` has run.
    pub ctx: Vec<Fp>,
    /// The calls run.
    pub calls: usize,
}

impl Runner {
    /// A ledger as `START` leaves it for the node of `input`: `Σ_0` at
    /// `LEDGER_IN` over `R_0`.
    pub fn new(frame: Frame, input: &NodeInput) -> Runner {
        let node = initial_node(input.layer, &input.fam());
        let record = initial_record(&node);
        let mut native = Native::new(Tape::new(Vec::new()));
        let sigma = verifier_core::seal(constants::recursion::seal::LEDGER, &record.lanes());
        for (j, &x) in sigma.iter().enumerate() {
            native.poke_lane(frame.ledger.input + LANE_BYTES * j as u32, x);
        }
        Runner {
            native,
            frame,
            record,
            node,
            walk: Vec::new(),
            work: Vec::new(),
            hand: Vec::new(),
            ctx: Vec::new(),
            calls: 0,
        }
    }

    /// One call: `step`'s program over `R`, the blobs it reads and its data,
    /// each sponge resumed at the position the walk blob carries.
    pub fn step(&mut self, step: &Step) -> Result<(), Fail> {
        self.step_at(step, None)
    }

    /// [`Runner::step`], the program's variant for the positions `at` of the
    /// sponges `A`, `C` and `G` where given: what a prover who picks another
    /// variant runs.
    pub fn step_at(&mut self, step: &Step, at: Option<[u8; 3]>) -> Result<(), Fail> {
        let advice = step.advice(&self.record, &self.walk, &self.work, &self.node, &self.hand);
        let tape = self.native.tape_mut();
        tape.advice = advice
            .iter()
            .flat_map(|x| x.to_u64().to_le_bytes())
            .collect();
        tape.dp = ADVICE_ORIGIN;

        let fr = self.frame;
        let [a, c, g] = at.unwrap_or(positions(&self.walk, &self.work));
        let out: Left<Fp2> = self
            .native
            .call(step.name(), ADVICE_ORIGIN, |b| step.run(b, &fr, [a, c, g]))?;
        self.calls += 1;
        // FLIP: LEDGER_OUT to LEDGER_IN.
        let ledger = self.frame.ledger;
        for j in 0..RATE as u32 {
            let x = self.native.peek_lane(ledger.output + LANE_BYTES * j);
            self.native.poke_lane(ledger.input + LANE_BYTES * j, u(x));
        }
        self.apply(&out);
        Ok(())
    }

    /// What a call left: `R′`, the walk blob, and the work blob, the hand-off
    /// and the context where it wrote them.
    fn apply(&mut self, out: &Left<Fp2>) {
        self.record = out.record.map(|v| {
            assert_eq!(v.c1, Fp::ZERO, "a record's lanes are base values");
            v.c0
        });
        self.walk = native_lanes(&out.walk);
        if let Some(work) = &out.work {
            self.work = native_lanes(work);
        }
        if let Some(hand) = &out.hand {
            self.hand = native_lanes(hand);
        }
        if let Some(ctx) = &out.context {
            self.ctx = native_lanes(ctx);
            self.work.clear();
            self.hand.clear();
        }
    }

    /// Every step in order; the context `OPEN` opened.
    pub fn run(&mut self, steps: &[Step]) -> Result<Context<Fp2>, Fail> {
        for step in steps {
            self.step(step)?;
        }
        Ok(self.context())
    }

    /// The context `R.ctx_k` seals, once `STATEMENT_END` has run.
    pub fn context(&self) -> Context<Fp2> {
        Context::from_lanes(&self.ctx)
    }
}

/// Why `OPEN` did not open a statement, or the node did not run: the plan
/// could not lay it out, a call refused, or a batch has no program of the
/// class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    Plan(VerifyError),
    Call(Fail),
    /// A batch opened under no shape, `None`, or under one off the class's
    /// menu, its kinds (`docs/spec/recursion.md` §5.1 item 6, §6.5): no
    /// program of the class verifies it, so the plan refuses it before any
    /// call. A refusal of the class, not of the batch, which may be valid.
    Menu(Option<Vec<Kind>>),
}

/// [`Refusal::Menu`]'s class: none of `verify_block`'s, which may accept the
/// batch (`docs/spec/recursion.md` §7).
pub const MENU: VerifyError = VerifyError::Statement("a batch's shape is not on the class's menu");

impl Refusal {
    /// The class: `derive_global_phase`'s, which the plan and the programs
    /// both name; [`MENU`] for a batch off the menu.
    pub fn class(&self) -> &VerifyError {
        match self {
            Refusal::Plan(class) => class,
            Refusal::Call(fail) => &fail.class,
            Refusal::Menu(_) => &MENU,
        }
    }
}

/// `OPEN(k, BASE)` of `public` under `vk` in the node of `input`, planned and
/// run natively from `START`'s ledger: the context, or the refusal.
pub fn open(
    frame: Frame,
    input: &NodeInput,
    vk: &VerifyingKey,
    public: &PublicInputs,
) -> Result<Context<Fp2>, Refusal> {
    let steps = plan(vk, public, &input.admitted).map_err(Refusal::Plan)?;
    Runner::new(frame, input).run(&steps).map_err(Refusal::Call)
}
