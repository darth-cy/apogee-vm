//! `OPEN`, run natively: the plan of its calls from a key and a block's
//! closing inputs, and the calls run through [`Native`] over the ledger
//! (`docs/spec/recursion.md` §6.2, §6.5).
//!
//! [`plan`] lays out what each call reads past `R` and its blobs: the
//! header's and the key's lanes, in each program's order, and the hints. It
//! refuses, with `derive_global_phase`'s class, a header whose lists the
//! steps cannot lay out — counts not one a config family, a key whose
//! circuits are not its config's: the node reads a header only as its steps
//! lay it out. Everything else the header says is the programs' to check.
//!
//! [`Step::advice`] lays out a call: `R`, the blobs it reads, its data.
//! [`Runner`] runs steps over one ledger, as a node's run does, keeping a
//! call's stores only if it accepts and then flipping `LEDGER_OUT` into
//! `LEDGER_IN` as `FLIP` does; its steps are a list a test may reorder, drop
//! or edit.

use constants::family;
use constants::recursion::FAM_MAX;
use field::{Fp, Fp2};
use transcript::RATE;
use verifier_core::{
    boundary_scalars, circuit_digest, identity_digest, key_entry, ClosingInputs, Kind,
    ProgramIdentity, VerifyError, VerifyingKey, KEY_SLOTS,
};

use super::{position, walk, Circuit, Frame, Left, KEY_LANES, SLOT_LANES, WALK_LANES};
use crate::builder::LANE_BYTES;
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{native_lanes, Context, Record, BASE, NODE};
use constants::guest_memory::ADVICE_ORIGIN;

/// One call of `OPEN`: its program and parameters but the sponges'
/// positions, which the run reads from the walk blob, and its data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Header {
        families: usize,
        kind: u64,
        data: Vec<Fp>,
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
    Key {
        data: Vec<Fp>,
    },
    Global,
    Boundary {
        data: Vec<Fp>,
    },
    /// `OPEN_END`: its data the work blob, the hand-off and the context, the
    /// run's.
    End,
}

/// The positions a call's variant is named by: the identity sponge's, the
/// global sponge's, and the segment's `g_b`'s, each 0 where the walk blob
/// carries none.
pub type At = [u8; 3];

impl Step {
    /// The program's name, as a [`Fail`] reports it.
    pub fn name(&self) -> String {
        match self {
            Step::Header { families, kind, .. } => format!("HEADER({families}{})", kind_of(*kind)),
            Step::Identity { circuit, .. } => {
                format!("IDENTITY({}, {})", circuit.family, circuit.height)
            }
            Step::Admit { families, kind, .. } => format!("ADMIT({families}{})", kind_of(*kind)),
            Step::Key { .. } => "KEY".into(),
            Step::Global => "GLOBAL".into(),
            Step::Boundary { .. } => "BOUNDARY".into(),
            Step::End => "OPEN_END".into(),
        }
    }

    /// The table's name of this step's program opening `ctx_k`, its sponges
    /// at `[a, g, gb]` (`crate::table::names`): the name a node's run gives
    /// the call and its plan finds the program by. Only `HEADER`'s and
    /// `OPEN_END`'s name `k` (`docs/spec/recursion.md` §4.2).
    pub fn program(&self, k: usize, [a, g, gb]: At) -> String {
        use crate::table::names;
        match self {
            Step::Header { families, kind, .. } => names::header(k, *kind, *families),
            Step::Identity { circuit, .. } => names::identity(circuit.family, circuit.height, a),
            Step::Admit { families, kind, .. } => names::admit(*kind, *families, a),
            Step::Key { .. } => names::KEY.into(),
            Step::Global => names::global(g),
            Step::Boundary { .. } => names::boundary(gb),
            Step::End => names::open_end(k),
        }
    }

    /// The lanes the call reads past `R` and its blobs.
    pub fn data(&self) -> Vec<Fp> {
        match self {
            Step::Header { data, .. }
            | Step::Identity { data, .. }
            | Step::Admit { data, .. }
            | Step::Key { data }
            | Step::Boundary { data } => data.clone(),
            Step::Global | Step::End => Vec::new(),
        }
    }

    /// The lanes a call of the step reads, in order: `R`; `HEADER`, the
    /// context; every other, the walk blob, then — a body — the work blob;
    /// `ADMIT`, the node blob; then its data, which for `OPEN_END` is the
    /// hand-off and the context.
    pub fn advice(&self, record: &Record<Fp>, blobs: &Blobs) -> Vec<Fp> {
        let mut out = record.lanes();
        match self {
            Step::Header { .. } => out.extend_from_slice(&blobs.ctx),
            Step::Boundary { .. } => out.extend_from_slice(&blobs.walk),
            _ => {
                out.extend_from_slice(&blobs.walk);
                out.extend_from_slice(&blobs.work);
            }
        }
        match self {
            Step::Admit { .. } => out.extend_from_slice(&blobs.node),
            Step::End => {
                out.extend_from_slice(&blobs.hand);
                out.extend_from_slice(&blobs.ctx);
            }
            _ => {}
        }
        out.extend(self.data());
        out
    }

    /// The step's program over `b` in `fr`, its sponges at `[a, g, gb]`.
    pub fn run<B: crate::Builder>(&self, b: &mut B, fr: &Frame, [a, g, gb]: At) -> Left<B::V> {
        let l = &fr.ledger;
        match self {
            Step::Header { families, kind, .. } => super::header(b, fr, *kind, *families),
            Step::Identity { circuit, .. } => super::identity(b, l, circuit, a),
            Step::Admit { families, kind, .. } => super::admit(b, l, *kind, *families, a),
            Step::Key { .. } => super::key(b, l),
            Step::Global => super::global(b, l, g),
            Step::Boundary { .. } => super::boundary(b, l, gb),
            Step::End => super::open_end(b, fr),
        }
    }
}

fn kind_of(kind: u64) -> &'static str {
    match kind {
        BASE => "",
        _ => ", NODE",
    }
}

/// The blobs a step reads besides `R`, as the run holds them: the node
/// blob, the context `ctx_k` the step opens, and while `OPEN` runs the walk
/// blob, the work blob and the hand-off.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Blobs {
    pub node: Vec<Fp>,
    pub ctx: Vec<Fp>,
    pub walk: Vec<Fp>,
    pub work: Vec<Fp>,
    pub hand: Vec<Fp>,
}

impl Blobs {
    /// What a call left: the walk blob, and the work blob, the hand-off and
    /// the context where it wrote them.
    pub fn apply(&mut self, out: &Left<Fp2>) {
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
}

/// The positions the walk blob `walk` carries, which pick a call's variant:
/// the identity sponge's, the global sponge's and `g_b`'s; 0 each where no
/// walk blob is.
pub fn positions(walk: &[Fp]) -> At {
    if walk.len() != WALK_LANES {
        return [0; 3];
    }
    [
        position(walk, walk::SP_A),
        position(walk, walk::SP_G),
        position(walk, walk::G_B),
    ]
}

fn u(x: u64) -> Fp {
    Fp::from_u64(x)
}

/// The identity the node recomputes from `vk` (`docs/spec/program.md` §8).
pub fn recomputed_identity(vk: &VerifyingKey) -> ProgramIdentity {
    identity_digest(
        family::CODE_VERSION,
        &vk.config,
        vk.entry_pc,
        &vk.setup_commitments,
        &vk.circuits,
    )
}

/// The steps of `OPEN(·, kind)` of a block under `vk` from its closing
/// inputs `inputs`, in a node admitting `admitted`; a child's (`NODE`) at
/// its `layer`. Refused, with the statement's class, where the header's
/// lists are not one a config family or the key's circuits not its
/// config's.
pub fn plan(
    vk: &VerifyingKey,
    inputs: &ClosingInputs,
    admitted: &[ProgramIdentity],
    kind: u64,
    layer: u32,
) -> Result<Vec<Step>, VerifyError> {
    let statement = VerifyError::Statement;
    let families = &vk.config.families;
    let m = families.len();
    if inputs.shard_counts.len() != m {
        return Err(statement(
            "the statement has not one shard count per config family",
        ));
    }
    if vk.circuits.len() != m
        || vk.setup_commitments.len() != m
        || vk
            .circuits
            .iter()
            .zip(families)
            .any(|(c, (f, _))| c.family != *f)
    {
        return Err(statement(
            "the key's circuits are not its config's families",
        ));
    }
    let j0 = families
        .iter()
        .position(|(f, _)| *f == family::INIT_TEARDOWN)
        .unwrap_or(0);
    let mut data = vec![u(inputs.exit_status.into()), u(j0 as u64)];
    data.extend(families.iter().map(|(f, _)| u((*f).into())));
    data.extend(families.iter().map(|(_, h)| u((*h).into())));
    data.push(u(vk.config.bytecode_size_words.into()));
    data.push(u(vk.entry_pc.into()));
    data.extend(inputs.shard_counts.iter().map(|c| u((*c).into())));
    if kind == NODE {
        data.push(u(layer.into()));
    }
    let mut steps = vec![Step::Header {
        families: m,
        kind,
        data,
    }];
    for (j, circuit) in vk.circuits.iter().enumerate() {
        let mut data = vec![u(inputs.shard_counts[j].into())];
        data.extend(vk.setup_commitments[j].0.concat());
        steps.push(Step::Identity {
            circuit: Circuit::of(circuit),
            data,
        });
    }

    // ADMIT: the list, the hints, the circuit digests.
    let identity = recomputed_identity(vk);
    let mut data = vec![u(admitted.len() as u64)];
    for slot in 0..FAM_MAX {
        data.extend(admitted.get(slot).map_or([Fp::ZERO; RATE], |id| id.0));
    }
    match kind {
        BASE => {
            for slot in 0..FAM_MAX {
                let other = admitted.get(slot).map_or([Fp::ZERO; RATE], |id| id.0);
                let lane = (0..RATE).find(|&l| identity.0[l] != other[l]).unwrap_or(0);
                data.push(u(lane as u64));
            }
        }
        _ => {
            let slot = admitted.iter().position(|id| *id == identity).unwrap_or(0);
            data.push(u(slot as u64));
        }
    }
    for circuit in &vk.circuits {
        data.extend(circuit_digest(circuit));
    }
    steps.push(Step::Admit {
        families: m,
        kind,
        data,
    });

    // KEY: the 64 slots, then z_n.
    let mut data = Vec::with_capacity(KEY_LANES);
    for slot in 0..KEY_SLOTS as u32 {
        match key_entry(vk, slot) {
            Some(entry) => {
                let j = families
                    .iter()
                    .position(|(f, _)| *f == slot)
                    .expect("a key entry is a config family's");
                data.push(Fp::ONE);
                data.extend_from_slice(&entry[1..]);
                data.push(u(inputs.shard_counts[j].into()));
            }
            None => data.extend([Fp::ZERO; SLOT_LANES]),
        }
    }
    data.push(u(inputs.last_zero_window.into()));
    debug_assert_eq!(data.len(), KEY_LANES);
    steps.push(Step::Key { data });
    steps.push(Step::Global);
    steps.push(Step::Boundary {
        data: boundary_scalars(&inputs.boundary).to_vec(),
    });
    steps.push(Step::End);
    Ok(steps)
}

/// A ledger and the blobs a run of `OPEN`'s steps reads, over one
/// [`Native`]: what a test opens a context with, as a node's run does.
pub struct Runner {
    pub native: Native,
    pub frame: Frame,
    /// `R`, as the last call left it.
    pub record: Record<Fp>,
    pub blobs: Blobs,
    /// The calls run.
    pub calls: usize,
}

impl Runner {
    /// A ledger at `record`, `Σ` at `LEDGER_IN` sealing it, with `blobs`.
    pub fn new(frame: Frame, record: Record<Fp>, blobs: Blobs) -> Runner {
        let mut native = Native::new(Tape::new(Vec::new()));
        let sigma = verifier_core::seal(constants::recursion::seal::LEDGER, &record.lanes());
        for (j, &x) in sigma.iter().enumerate() {
            native.poke_lane(frame.ledger.input + LANE_BYTES * j as u32, x);
        }
        Runner {
            native,
            frame,
            record,
            blobs,
            calls: 0,
        }
    }

    /// One call: `step`'s program over `R`, the blobs it reads and its data,
    /// each sponge resumed at the position the walk blob carries, or at `at`
    /// where given: what a prover who picks another variant runs.
    pub fn step_at(&mut self, step: &Step, at: Option<At>) -> Result<(), Fail> {
        let advice = step.advice(&self.record, &self.blobs);
        let tape = self.native.tape_mut();
        tape.advice = advice
            .iter()
            .flat_map(|x| x.to_u64().to_le_bytes())
            .collect();
        tape.dp = ADVICE_ORIGIN;
        let fr = self.frame;
        let at = at.unwrap_or(positions(&self.blobs.walk));
        let out: Left<Fp2> = self
            .native
            .call(step.name(), ADVICE_ORIGIN, |b| step.run(b, &fr, at))?;
        self.calls += 1;
        // FLIP: LEDGER_OUT to LEDGER_IN.
        let ledger = self.frame.ledger;
        for j in 0..RATE as u32 {
            let x = self.native.peek_lane(ledger.output + LANE_BYTES * j);
            self.native.poke_lane(ledger.input + LANE_BYTES * j, u(x));
        }
        self.record = out.record.map(|v| {
            assert_eq!(v.c1, Fp::ZERO, "a record's lanes are base values");
            v.c0
        });
        self.blobs.apply(&out);
        Ok(())
    }

    /// [`Runner::step_at`] at the walk blob's positions.
    pub fn step(&mut self, step: &Step) -> Result<(), Fail> {
        self.step_at(step, None)
    }

    /// Every step in order; the context `OPEN` opened.
    pub fn run(&mut self, steps: &[Step]) -> Result<Context<Fp2>, Fail> {
        for step in steps {
            self.step(step)?;
        }
        Ok(Context::from_lanes(&self.blobs.ctx))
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
