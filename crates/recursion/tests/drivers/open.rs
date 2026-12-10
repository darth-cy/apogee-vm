//! `OPEN`'s steps run natively one call at a time over one ledger
//! (`programs::open::run`), as a node's run calls them: [`Runner`] keeps a
//! call's stores only if it accepts, then flips `LEDGER_OUT` into
//! `LEDGER_IN` as `FLIP` does; its steps are a list a test may reorder, drop
//! or edit.

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use recursion::builder::LANE_BYTES;
use recursion::programs::frame::{Context, Record, BASE};
use recursion::programs::open::run::{positions, At, Blobs, Refusal, Step};
use recursion::programs::open::{Frame, Left};
use recursion::{Fail, Native, Tape};
use transcript::RATE;
use verifier_core::VerifyError;

/// The program's name, as a [`Fail`] reports it.
pub fn name(step: &Step) -> String {
    match step {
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

fn kind_of(kind: u64) -> &'static str {
    match kind {
        BASE => "",
        _ => ", NODE",
    }
}

/// The class of a refusal: the plan's, or the refused call's.
pub fn class(refusal: &Refusal) -> VerifyError {
    match refusal {
        Refusal::Plan(class) => *class,
        Refusal::Call(fail) => fail.class,
    }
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
            .call(name(step), ADVICE_ORIGIN, |b| step.run(b, &fr, at))?;
        self.calls += 1;
        // FLIP: LEDGER_OUT to LEDGER_IN.
        let ledger = self.frame.ledger;
        for j in 0..RATE as u32 {
            let x = self.native.peek_lane(ledger.output + LANE_BYTES * j);
            self.native
                .poke_lane(ledger.input + LANE_BYTES * j, Fp::from_u64(x));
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
