//! The plan, `docs/spec/recursion.md` §6.5: [`plan`] runs the node natively
//! over its items and lays out what the VM's calls read — the frame list,
//! each call's data in the advice — against the class's table.
//!
//! The advice is laid out as its **payload**, as the host hands it to the
//! executor (`GuestIo::advice`), which writes the payload's length as word 0
//! at `ADVICE_ORIGIN` itself (`docs/spec/public-values.md` §3, §6): payload
//! byte `i` lies at `START_DATA + i`, `ADVICE_ORIGIN + 4 + i`.
//!
//! ```text
//! advice   ADVICE_ORIGIN                 word 0, the payload's byte length: the executor's
//! payload  START_DATA = ADVICE_ORIGIN + 4
//!                                        the frame list: slots 1 … T − 2, PROG COUNT DATA 0;
//!                                        START's data (slot 0's frame in the image)
//!          image::FINISH_DATA            FINISH's: R, the node blob, the running claim
//!          then                          each phase call's data, in call order
//! ```
//!
//! Slot `j` runs the run's `j`-th call after `START`: a phase call, then its
//! `FLIP`, whose frame reads no data (`DATA` 0). Every slot past the last
//! call has `COUNT = 0` and runs nothing. A call's frame is its program's
//! rpc and op count in the table, found by the name the run gave it
//! ([`crate::table::names`]).

use field::Fp;
use verifier_core::wrap::Record;
use verifier_core::NodeInput;

use crate::class::{Rows, SLOTS};
use crate::image::{FINISH_DATA, FRAME_BYTES, START_DATA};
use crate::node::run::{run_in, run_join_in, run_wrap_in, Closing, Item, Refusal, Run};
use crate::table::{names, Table};

/// A prover slot's frame: the program it runs (`None` past the last call)
/// and its four words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slot {
    pub program: Option<String>,
    pub prog: u32,
    pub count: u32,
    pub data: u32,
}

impl Slot {
    /// An unused slot: `COUNT = 0`, which runs nothing.
    fn unused() -> Slot {
        Slot {
            program: None,
            prog: 0,
            count: 0,
            data: 0,
        }
    }

    /// Its frame's words, `PROG`, `COUNT`, `DATA`, `ZERO`.
    pub fn words(&self) -> [u32; 4] {
        [self.prog, self.count, self.data, 0]
    }
}

/// A node's plan: the frames of slots 1 to `T − 2`, the advice they and the
/// image's two point into, the native run it was laid out from, and the RX
/// rows its calls take, every slot's frame row among `RX_IO`'s.
#[derive(Clone, Debug)]
pub struct Plan {
    pub frames: Vec<Slot>,
    /// The advice's payload, word 0 excluded: byte `i` at `START_DATA + i`.
    /// The host pads it to the class's windows (`crate::prove::io`).
    pub advice: Vec<u8>,
    pub run: Run,
    pub rows: Rows,
}

/// Why no plan: the native run refused (the items' class); the run needs
/// more than the class holds (`docs/spec/orchestration.md` §1's capacity);
/// or a call's program is not in the table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    Refused(Refusal),
    /// `what` takes `needs`, above the class's `has`.
    Capacity {
        what: &'static str,
        needs: u64,
        has: u64,
    },
    NoProgram(String),
}

/// The plan of the node of `input` over `items`, its class's `table`
/// (`docs/spec/recursion.md` §6.5): the native run in the class's layout,
/// then [`lay`].
pub fn plan(table: &Table, input: &NodeInput, items: &[Item]) -> Result<Plan, PlanError> {
    let run = run_in(table.layout, input, &table.leaf, items).map_err(PlanError::Refused)?;
    lay(table, run)
}

/// [`plan`] of W over its one child `top` (`docs/spec/recursion.md` §4.7)
/// against its table (`table::wrap_table`): the plan, and `record` with the
/// claim the run merged.
pub fn plan_wrap(table: &Table, record: &Record, top: &Item) -> Result<(Plan, Record), PlanError> {
    let (run, record) =
        run_wrap_in(table.layout, record, &table.leaf, top).map_err(PlanError::Refused)?;
    Ok((lay(table, run)?, record))
}

/// [`plan`] of a join over its children `items`, closing the blocks of
/// `closings` (`docs/spec/recursion.md` §4.4), against its table
/// (`table::join_table`).
pub fn plan_join(
    table: &Table,
    input: &NodeInput,
    items: &[Item],
    closings: &[Closing],
) -> Result<Plan, PlanError> {
    let run = run_join_in(table.layout, input, &table.leaf, items, closings)
        .map_err(PlanError::Refused)?;
    lay(table, run)
}

fn bytes_of(lanes: &[Fp]) -> Vec<u8> {
    lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect()
}

/// The frames and the advice of `run`'s calls, `START` first and `FINISH`
/// last, against `table`; the class's capacity held: its prover slots, its
/// advice windows, and one shard of each RX family.
pub fn lay(table: &Table, run: Run) -> Result<Plan, PlanError> {
    let calls = &run.calls;
    assert!(
        calls.len() >= 2
            && calls[0].program == names::START
            && calls[calls.len() - 1].program == names::FINISH,
        "a run is START, its calls, FINISH"
    );
    let prover = &calls[1..calls.len() - 1];
    let slots = SLOTS as usize - 2;
    if prover.len() > slots {
        return Err(PlanError::Capacity {
            what: "prover slots",
            needs: prover.len() as u64,
            has: slots as u64,
        });
    }
    let entry = |name: &str| {
        table
            .get(name)
            .ok_or_else(|| PlanError::NoProgram(name.into()))
    };

    // The payload: the frame list, then FINISH's data at the image's
    // pointer, then each call's.
    let list = FRAME_BYTES as usize * slots;
    let mut advice = vec![0u8; list];
    debug_assert_eq!(START_DATA as usize + advice.len(), FINISH_DATA as usize);
    let finish = entry(names::FINISH)?;
    let start = entry(names::START)?;
    advice.extend(bytes_of(&calls[calls.len() - 1].data));
    let mut rows = start.rows().plus(&finish.rows());
    let mut frames = Vec::with_capacity(slots);
    for call in prover {
        let e = entry(&call.program)?;
        rows = rows.plus(&e.rows());
        let data = match call.data.is_empty() {
            true => 0,
            false => {
                let at = u64::from(START_DATA) + advice.len() as u64;
                advice.extend(bytes_of(&call.data));
                u32::try_from(at).map_err(|_| PlanError::Capacity {
                    what: "advice bytes",
                    needs: at,
                    has: table.class.advice_bytes(),
                })?
            }
        };
        frames.push(Slot {
            program: Some(call.program.clone()),
            prog: u32::try_from(e.rpc).expect("an rpc below 2^32"),
            count: e.ops(),
            data,
        });
    }
    frames.resize(slots, Slot::unused());
    // The frame list, the payload's first bytes, at START's data pointer.
    for (j, f) in frames.iter().enumerate() {
        let at = FRAME_BYTES as usize * j;
        for (w, word) in f.words().iter().enumerate() {
            advice[at + 4 * w..at + 4 * w + 4].copy_from_slice(&word.to_le_bytes());
        }
    }
    let len = advice.len() as u64;

    // The capacity: the payload and its length word in the k windows, and
    // every slot's call, a frame row of RX_IO's whether it runs or not,
    // within one shard of each RX family, at the table's class.
    let has = table.class.advice_bytes();
    if len > has {
        return Err(PlanError::Capacity {
            what: "advice bytes",
            needs: len,
            has,
        });
    }
    rows.io += u64::from(SLOTS);
    let heights = table.class.heights.named();
    for ((what, needs), (_, has)) in rows.named().into_iter().zip(heights) {
        if needs > has {
            return Err(PlanError::Capacity { what, needs, has });
        }
    }
    Ok(Plan {
        frames,
        advice,
        run,
        rows,
    })
}
