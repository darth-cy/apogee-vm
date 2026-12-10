//! What a node's run takes of the class's capacity,
//! `docs/spec/orchestration.md` §1.4: a run known by its phase calls' names
//! is [`estimate`]d from the table alone, and [`Cost::over`] holds it to the
//! class — rows, calls, advice and the table itself. The leaf's capacity test
//! prices its worst run so.

use crate::class::{Rows, ADVICE_BYTES, HEIGHTS, SLOTS};
use crate::image::FRAME_BYTES;
use crate::plan::PlanError;
use crate::table::{names, Table};

/// What a node takes to verify its items (`docs/spec/orchestration.md`
/// §1.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cost {
    /// Each RX family's rows, as the plan counts them: every call's
    /// program's, `START`'s and `FINISH`'s, and a frame row a slot among
    /// `RX_IO`'s.
    pub rows: Rows,
    /// Its calls in the prover slots 1 to `K − 2`: every call but `START`
    /// and `FINISH`, the `FLIP` after each phase call among them.
    pub calls: u64,
    /// Its advice's bytes, as the plan lays it: the payload, word 0, its
    /// length, the executor's (`docs/spec/recursion.md` §2.4).
    pub advice: u64,
    /// Each RX family's part of the class's table, which derivation holds
    /// below the family's height.
    pub table: Rows,
}

impl Cost {
    /// The first of the class's limits the node passes: the
    /// `PlanError::Capacity` [`crate::plan`] returns for the same items, in
    /// its order — the `K − 2` prover slots, the advice's `k` windows, one
    /// shard of each RX family — then the table's, an RX family's part at or
    /// above its height, which derivation refuses (`RxTableTooShort`); `None`
    /// where the class holds the node.
    pub fn over(&self) -> Option<PlanError> {
        let capacity = |what, needs, has| Some(PlanError::Capacity { what, needs, has });
        let slots = u64::from(SLOTS) - 2;
        if self.calls > slots {
            return capacity("prover slots", self.calls, slots);
        }
        if self.advice > ADVICE_BYTES {
            return capacity("advice bytes", self.advice, ADVICE_BYTES);
        }
        let heights = HEIGHTS;
        for ((what, needs), (_, has)) in self.rows.named().into_iter().zip(heights.named()) {
            if needs > has {
                return capacity(what, needs, has);
            }
        }
        // A program table keeps a `−1` row below its ops (`docs/spec/rx.md`
        // §3.2); `RX_ROUNDS` has none.
        let tables = [
            ("RX_IO table", self.table.io, heights.io),
            ("RX_ARITH table", self.table.arith, heights.arith),
            ("RX_CHAL table", self.table.chal, heights.chal),
        ];
        for (what, needs, height) in tables {
            if needs >= height {
                return capacity(what, needs, height - 1);
            }
        }
        None
    }
}

/// What a run known only by its phase calls' names, in order, takes
/// (`docs/spec/orchestration.md` §1.4): `START`, each call then its `FLIP`,
/// `FINISH`, a frame row a slot among `RX_IO`'s, each call's data the most
/// its program reads at its data pointer (`table::Entry::data`), `FINISH`'s
/// too. Refused where a call's program is not in the table.
pub fn estimate(table: &Table, calls: &[String]) -> Result<Cost, PlanError> {
    let entry = |name: &str| {
        table
            .get(name)
            .ok_or_else(|| PlanError::NoProgram(name.into()))
    };
    let (flip, finish) = (entry(names::FLIP)?, entry(names::FINISH)?);
    let slots = u64::from(SLOTS) - 2;
    let mut advice = u64::from(FRAME_BYTES) * slots + finish.data();
    let mut rows = entry(names::START)?.rows().plus(&finish.rows());
    for name in calls {
        let e = entry(name)?;
        rows = rows.plus(&e.rows()).plus(&flip.rows());
        advice += e.data();
    }
    rows.io += u64::from(SLOTS);
    Ok(Cost {
        rows,
        calls: 2 * calls.len() as u64,
        advice,
        table: table.rows(),
    })
}
