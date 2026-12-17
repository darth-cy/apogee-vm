//! An opening batch's folds laid out for the node's native run
//! (`docs/spec/recursion.md` §6.2, §6.5): each call's data, laid out here
//! from a `pcs_verify::Proof` — the generic root's and a `FOLD`'s a later
//! level (`node::run`).
//!
//! The plan refuses, before the call that would read it and with
//! `pcs_verify::verify`'s class and message, a batch or a proof the
//! programs cannot lay out: a batch `pcs_verify` refuses before its first
//! message, and a message whose count or length is not its schedule's. The
//! node reads a proof only as its plan lays it out, so such a proof has no
//! advice; every value the proof carries is the programs' to check.

use field::{Fp, Fp2};
use pcs_verify::params::{Method, Profile, SETUP_VARS};
use pcs_verify::proof::{Fold, Round, Scan};
use pcs_verify::{Shape, Shard};
use verifier_core::VerifyError;

use super::Plan;
use crate::programs::open::run::Refusal;

/// A refusal of the plan's, `pcs_verify::verify`'s message.
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn refused(why: &'static str) -> Refusal {
    Refusal::Plan(VerifyError::Opening(why))
}

/// A call's lanes as the plan lays them.
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
#[derive(Default)]
pub struct Lay(pub Vec<Fp>);

impl Lay {
    pub fn lanes(&mut self, xs: &[Fp]) {
        self.0.extend_from_slice(xs);
    }

    pub fn exts(&mut self, xs: &[Fp2]) {
        for x in xs {
            self.0.extend([x.c0, x.c1]);
        }
    }

    pub(crate) fn rounds(&mut self, rounds: &[Round]) {
        for r in rounds {
            self.exts(r);
        }
    }
}

/// Every round of degree `deg`, as `verify::absorb_rounds` holds them.
pub(crate) fn degrees(rounds: &[Round], deg: usize) -> Result<(), Refusal> {
    match rounds.iter().all(|r| r.len() == deg) {
        true => Ok(()),
        false => Err(refused("a sumcheck round has the wrong degree")),
    }
}

/// `check` of `pcs_verify::verify`: `why` unless `ok`.
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn check(ok: bool, why: &'static str) -> Result<(), Refusal> {
    match ok {
        true => Ok(()),
        false => Err(refused(why)),
    }
}

/// Fold `plan`'s messages `f` in its program's order, each count and
/// length held to the schedule's as `verify`'s `fold` holds them.
///
/// Internal; public only for recursion's own tests.
#[doc(hidden)]
pub fn lay_fold(plan: &Plan, f: &Fold, w: &mut Lay) -> Result<(), Refusal> {
    let l = plan.level();
    check(
        f.tensor.is_some() == (l.method == Method::Trace),
        "the tensor reduction does not match the level",
    )?;
    if let (Some(tp), Some(rounds)) = (&f.tensor, plan.traced()) {
        check(
            tp.rounds.len() == rounds,
            "the tensor reduction has the wrong rounds",
        )?;
        degrees(&tp.rounds, 2)?;
        w.exts(&tp.partials);
        w.rounds(&tp.rounds);
    }
    check(
        f.opening.len() == plan.layout.opens.len(),
        "the opening has the wrong slices",
    )?;
    check(
        f.opening.iter().all(|p| p.len() == plan.open_len()),
        "an opening payload has the wrong length",
    )?;
    for p in &f.opening {
        w.lanes(p);
    }
    w.lanes(&[Fp::from_u64(f.nonce.into())]);
    let (count, each) = plan.successor();
    check(
        f.successor.len() == count,
        "the successor has the wrong slices",
    )?;
    check(
        f.successor.iter().all(|p| p.len() == each),
        "a successor payload has the wrong length",
    )?;
    for p in &f.successor {
        w.lanes(p);
    }
    let stages = plan.stages();
    check(
        f.range.len() == stages.len(),
        "the range tree has the wrong stages",
    )?;
    check(
        f.norm.is_some() == l.s_max.is_some(),
        "the norm claim does not match the route",
    )?;
    for (i, (st, &(fan, want))) in f.range.iter().zip(&stages).enumerate() {
        if let (true, Some(norm)) = (i + 1 == stages.len(), f.norm) {
            w.lanes(&[norm]);
        }
        check(
            st.rounds.len() == plan.mu(),
            "a range stage has the wrong rounds",
        )?;
        degrees(&st.rounds, (fan + 1).max(2))?;
        check(
            st.claims.len() == want,
            "a range stage leaves the wrong claims",
        )?;
        w.rounds(&st.rounds);
        w.exts(&st.claims);
    }
    check(
        f.fused.len() == plan.mu(),
        "the fused sumcheck has the wrong rounds",
    )?;
    degrees(&f.fused, 3)?;
    w.rounds(&f.fused);
    if plan.schedule.profile == Profile::G {
        check(f.setup == Scan::default(), "an Akita-G fold carries a scan")?;
        w.exts(&[f.value]);
        return Ok(());
    }
    w.exts(&[f.value, f.setup.sigma]);
    check(
        f.setup.rounds.len() == SETUP_VARS,
        "the setup sumcheck has the wrong rounds",
    )?;
    degrees(&f.setup.rounds, 2)?;
    w.rounds(&f.setup.rounds);
    w.exts(&[f.setup.s]);
    Ok(())
}

/// The shapes of a batch `pcs_verify::verify` takes, refusing, in its order,
/// what it refuses before its first message: no shard, a point of fewer
/// than 12 variables, a column group of no column, values not one a column,
/// a commitment not of its root level's shape.
pub fn shapes(shards: &[Shard]) -> Result<Vec<Shape>, Refusal> {
    check(!shards.is_empty(), "an opening batch has no shard")?;
    check(
        shards.iter().all(|sh| sh.point.len() >= 12),
        "a shard's point has fewer than 12 variables",
    )?;
    check(
        shards
            .iter()
            .all(|sh| sh.commitments.iter().all(|&(_, columns)| columns > 0)),
        "a column group has no column",
    )?;
    check(
        shards.iter().all(|sh| {
            let columns = sh
                .commitments
                .iter()
                .try_fold(0usize, |a, c| a.checked_add(c.1));
            columns == Some(sh.values.len())
        }),
        "a shard has not one value per column",
    )?;
    let shapes: Vec<Shape> = shards
        .iter()
        .map(|sh| Shape {
            num_vars: u32::try_from(sh.point.len()).unwrap_or(u32::MAX),
            columns: sh.commitments.iter().map(|c| c.1).collect(),
        })
        .collect();
    for (sh, shape) in shards.iter().zip(&shapes) {
        let root = shape.root();
        check(
            sh.commitments.iter().all(|&(c, columns)| {
                root.as_ref()
                    .is_some_and(|r| shape.fits_root(r, c, columns))
            }),
            "a commitment is not of its root level's shape",
        )?;
    }
    Ok(shapes)
}
