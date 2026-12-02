//! An opening batch's folds run natively, call by call
//! (`docs/spec/recursion.md` §6.2, §6.5): `ROOT` in the batch transcript,
//! `PROFILE`, a `GROUP` a group, `ROOT_END`, then a `FOLD` a later level,
//! each a [`Native`] call whose advice is the state the call before it left
//! — where the node's batch blob holds it — then the call's data, laid out
//! here from a `pcs_verify::Proof`. [`run`] is the node's, the `B` view's
//! run profile `PROFILE`'s, which every `GROUP` reads (§6.4 item 3);
//! [`run_whole`] is each `GROUP` its own, the reference the shared profile is
//! held to.
//!
//! The plan refuses, before the call that would read it and with
//! `pcs_verify::verify`'s class and message, a batch or a proof the
//! programs cannot lay out: a batch `pcs_verify` refuses before its first
//! message, and a message whose count or length is not its schedule's. The
//! node reads a proof only as its plan lays it out, so such a proof has no
//! advice; every value the proof carries is the programs' to check.

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, Method, SETUP_VARS};
use pcs_verify::proof::{Fold, Proof, Round};
use pcs_verify::{SetupClaim, Shape, Shard};
use transcript::{Digest as LaneDigest, RATE, WIDTH};
use verifier_core::VerifyError;

use super::{
    claim_link, fold, group_with, profile, root, root_end, Claim, Kind, Passed, Pending, Plan, Root,
};
use crate::builder::{Builder, Saved};
use crate::native::{Native, Tape};
use crate::programs::frame::{native_lanes, Cursor};
use crate::programs::open::run::Refusal;

/// A refusal of the plan's, `pcs_verify::verify`'s message.
pub(crate) fn refused(why: &'static str) -> Refusal {
    Refusal::Plan(VerifyError::Opening(why))
}

/// A call's lanes as the plan lays them.
#[derive(Default)]
pub(crate) struct Lay(pub(crate) Vec<Fp>);

impl Lay {
    pub(crate) fn lanes(&mut self, xs: &[Fp]) {
        self.0.extend_from_slice(xs);
    }

    pub(crate) fn exts(&mut self, xs: &[Fp2]) {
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
pub(crate) fn check(ok: bool, why: &'static str) -> Result<(), Refusal> {
    match ok {
        true => Ok(()),
        false => Err(refused(why)),
    }
}

/// Fold `plan`'s messages `f` in its program's order, each count and
/// length held to the schedule's as `verify`'s `fold` holds them.
pub(crate) fn lay_fold(plan: &Plan, f: &Fold, w: &mut Lay) -> Result<(), Refusal> {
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

/// The kinds of a batch of synthetic shards, which name no family: shard
/// `i`'s commitments are of the groups `groups[i]` names, `0` (`M`), `1`
/// (`W`) and `2` (`S`), ascending, as a circuit's committed layout orders
/// them (`verifier_core::committed_groups`). A kind comes from the circuit,
/// here the caller's, never from a shard's commitments counted in order:
/// `INIT_TEARDOWN`'s two are `M` and `S`, `[2, 0, 1]`
/// (`docs/spec/recursion.md` §5.1 item 4).
pub fn kinds_of(shards: &[Shard], groups: &[&[usize]]) -> Vec<Kind> {
    assert_eq!(shards.len(), groups.len(), "one group list a shard");
    shards
        .iter()
        .zip(groups)
        .map(|(sh, at)| {
            assert_eq!(sh.commitments.len(), at.len(), "a group a commitment");
            assert!(
                at.windows(2).all(|w| w[0] < w[1]) && at.iter().all(|&k| k < 3),
                "groups among M, W, S, ascending"
            );
            let mut columns = [0; 3];
            for (&k, c) in at.iter().zip(&sh.commitments) {
                columns[k] = c.1;
            }
            Kind {
                num_vars: sh.point.len() as u32,
                columns,
            }
        })
        .collect()
}

/// A fresh sponge's state, where a batch transcript starts.
pub fn fresh() -> Saved<Fp2> {
    let mut n = Native::new(Tape::default());
    let sp = n.fresh();
    n.save(sp)
}

/// What the folds leave the terminal and the merge (D5b).
#[derive(Clone, Debug)]
pub struct Folded {
    /// Every fold's setup claim, in transcript order.
    pub claims: Vec<SetupClaim>,
    /// The last fold's claim on its successor, and the successor's chain:
    /// the terminal's claim and its images'.
    pub last: Passed<Fp2>,
    /// The batch transcript after the last fold's last message.
    pub sponge: Saved<Fp2>,
    /// The consumer claim chain under `Grouping::Shard`, a link a shard from
    /// 0; 0 under another grouping.
    pub chain: LaneDigest,
    /// Each call's program, in order.
    pub calls: Vec<String>,
}

/// One call over the lanes `lanes`, `body` reading them from `dp`.
pub(crate) fn call<T>(
    native: &mut Native,
    name: String,
    lanes: &[Fp],
    body: impl FnOnce(&mut Native, &mut Cursor) -> T,
) -> Result<T, Refusal> {
    let tape = native.tape_mut();
    tape.advice = lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect();
    native
        .call(name, ADVICE_ORIGIN, |b| body(b, &mut Cursor(0)))
        .map_err(Refusal::Call)
}

/// A carried sponge's lanes.
pub(crate) fn sponge_lanes(s: &Saved<Fp2>) -> Vec<Fp> {
    s.lanes.iter().map(|x| x.c0).collect()
}

/// A claim of values as `pcs_verify` holds one.
pub(crate) fn setup_claim(c: &Claim<Fp2>) -> SetupClaim {
    SetupClaim {
        rho: core::array::from_fn(|j| c.rho[j]),
        s: c.s,
    }
}

/// The folds of the opening `proof` of `shards` under `grouping`, natively
/// as the node runs them: `ROOT` resumed in the batch transcript `sponge`,
/// `PROFILE`, a `GROUP` a group, each reading `PROFILE`'s `B` profile,
/// `ROOT_END`, a `FOLD` a later level. `kinds` are the shards' (their
/// shapes `shards`'), `first` the first shard's statement position, which
/// the claim chain's links carry with each shard's kind. Returns what the
/// terminal and the merge take, or the first refusal, the plan's or a call's.
///
/// The bodies alone, over a batch of no shape as `pcs_verify::verify` takes
/// one: no O2a and every group a shard. The node's phase programs add O2a
/// and the mask around them (`node::batch`, `docs/spec/recursion.md` §5.1).
pub fn run(
    kinds: &[Kind],
    shards: &[Shard],
    grouping: Grouping,
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
) -> Result<Folded, Refusal> {
    run_with(kinds, shards, grouping, proof, first, sponge, true)
}

/// [`run`] with no `PROFILE`, each `GROUP` computing its own `B` profile:
/// the reference the shared profile is held to.
pub fn run_whole(
    kinds: &[Kind],
    shards: &[Shard],
    grouping: Grouping,
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
) -> Result<Folded, Refusal> {
    run_with(kinds, shards, grouping, proof, first, sponge, false)
}

fn run_with(
    kinds: &[Kind],
    shards: &[Shard],
    grouping: Grouping,
    proof: &Proof,
    first: u32,
    sponge: Saved<Fp2>,
    shared: bool,
) -> Result<Folded, Refusal> {
    let shapes = shapes(shards)?;
    assert_eq!(
        kinds.iter().map(Kind::shape).collect::<Vec<_>>(),
        shapes,
        "the kinds are the shards'"
    );
    let r = Root::new(kinds, grouping).ok_or(refused("no table plans the batch"))?;
    let schedule = r.plan.schedule.clone();
    check(
        proof.folds.len() == schedule.folds(),
        "the proof has the wrong folds",
    )?;
    let mut native = Native::new(Tape::default());
    let mut calls = Vec::new();

    // ROOT, in the batch transcript.
    let mut w = Lay(sponge_lanes(&sponge));
    lay_fold(&r.plan, &proof.folds[0], &mut w)?;
    let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
    let (mut pending, mut sponge) = call(&mut native, "ROOT".into(), &w.0, |b, cur| {
        let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
        let p = root(b, &r, &mut sp, cur);
        (p, b.save(sp))
    })?;
    calls.push("ROOT".to_string());

    // PROFILE: the `B` profile every GROUP reads, at the root's `ρ` and `r₂`.
    let profiled = match shared {
        true => {
            let w = Lay(native_lanes(&pending.lanes()));
            let plan = &r.plan;
            let f = call(&mut native, "PROFILE".into(), &w.0, |b, cur| {
                let p = Pending::load(b, plan, cur);
                profile(b, &r, &p)
            })?;
            calls.push("PROFILE".to_string());
            Some(f)
        }
        false => None,
    };

    // A GROUP a group, each extending the consumer claim chain under
    // `Grouping::Shard`.
    let mut chain = [Fp::ZERO; RATE];
    for g in 0..r.groups() {
        let group_of = &schedule.groups[g];
        let sh = &shards[group_of.shard];
        let columns = |c: &[(&pcs_verify::Commitment, usize)]| c.iter().map(|c| c.1).sum::<usize>();
        let from = columns(&sh.commitments[..group_of.commitments.start]);
        let to = from + columns(&sh.commitments[group_of.commitments.clone()]);
        let mut w = Lay(native_lanes(&pending.lanes()));
        let s = first + u32::try_from(group_of.shard).expect("a batch's shards are below 2^32");
        w.lanes(&[Fp::from_u64(s.into())]);
        w.lanes(&chain);
        if let Some(f) = &profiled {
            w.exts(f);
        }
        w.exts(sh.point);
        w.exts(&sh.values[from..to]);
        for (c, _) in &sh.commitments[group_of.commitments.clone()] {
            w.lanes(&c.0.concat());
        }
        let name = format!("GROUP({g})");
        let plan = &r.plan;
        let n = profiled.as_ref().map(Vec::len);
        let (p, link) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let mut p = Pending::load(b, plan, cur);
            let s = b.load(cur.take(1), 1)[0];
            let chi = b.load(cur.take(RATE), RATE);
            let chi: [Fp2; RATE] = core::array::from_fn(|j| chi[j]);
            let f = n.map(|n| b.load_ext(cur.take(2 * n), n));
            let read = group_with(b, &r, g, &mut p, f.as_deref(), cur);
            let next = match grouping {
                Grouping::Shard => claim_link(b, &chi, s, &r.kinds[group_of.shard], &read),
                Grouping::Commitment => chi,
            };
            (p, next)
        })?;
        pending = p;
        chain = link.map(|x| x.c0);
        calls.push(name);
    }

    // ROOT_END.
    let w = Lay(native_lanes(&pending.lanes()));
    let plan = &r.plan;
    let (mut passed, claim) = call(&mut native, "ROOT_END".into(), &w.0, |b, cur| {
        let p = Pending::load(b, plan, cur);
        root_end(b, &r, &p)
    })?;
    calls.push("ROOT_END".to_string());
    let mut claims = vec![setup_claim(&claim)];

    // A FOLD a later level, its input the successor before it.
    let mut vars = r.plan.mu();
    for h in 1..schedule.folds() {
        let plan = Plan::new(schedule.clone(), h);
        let mut w = Lay(sponge_lanes(&sponge));
        w.lanes(&native_lanes(&passed.lanes()));
        for p in &proof.folds[h - 1].successor {
            w.lanes(p);
        }
        lay_fold(&plan, &proof.folds[h], &mut w)?;
        let (pos_a, pos_s) = (sponge.absorbed, sponge.squeezed);
        let name = format!("FOLD({h})");
        let (out, saved) = call(&mut native, name.clone(), &w.0, |b, cur| {
            let (mut sp, _) = b.restore_load(cur.take(WIDTH), pos_a, pos_s);
            let prev = Passed::load(b, vars, false, cur);
            let out = fold(b, &plan, &mut sp, &prev, cur);
            (out, b.save(sp))
        })?;
        passed = out.0;
        claims.push(setup_claim(&out.1));
        sponge = saved;
        vars = plan.mu();
        calls.push(name);
    }
    Ok(Folded {
        claims,
        last: passed,
        sponge,
        chain,
        calls,
    })
}
