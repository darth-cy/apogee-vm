//! What a node costs, `docs/spec/orchestration.md` §1.4: [`cost`] counts
//! what a node of a class takes of the class's capacity to verify its items
//! — the plan's native run, laid out as [`crate::plan`] lays it but never
//! refused for its size — and prices the node's proof, its class's
//! statement at its heights, by the recursion design's §8.1 constants
//! ([`Price`]):
//!
//! ```text
//! GKR          4.3 million cells a CPU-s       each shard's committed and inner column entries
//! commitment   0.09 CPU-µs a committed entry   each shard's M, W and S columns times its rows
//! opening      0.72 CPU-µs a successor entry   the node's one batch, every fold's successor
//! ```
//!
//! The price is one a class: a node proves its class's statement whatever
//! it verified, its padding rows as any other. What grows with the items is
//! what they take of the capacity — rows, calls, advice — which decides
//! whether the class holds them ([`Cost::over`]).
//!
//! Without items, a run is [`estimate`]d from the table alone, each call by
//! its name. A join's fan-in is a deployment's parameter, `F`.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use constants::recursion::{NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use constraints::CircuitArtifact;
use pcs_verify::params::{GROUPING, OPEN_SLICE};
use pcs_verify::relation::Layout as Successor;
use pcs_verify::{Schedule, Shape};
use verifier_core::{Kind, NodeInput};

use crate::builder::LANE_BYTES;
use crate::class::{Class, Rows};
use crate::classes::{class_of, Parts};
use crate::image::FRAME_BYTES;
use crate::node::run::{run_in, Item, Run};
use crate::node::take::{Into as TakeInto, Link};
use crate::node::Sink;
use crate::plan::PlanError;
use crate::programs::frame::{BASE, NODE};
use crate::programs::response::pieces;
use crate::programs::shard::{self, INPUT_STRING};
use crate::programs::terminal::Term;
use crate::table::{names, string_pieces, Leaf, Table, BATCH_POSITIONS, OPENINGS_PIECES, TAIL_AT};

/// GKR, forward and backward: cells a CPU-second (the recursion design's
/// §8.1, 228 shard-seconds over the reference run's 3.62 billion cells).
pub const GKR_CELLS_PER_CPU_S: f64 = 4.3e6;

/// The commitment: CPU-µs a committed entry (§8.1, 28 shard-seconds over
/// 1.13 billion entries).
pub const COMMIT_CPU_US: f64 = 0.09;

/// The opening: CPU-µs a successor entry (§8.1 as stage A corrected it on
/// 2026-11-30: the reference block's one batched opening, 0.361 CPU-µs a
/// root-successor entry on its machine, ×2.01 to the reference box; 1.8
/// until then).
pub const OPEN_CPU_US: f64 = 0.72;

/// A node's proof at its class (`docs/spec/orchestration.md` §1.4): what the
/// class's statement `𝔫(c)` holds at its heights, which its CPU-seconds are
/// priced over. One a class: every node of it proves the same shards and
/// opens them as one batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Price {
    /// GKR's cells: each shard's committed columns' entries and each gate
    /// list's, `w_k·2^{n_k}`.
    pub cells: u64,
    /// Each shard's committed entries: its `M`, `W` and `S` columns times its
    /// rows.
    pub committed: u64,
    /// The opening's successor entries, every fold's: each fold's
    /// successor layout's `len`, its padding to the class left out.
    pub successor: u64,
}

impl Price {
    /// `class`'s: the registry's circuits at its heights, its node shape's
    /// schedule. Computed once a class.
    pub fn of(class: Class) -> Price {
        static PRICES: [OnceLock<Price>; Class::ALL.len()] =
            [const { OnceLock::new() }; Class::ALL.len()];
        let at = Class::ALL
            .iter()
            .position(|&c| c == class)
            .expect("a class is one of Class::ALL");
        *PRICES[at].get_or_init(|| Price::compute(class))
    }

    fn compute(class: Class) -> Price {
        let (mut cells, mut committed) = (0, 0);
        // A family at 0, `ZERO_WINDOWS`, proves no shard.
        for (f, h, count) in class.profile().families.into_iter().filter(|f| f.2 > 0) {
            let circuit = constraints::family_circuit(f, h.trailing_zeros()).unwrap_or_else(|| {
                panic!("{}: no circuit of family {f} at height {h}", class.name())
            });
            let (c, m) = shard(&circuit.artifact);
            cells += u64::from(count) * c;
            committed += u64::from(count) * m;
        }
        let kinds = class
            .shape()
            .unwrap_or_else(|| panic!("{}: the registry holds its node shape", class.name()));
        let shapes: Vec<Shape> = kinds.iter().map(Kind::shape).collect();
        let schedule = Schedule::new(&shapes, GROUPING)
            .unwrap_or_else(|| panic!("{}: a table plans its node shape", class.name()));
        let successor = (0..schedule.folds())
            .map(|h| Successor::new(&schedule.parts(h)).len as u64)
            .sum();
        Price {
            cells,
            committed,
            successor,
        }
    }

    /// GKR's CPU-seconds.
    pub fn gkr(&self) -> f64 {
        self.cells as f64 / GKR_CELLS_PER_CPU_S
    }

    /// The commitment's CPU-seconds.
    pub fn commitment(&self) -> f64 {
        self.committed as f64 * COMMIT_CPU_US / 1e6
    }

    /// The opening's CPU-seconds.
    pub fn opening(&self) -> f64 {
        self.successor as f64 * OPEN_CPU_US / 1e6
    }

    /// The proof's CPU-seconds: GKR, the commitment and the opening.
    pub fn cpu(&self) -> f64 {
        self.gkr() + self.commitment() + self.opening()
    }
}

/// A shard of `artifact`'s circuit: its GKR cells, its committed columns'
/// entries and each gate list's, `w_k·2^{n_k}` (the design's cells a row
/// times its rows); and its committed entries.
fn shard(artifact: &CircuitArtifact) -> (u64, u64) {
    let committed = (artifact.committed().len() as u64) << artifact.trace_vars;
    let inner: u64 = (1..=artifact.depth())
        .map(|k| u64::from(artifact.layer_width(k)) << artifact.layer_vars(k))
        .sum();
    (committed + inner, committed)
}

/// What a node of a class takes to verify its items
/// (`docs/spec/orchestration.md` §1.4), and its proof's price.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cost {
    pub class: Class,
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
    pub price: Price,
}

impl Cost {
    /// Its permutations: `RX_ROUNDS`' rows, sixteen a permutation.
    pub fn perms(&self) -> u64 {
        self.rows.rounds / 16
    }

    /// Its proof's CPU-seconds, its class's ([`Price::cpu`]).
    pub fn cpu(&self) -> f64 {
        self.price.cpu()
    }

    /// The first of the class's limits the node passes: the
    /// `PlanError::Capacity` [`crate::plan`] returns for the same items, in
    /// its order — the `K − 2` prover slots, the advice's `k` windows, one
    /// shard of each RX family — then the table's, an RX family's part at or
    /// above its height, which derivation refuses (`RxTableTooShort`); `None`
    /// where the class holds the node.
    pub fn over(&self) -> Option<PlanError> {
        let class = self.class;
        let capacity = |what, needs, has| Some(PlanError::Capacity { what, needs, has });
        let slots = u64::from(class.slots()) - 2;
        if self.calls > slots {
            return capacity("prover slots", self.calls, slots);
        }
        if self.advice > class.advice_bytes() {
            return capacity("advice bytes", self.advice, class.advice_bytes());
        }
        let heights = class.heights();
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

    /// Whether the class holds the node: no limit passed.
    pub fn fits(&self) -> bool {
        self.over().is_none()
    }
}

/// What a node of `table`'s class, at its menu, takes to verify `items`
/// under `input`, and its proof's price (`docs/spec/orchestration.md` §1.4):
/// the plan's native run, counted as the plan lays it out and never refused
/// for its size, which [`Cost::over`] holds to the class. Refused as the plan
/// refuses but for the capacity: the native run's refusal, a batch off the
/// menu among them (`Refusal::Menu`), or a call whose program the table
/// lacks.
pub fn cost(table: &Table, input: &NodeInput, items: &[Item]) -> Result<Cost, PlanError> {
    let run = run_in(table.layout, input, &table.leaf, items).map_err(PlanError::Refused)?;
    cost_of(table, &run)
}

/// [`cost`] of a run in hand, as [`crate::plan::lay`] lays one out: refused
/// only where a call's program is not in the table.
pub fn cost_of(table: &Table, run: &Run) -> Result<Cost, PlanError> {
    let class = table.class;
    let calls = &run.calls;
    assert!(
        calls.len() >= 2
            && calls[0].program == names::START
            && calls[calls.len() - 1].program == names::FINISH,
        "a run is START, its calls, FINISH"
    );
    let entry = |name: &str| {
        table
            .get(name)
            .ok_or_else(|| PlanError::NoProgram(name.into()))
    };
    let lane = u64::from(LANE_BYTES);
    // The advice's payload: the frame list of slots 1 to K − 2, FINISH's
    // data, then each call's.
    let slots = u64::from(class.slots()) - 2;
    let finish = &calls[calls.len() - 1];
    let mut advice = u64::from(FRAME_BYTES) * slots + lane * finish.data.len() as u64;
    let mut rows = entry(names::START)?
        .rows()
        .plus(&entry(names::FINISH)?.rows());
    let prover = &calls[1..calls.len() - 1];
    for call in prover {
        rows = rows.plus(&entry(&call.program)?.rows());
        advice += lane * call.data.len() as u64;
    }
    // Every slot's frame row, whether it runs or not.
    rows.io += u64::from(class.slots());
    Ok(Cost {
        class,
        rows,
        calls: prover.len() as u64,
        advice,
        table: table.rows(),
        price: Price::of(class),
    })
}

// -- an estimate from the table ----------------------------------------------------------

/// [`cost_of`] of a run known only by its phase calls' names, in order
/// (`docs/spec/orchestration.md` §1.4): `START`, each call then its `FLIP`,
/// `FINISH`, a frame row a slot among `RX_IO`'s, each call's data the most
/// its program reads at its data pointer (`table::Entry::data`), `FINISH`'s
/// too. Refused where a call's program is not in the table.
pub fn estimate(table: &Table, calls: &[String]) -> Result<Cost, PlanError> {
    let class = table.class;
    let entry = |name: &str| {
        table
            .get(name)
            .ok_or_else(|| PlanError::NoProgram(name.into()))
    };
    let (flip, finish) = (entry(names::FLIP)?, entry(names::FINISH)?);
    let slots = u64::from(class.slots()) - 2;
    let mut advice = u64::from(FRAME_BYTES) * slots + finish.data();
    let mut rows = entry(names::START)?.rows().plus(&finish.rows());
    for name in calls {
        let e = entry(name)?;
        rows = rows.plus(&e.rows()).plus(&flip.rows());
        advice += e.data();
    }
    rows.io += u64::from(class.slots());
    Ok(Cost {
        class,
        rows,
        calls: 2 * calls.len() as u64,
        advice,
        table: table.rows(),
        price: Price::of(class),
    })
}

// -- a join's fan-in ---------------------------------------------------------------------

/// The most children a join of `table`'s class holds
/// (`docs/spec/orchestration.md` §1.4, "The join holds `F`"): the largest
/// `F` whose run of `F` children, each at its most ([`worst_child`]), then
/// the join's last `PASS`, [`estimate`]d from the table, fits the class
/// ([`Cost::fits`]); 0 where not one child fits, or the table passes a
/// height. A deployment's `F` is at most it. Refused where a program a child
/// calls is not in the table.
pub fn fan_in(table: &Table) -> Result<usize, PlanError> {
    let child = worst_child(table)?;
    let mut f = 0;
    loop {
        let mut calls: Vec<String> = Vec::with_capacity((f + 1) * child.len() + 1);
        for _ in 0..=f {
            calls.extend(child.iter().cloned());
        }
        calls.push(names::PASS.into());
        // Each child adds calls, so a class's prover slots end the loop.
        if !estimate(table, &calls)?.fits() {
            return Ok(f);
        }
        f += 1;
    }
}

/// One child of a join at its most (`docs/spec/recursion.md` §4.4), its
/// phase calls as the join's native run makes them (`node::run`), each part
/// at its most, so that no child's run passes it:
///
/// - its proof's batch into `ctx0` ([`node_batch`]): over every node class
///   the table's leaf verifies, each program the most any of them calls;
/// - `OPEN(0, NODE)` of its header at that class's config, then
///   `CLOSE(0, NODE)`, `TAKE` and the costlier takeover `MERGE`;
/// - its lists: at most two open segments, each its costliest
///   `TAKE_SEGMENTS` and a `PASS`, and the costliest `TAKE_CLAIMS`;
/// - one block closed, at most one ending in each child
///   (`docs/spec/orchestration.md` §3.1): `OPEN(1, BASE)` at the table's
///   largest base header, its families the costliest the table opens, and
///   the costlier `CLOSE(1, BASE)`;
/// - `TAKE_END`.
///
/// Each program that runs at a sponge position, at its costliest.
pub fn worst_child(table: &Table) -> Result<Vec<String>, PlanError> {
    let leaf = &table.leaf;
    // The node statements the table verifies: classes whose config the
    // leaf's pairs cover and whose statement its batch bound holds.
    let classes: Vec<Class> = Class::ALL
        .into_iter()
        .filter(|c| {
            c.config().iter().all(|fh| leaf.pairs.contains(fh))
                && c.shape().is_some_and(|s| s.len() <= leaf.k)
        })
        .collect();
    if classes.is_empty() {
        return Err(PlanError::NoProgram(names::batch_begin(leaf.k)));
    }
    let mut most: BTreeMap<String, usize> = BTreeMap::new();
    for &class in &classes {
        let mut calls = node_batch(table, class)?;
        calls.extend(open_calls(table, 0, NODE, &class.config())?);
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for call in calls {
            *counts.entry(call).or_default() += 1;
        }
        for (call, n) in counts {
            let at = most.entry(call).or_default();
            *at = (*at).max(n);
        }
    }
    let mut calls: Vec<String> = most
        .into_iter()
        .flat_map(|(call, n)| std::iter::repeat_n(call, n))
        .collect();

    // The takeover.
    calls.push(names::CLOSE_NODE.into());
    calls.push(names::TAKE.into());
    calls.push(costliest(
        table,
        [true, false].map(|first| names::take_merge(first).to_string()),
    )?);
    // Its lists: two open segments, its claims' link.
    let segments = costliest(
        table,
        [TakeInto::Segs, TakeInto::First, TakeInto::Next].map(names::take_segments),
    )?;
    for _ in 0..2 {
        calls.push(segments.clone());
        calls.push(names::PASS.into());
    }
    calls.push(costliest(
        table,
        [Link::None, Link::First, Link::Next].map(names::take_claims),
    )?);

    // One block closed at the largest base header.
    let m = (1..=64)
        .rev()
        .find(|&m| table.get(&names::header(1, BASE, m)).is_some())
        .ok_or_else(|| PlanError::NoProgram(names::header(1, BASE, 1)))?;
    let mut opened: Vec<(u64, (u32, u32))> = Vec::new();
    for &(f, h) in table.circuits.keys() {
        if let Ok(name) = costliest(table, (1..=8u8).map(|a| names::identity(f, h, a))) {
            let r = table.get(&name).expect("costliest is held").rows();
            opened.push((r.arith, (f, h)));
        }
    }
    opened.sort_unstable_by(|a, b| b.cmp(a));
    let families: Vec<(u32, u32)> = opened.into_iter().take(m).map(|(_, fh)| fh).collect();
    if families.len() < m {
        return Err(PlanError::NoProgram(names::header(1, BASE, m)));
    }
    calls.extend(open_calls(table, 1, BASE, &families)?);
    calls.push(costliest(
        table,
        [true, false].map(|first| names::close(first).to_string()),
    )?);
    calls.push(names::TAKE_END.into());
    Ok(calls)
}

/// The batch of `class`'s node statement, `𝔫(class)`, into `ctx0` as a
/// join verifies a child's proof: [`batch_calls`] over its families, each
/// its count of shards, its public strings a node's input and journal.
fn node_batch(table: &Table, class: Class) -> Result<Vec<String>, PlanError> {
    let shards: Vec<(u32, u32)> = class
        .profile()
        .families
        .iter()
        .flat_map(|&(f, h, count)| std::iter::repeat_n((f, h), count as usize))
        .collect();
    batch_calls(
        table,
        &shards,
        [NODE_INPUT_BYTES, NODE_JOURNAL_BYTES],
        Sink::Ctx(0),
    )
}

/// A batch of `shards` as the native run calls it (`node::run`), its
/// strings `[input, output]` bytes long where it holds their windows: its
/// `BATCH_BEGIN(K)`; each shard's `STATEMENT`, `SHARD`, `SHARD_END` and,
/// for a public window, its string's `WORDS`; the opening's `OPENINGS`
/// pieces, `ROOT(μ)` at the batch's own successor size, `PROFILE`, a
/// `GROUP(κ)` a shard, an `OPENSLICE` a slice of its root blocks,
/// `ROOT_END(μ)` and the tail of `μ`; the costlier `MERGE`; and
/// `BATCH_END(sink)`. Each program that runs at a sponge position, at its
/// costliest. Refused where a program is not in the table, or no root level
/// lays the batch out.
pub fn batch_calls(
    table: &Table,
    shards: &[(u32, u32)],
    strings: [usize; 2],
    sink: Sink,
) -> Result<Vec<String>, PlanError> {
    let leaf = &table.leaf;
    let no_root = || PlanError::NoProgram(names::root_mu(0, 0));
    let shard_end = costliest(table, BATCH_POSITIONS.map(names::shard_end))?;
    let mut calls = vec![names::batch_begin(leaf.k)];
    let mut kinds = Vec::with_capacity(shards.len());
    for &(f, h) in shards {
        let v = h.trailing_zeros();
        let circuit = constraints::family_circuit(f, v)
            .ok_or_else(|| PlanError::NoProgram(names::shard(f, v)))?;
        let ell = shard::Shape::of(&circuit.artifact).memory_lanes;
        calls.push(costliest(
            table,
            (1..=8u8).map(|g| names::statement(ell, g)),
        )?);
        calls.push(names::shard(f, v));
        calls.push(shard_end.clone());
        if let Some((string, ..)) = shard::public(f) {
            let bytes = match string {
                INPUT_STRING => strings[0],
                _ => strings[1],
            };
            for (n, last) in string_pieces(bytes.div_ceil(7)) {
                calls.push(names::words(string, n, last));
            }
        }
        kinds.push(Kind::of(&circuit.artifact));
    }

    // The opening.
    let blocks = kinds
        .iter()
        .map(|k| Parts::of(k).map(|p| p.blocks))
        .sum::<Option<usize>>()
        .ok_or_else(no_root)?;
    let slices = blocks.div_ceil(OPEN_SLICE);
    let (mut left, mut first) = (slices, true);
    while left > 0 {
        let n = *OPENINGS_PIECES
            .iter()
            .rev()
            .find(|&&p| p <= left)
            .expect("a piece of 1 fits");
        calls.push(costliest(
            table,
            BATCH_POSITIONS.map(|at| names::openings(at, n, first)),
        )?);
        first = false;
        left -= n;
    }
    let (mu, _) = class_of(&kinds).map_err(|_| no_root())?;
    let mu = mu as usize;
    calls.push(costliest(
        table,
        BATCH_POSITIONS.map(|at| names::root_mu(mu, at)),
    )?);
    calls.push(names::PROFILE.into());
    calls.extend(kinds.iter().map(names::group_kind));
    calls.extend((0..slices).map(|s| names::openslice(s == 0)));
    calls.push(names::root_end_mu(mu));
    calls.extend(tail(leaf, mu)?);
    calls.push(costliest(
        table,
        [true, false].map(|first| names::merge(first).to_string()),
    )?);
    calls.push(names::batch_end(sink));
    Ok(calls)
}

/// `OPEN(ctx, kind)` of a header of `families` (`docs/spec/recursion.md`
/// §4.2), its walk as `open::run::plan` lays it: `HEADER`, each family's
/// `IDENTITY`, `ADMIT`, `KEY`, `GLOBAL`, `BOUNDARY` and `OPEN_END`.
fn open_calls(
    table: &Table,
    ctx: usize,
    kind: u64,
    families: &[(u32, u32)],
) -> Result<Vec<String>, PlanError> {
    let m = families.len();
    let mut calls = vec![names::header(ctx, kind, m)];
    for &(f, h) in families {
        calls.push(costliest(
            table,
            (1..=8u8).map(|a| names::identity(f, h, a)),
        )?);
    }
    calls.push(costliest(
        table,
        (1..=8u8).map(|a| names::admit(kind, m, a)),
    )?);
    calls.push(names::KEY.into());
    calls.push(costliest(table, (1..=8u8).map(names::global))?);
    calls.push(costliest(table, (1..=8u8).map(names::boundary))?);
    calls.push(names::open_end(ctx));
    Ok(calls)
}

/// The tail of successor size `μ` as the native run calls it: every
/// `FOLD`, the `TERMINAL`, then the response's walk.
fn tail(leaf: &Leaf, mu: usize) -> Result<Vec<String>, PlanError> {
    let (plan, _) = leaf
        .roots
        .get(&mu)
        .ok_or_else(|| PlanError::NoProgram(names::root_end_mu(mu)))?;
    let schedule = plan.schedule.clone();
    let mu32 = mu as u32;
    let mut out: Vec<String> = (1..schedule.folds())
        .map(|h| names::fold(mu32, h, TAIL_AT))
        .collect();
    out.push(names::terminal(mu32, TAIL_AT));
    let term = Term::new(&schedule);
    let (bits, k, _) = term.lanes();
    let (bulk, r) = pieces(term.tm.m, k);
    out.extend(bulk.into_iter().map(|n| names::response(bits, n)));
    out.push(names::response_end(bits, r));
    Ok(out)
}

/// The costliest of `names` the table holds, by `RX_ARITH`, then
/// `RX_ROUNDS`; refused, naming the first, where it holds none of them.
fn costliest(table: &Table, names: impl IntoIterator<Item = String>) -> Result<String, PlanError> {
    let mut first: Option<String> = None;
    let mut best: Option<((u64, u64), String)> = None;
    for name in names {
        match table.get(&name) {
            Some(entry) => {
                let r = entry.rows();
                let key = (r.arith, r.rounds);
                if best.as_ref().is_none_or(|(k, _)| key > *k) {
                    best = Some((key, name));
                }
            }
            None => {
                first.get_or_insert(name);
            }
        }
    }
    match best {
        Some((_, name)) => Ok(name),
        None => Err(PlanError::NoProgram(first.unwrap_or_default())),
    }
}
