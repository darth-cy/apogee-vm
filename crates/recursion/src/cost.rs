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
//! its name, and a class's [`fan_in`] is the most children a join of it
//! holds by that estimate.

use std::sync::OnceLock;

use constants::family;
use constants::recursion::NODE_INPUT_BYTES;
use constraints::CircuitArtifact;
use pcs_verify::params::GROUPING;
use pcs_verify::relation::Layout as Successor;
use pcs_verify::{Schedule, Shape};
use verifier_core::node::legacy::NODE_JOURNAL_BYTES;
use verifier_core::{Kind, NodeInput};

use crate::builder::LANE_BYTES;
use crate::class::{Class, Rows};
use crate::image::FRAME_BYTES;
use crate::node::batch::root_class;
use crate::node::run::{run_in, Item, Refusal, Run};
use crate::node::Sink;
use crate::plan::PlanError;
use crate::programs::frame::NODE;
use crate::programs::open::rank;
use crate::programs::opening::Root;
use crate::programs::response::pieces;
use crate::programs::shard::{INPUT_STRING, OUTPUT_STRING};
use crate::programs::terminal::Term;
use crate::table::{names, output_pieces, position, string_pieces, Table, TAIL_AT};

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
    let run = run_in(table.layout, input, &table.shapes(), items).map_err(PlanError::Refused)?;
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

/// A child's calls in a join (`docs/spec/recursion.md` §4.2–§4.4), named as
/// the native run names them (`node::run`), its node of class `child`:
/// `OPEN(0, NODE)` of its statement, at the positions its class fixes; its
/// one batch under `𝔫(child)`, every position marked, its `MERGE` the
/// node's first claim where `first`; then `CLOSE(0, NODE)`, `TAKE`, the
/// takeover's `MERGE` and its lists' walks, at one claim and no segment, a
/// leaf's lists. Refused, `Refusal::Menu`, where the table's menu does not
/// join `child`.
pub fn child_calls(table: &Table, child: Class, first: bool) -> Result<Vec<String>, PlanError> {
    let (mut calls, merge) = child_of(table, child)?;
    if first {
        calls[merge] = names::merge(true).into();
    }
    Ok(calls)
}

/// [`child_calls`] of a child after the first, and where its `MERGE` is.
fn child_of(table: &Table, child: Class) -> Result<(Vec<String>, usize), PlanError> {
    // The menu's shapes begin with its classes' node shapes, in its order
    // (`Menu::shapes`).
    let Some(s) = table.menu.classes.iter().position(|&c| c == child) else {
        return Err(PlanError::Refused(Refusal::Menu(child.shape())));
    };
    let kinds = table.shapes().swap_remove(s);
    // The table opens its menu's classes' configs.
    let circuit = |f: u32, h: u32| &table.circuits[&(f, h)];

    // OPEN(0, NODE): the identity sponge holds 2m + 9 lanes after HEADER,
    // the global sponge 3m + 11, io's 2 + 148 + 2 after the child's input
    // (`table::open_programs`).
    let config = child.config();
    let m = config.len();
    let mut calls = vec![names::header(0, NODE, m)];
    let mut a = 2 * m + 9;
    for &(f, h) in &config {
        calls.push(names::identity(f, h, position(a)));
        a += 2 + circuit(f, h).setup_lanes;
    }
    calls.push(names::admit(NODE, m, position(a)));
    calls.push(names::child_input(2));
    let at = position(2 + NODE_INPUT_BYTES.div_ceil(7) + 2);
    for (n, last) in output_pieces(NODE_JOURNAL_BYTES.div_ceil(7)) {
        calls.push(names::output(n, at, 2, last));
    }
    let mut g = 3 * m + 11;
    calls.push(names::global(position(g)));
    g += 20;
    let mut statement = child.profile().families;
    statement.sort_by_key(|&(f, ..)| rank(f));
    for &(f, h, count) in &statement {
        calls.push(names::family(f));
        let lanes = circuit(f, h).memory_lanes;
        for _ in 0..count {
            calls.push(names::commitment(lanes, position(g)));
            g += 2 + lanes;
            calls.push(names::position(f, h));
        }
    }
    calls.push(names::boundary(position(g)));
    calls.push(names::statement_end(0));

    // Its batch: a SHARD and its SHARD_END a shard, the batch sponge at 6
    // lanes after O1 and 10 more after each O2; a public window's string's
    // WORDS, a node input and a journal; the root fold, the tail, the
    // response's walk, MERGE and BATCH_END(0).
    calls.push(names::BATCH_BEGIN.into());
    let mut shards = 0;
    for &(f, h, count) in &statement {
        for _ in 0..count {
            calls.push(names::shard(f, h.trailing_zeros()));
            calls.push(names::shard_end(position(6 + 10 * shards)));
            shards += 1;
            let string = match f {
                family::PUBLIC_INPUT => Some((INPUT_STRING, NODE_INPUT_BYTES)),
                family::PUBLIC_OUTPUT => Some((OUTPUT_STRING, NODE_JOURNAL_BYTES)),
                _ => None,
            };
            if let Some((string, bytes)) = string {
                for (n, last) in string_pieces(bytes.div_ceil(7)) {
                    calls.push(names::words(string, n, last));
                }
            }
        }
    }
    let root = Root::new(&kinds, GROUPING).expect("the table plans its menu's shapes");
    calls.push(names::root(s, position(6 + 10 * shards)));
    calls.push(names::profile(s));
    calls.extend((0..root.groups()).map(|g| names::group(s, g)));
    calls.push(names::root_end(s));
    let schedule = &root.plan.schedule;
    let mu = root_class(schedule).trailing_zeros();
    calls.extend((1..schedule.folds()).map(|h| names::fold(mu, h, TAIL_AT)));
    calls.push(names::terminal(mu, TAIL_AT));
    let term = Term::new(schedule);
    let (bits, k, _) = term.lanes();
    let (bulk, r) = pieces(term.tm.m, k);
    calls.extend(bulk.into_iter().map(|n| names::response(bits, n)));
    calls.push(names::response_end(bits, r));
    let merge = calls.len();
    calls.push(names::merge(false).into());
    calls.push(names::batch_end(Sink::Ctx(0)));

    // The takeover: one claim, no segment.
    calls.extend([
        names::CLOSE_NODE.to_string(),
        names::TAKE.to_string(),
        names::take_merge(false).to_string(),
        names::take_claims(1, false),
        names::take_claims(0, true),
        names::take_segments(0, Sink::Segs, true),
    ]);
    Ok((calls, merge))
}

/// A join's calls over children of `children`'s classes, in order, each a
/// leaf's lists ([`child_calls`]): the first child's batch makes the node's
/// first claim.
pub fn join_calls(table: &Table, children: &[Class]) -> Result<Vec<String>, PlanError> {
    let mut each: Vec<(Class, Vec<String>, usize)> = Vec::new();
    let mut calls = Vec::new();
    for (j, &child) in children.iter().enumerate() {
        if !each.iter().any(|e| e.0 == child) {
            let (list, merge) = child_of(table, child)?;
            each.push((child, list, merge));
        }
        let (_, list, merge) = each.iter().find(|e| e.0 == child).expect("made above");
        calls.extend(list.iter().cloned());
        if j == 0 {
            calls[*merge] = names::merge(true).into();
        }
    }
    Ok(calls)
}

/// `table`'s class's **fan-in** (`docs/spec/orchestration.md` §1, §1.4):
/// the most children a join of it holds by its table's [`estimate`], of the
/// class on its menu that it holds most of, each child's lists a leaf's;
/// 0 where it holds none. The first limit a child more passes
/// ([`Cost::over`]) sets it: at the reference menus `RX_ARITH`, at a
/// seventh `N20` child in either class. What holds a join's real items is
/// [`cost`] over them, asked as the join forms.
pub fn fan_in(table: &Table) -> usize {
    let mut most = 0;
    for &child in &table.menu.classes {
        let Ok((later, merge)) = child_of(table, child) else {
            continue;
        };
        let mut calls = later.clone();
        calls[merge] = names::merge(true).into();
        let mut n = 0;
        // Each child takes slots, so the slots end the count.
        while estimate(table, &calls).is_ok_and(|c| c.fits()) {
            n += 1;
            calls.extend(later.iter().cloned());
        }
        most = most.max(n);
    }
    most
}
