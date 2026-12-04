//! A class's table, `docs/spec/recursion.md` §6.4: the programs
//! [`table`] emits for a class and its leaf's parameters, in a fixed order, which the
//! image concatenates into `.apogee.rx` (§2.2) and the plan's frames name by
//! their offsets (§6.5).
//!
//! Every program is emitted once, under its spec and the class's limits
//! ([`Class::limits`]), and named by its parameters ([`names`]), the names
//! the native run gives its calls: a plan finds each call's program here by
//! its name. What a class's table holds:
//!
//! ```text
//! START, FINISH, FLIP                       the fixed slots and the flip, at the class's layout
//! OPEN(k, kind)                             for each config the table opens: a node class's,
//!                                           NODE into ctx0; a profile's, BASE into ctx0 and ctx1
//!   HEADER(k), STATEMENT_END(k)             a context's; the walk between them is both's
//!   IDENTITY, ADMIT, WINDOW                 at the positions the config fixes
//!   STRING, GLOBAL, COMMITMENT, BOUNDARY    a base block's at every position its counts and
//!                                           strings may put them; a node's at its one; the
//!                                           output's bulk pieces of 64 and 8 lanes alone
//!   FAMILY, POSITION                        one each for the families the key table holds;
//!                                           FAMILY(f) of INIT_TEARDOWN and ZERO_WINDOWS, and
//!                                           POSITION(f, h) a window family's (f, h)
//! BATCH_BEGIN, SHARD(f, h), SHARD_END(at)   a SHARD a (f, h) of the leaf's pairs; at 2, 4, 6, 8
//! WORDS(string, n, last)                    both public strings, every piece
//! ROOT, PROFILE, GROUP, ROOT_END            a shape's (§5.1), ROOT at 2, 4, 6, 8
//! FOLD, TERMINAL, RESPONSE, RESPONSE_END    one tail a root class, at position 4; its walk
//! MERGE, BATCH_END, CLOSE, TAKE, …          the fixed programs; TAKE's walks in powers of two
//! ```
//!
//! The circuits' digests `IDENTITY` absorbs are constants of the table,
//! [`Table::circuits`], `verifier_core::circuit_digest` over the registry at
//! emission (`open::Circuit::of`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

use field::Fp;
use pcs_verify::params::Grouping;
use program::rx::{IoMask, RxOp};
use transcript::RATE;
use verifier_core::Kind;

use crate::builder::LANE_BYTES;
use crate::class::{Class, Rows};
use crate::classes;
use crate::emit::{self, Emit, EmitError, Program, Spec};
use crate::node::take::{Into as TakeInto, Link};
use crate::node::{self, batch, specs, Layout, Sink};
use crate::programs::open::Circuit;
use crate::programs::opening::data::rank_steps;
use crate::programs::opening::generic::KindAt;
use crate::programs::opening::terms::profile_len;
use crate::programs::opening::{Plan, Root};
use crate::programs::response::pieces;
use crate::programs::shard::{self, INPUT_STRING, OUTPUT_STRING};
use crate::programs::terminal::Term;

/// The programs' names (`docs/spec/recursion.md` §6.4): one function a
/// program kind, over the parameters that make two programs differ. The
/// native run names its calls with them (`node::run`), so the plan finds a
/// call's program in the table by its name. `k` is the block context
/// `HEADER` and `STATEMENT_END` open, `ctx0` or `ctx1`, which no other `OPEN`
/// program names; a position is a carried sponge's `absorbed` count, 1 to 8.
pub mod names {
    use super::Sink;
    use super::{Link, TakeInto};
    use crate::programs::frame::BASE;

    pub const START: &str = "START";
    pub const FINISH: &str = "FINISH";
    pub const FLIP: &str = "FLIP";
    pub const BATCH_BEGIN: &str = "BATCH_BEGIN";

    /// `BATCH_BEGIN(K)`, `K` the leaf's batch bound.
    pub fn batch_begin(k: usize) -> String {
        format!("BATCH_BEGIN({k})")
    }

    /// `STATEMENT(ℓ, g)`: a position's G6a, its memory commitment of `ℓ`
    /// lanes, the global sponge at `g`.
    pub fn statement(ell: usize, g: u8) -> String {
        format!("STATEMENT({ell}, {g})")
    }
    pub const CLOSE_NODE: &str = "CLOSE(0, NODE)";
    pub const TAKE: &str = "TAKE";

    fn kind(kind: u64) -> &'static str {
        match kind {
            BASE => "",
            _ => ", NODE",
        }
    }

    /// `HEADER(k, kind, m)` of a `kind` statement into `ctx_k`: with
    /// [`open_end`], the only `OPEN` programs of a context
    /// (`docs/spec/recursion.md` §4.2).
    pub fn header(k: usize, kind_: u64, m: usize) -> String {
        format!("HEADER(ctx{k}, {m}{})", kind(kind_))
    }

    /// `IDENTITY(f, h)`, the identity sponge at `a`.
    pub fn identity(f: u32, h: u32, a: u8) -> String {
        format!("IDENTITY({f}, {h}, {a})")
    }

    /// `ADMIT(kind, m)`, the identity sponge at `a`.
    pub fn admit(kind_: u64, m: usize, a: u8) -> String {
        format!("ADMIT({m}, {a}{})", kind(kind_))
    }

    /// `KEY`: the key root and the final cursor.
    pub const KEY: &str = "KEY";

    /// `GLOBAL`, the global sponge at `g`.
    pub fn global(g: u8) -> String {
        format!("GLOBAL({g})")
    }

    /// `BOUNDARY(g)`, the segment's `g_b` at `g`.
    pub fn boundary(g: u8) -> String {
        format!("BOUNDARY({g})")
    }

    /// `OPEN_END(k)`, which seals the statement's values into `ctx_k`.
    pub fn open_end(k: usize) -> String {
        format!("OPEN_END(ctx{k})")
    }

    /// `SHARD(f, h)`, `h = 2^v`.
    pub fn shard(f: u32, v: u32) -> String {
        format!("SHARD({f}, 2^{v})")
    }

    /// `SHARD_END(at)`.
    pub fn shard_end(at: u8) -> String {
        format!("SHARD_END({at})")
    }

    /// `WORDS(string, n, last)`, `string` 0 for the input, 1 the output.
    pub fn words(string: u64, n: usize, last: bool) -> String {
        format!("WORDS({string}, {n}, {last})")
    }

    /// `OPENINGS(at, n)`, the first from the shards' end where `first`.
    pub fn openings(at: u8, n: usize, first: bool) -> String {
        format!("OPENINGS({at}, {n}, {first})")
    }

    /// `ROOT(μ, at)`, generic over `ρ`.
    pub fn root_mu(mu: usize, at: u8) -> String {
        format!("ROOT(2^{mu}, {at})")
    }

    /// `ROOT_END(μ)`.
    pub fn root_end_mu(mu: usize) -> String {
        format!("ROOT_END(2^{mu})")
    }

    /// The generic root's `PROFILE`, one a table.
    pub const PROFILE: &str = "PROFILE";

    /// `GROUP(κ)`, `κ = (v, |M|, |W|, |S|)`.
    pub fn group_kind(k: &verifier_core::Kind) -> String {
        let [m, w, s] = k.columns;
        format!("GROUP({}, {m}, {w}, {s})", k.num_vars)
    }

    /// `OPENSLICE`, the first once every group ran where `first`.
    pub fn openslice(first: bool) -> String {
        format!("OPENSLICE({first})")
    }

    /// `FOLD(h)` of the tail of root class `2^μ`, the batch sponge at `at`.
    pub fn fold(mu: u32, h: usize, at: u8) -> String {
        format!("FOLD(2^{mu}, {h}, {at})")
    }

    /// `TERMINAL` of the tail of root class `2^μ`.
    pub fn terminal(mu: u32, at: u8) -> String {
        format!("TERMINAL(2^{mu}, {at})")
    }

    /// `RESPONSE(w, n)`, fields of `w` bits, `⌊63/w⌋` a lane.
    pub fn response(w: u32, n: usize) -> String {
        format!("RESPONSE({w}, {n})")
    }

    /// `RESPONSE_END(w, r)`.
    pub fn response_end(w: u32, r: usize) -> String {
        format!("RESPONSE_END({w}, {r})")
    }

    /// A batch's `MERGE`, the node's first claim or not.
    pub fn merge(first: bool) -> &'static str {
        match first {
            true => "MERGE(first)",
            false => "MERGE",
        }
    }

    /// `BATCH_END(sink)`.
    pub fn batch_end(sink: Sink) -> String {
        match sink {
            Sink::Ctx(k) => format!("BATCH_END({k})"),
            Sink::Segs => "BATCH_END(segs)".into(),
        }
    }

    /// `CLOSE(1, BASE)`, the node's first claim or not.
    pub fn close(first: bool) -> &'static str {
        match first {
            true => "CLOSE(1, BASE, first)",
            false => "CLOSE(1, BASE)",
        }
    }

    /// `PASS`: `ctx1`'s merged segment passed up.
    pub const PASS: &str = "PASS";

    /// The takeover's `MERGE`.
    pub fn take_merge(first: bool) -> &'static str {
        match first {
            true => "MERGE(first, take)",
            false => "MERGE(take)",
        }
    }

    /// `TAKE_CLAIMS(link)`.
    pub fn take_claims(link: Link) -> String {
        format!("TAKE_CLAIMS({link:?})")
    }

    /// `TAKE_SEGMENTS(into)`.
    pub fn take_segments(into: TakeInto) -> String {
        format!("TAKE_SEGMENTS({into:?})")
    }

    /// `TAKE_END`.
    pub const TAKE_END: &str = "TAKE_END";
}

/// The batch sponge's positions before a shard's `O2`: O1 is 6 lanes and
/// each O2 10, so 6, 8, 2, 4 (§4.3). `SHARD_END` and `ROOT` run at each.
pub const BATCH_POSITIONS: [u8; 4] = [2, 4, 6, 8];

/// Where `ROOT` and every `FOLD` leave the batch sponge, at the end of `s`'s
/// four lanes after a squeeze: the one position of `FOLD` and `TERMINAL`.
pub const TAIL_AT: u8 = 4;

/// A string piece's sizes in lanes (`docs/spec/recursion.md` §4.2, §4.3):
/// the bulk pieces `8·2^j` up to 256, which keep a sponge's position, and
/// the last piece's, below 8.
pub const BULK: [usize; 6] = [256, 128, 64, 32, 16, 8];

/// The position after `t ≥ 1` lanes absorbed from a fresh sponge: the lanes
/// in its open rate block, 1 to 8 (`builder::Saved::absorbed`).
pub fn position(t: usize) -> u8 {
    assert!(t > 0, "a carried sponge has absorbed");
    ((t - 1) % RATE + 1) as u8
}

/// The output's bulk pieces in `OPEN` (`docs/spec/recursion.md` §4.2 item
/// 4, §6.4 item 4): 64 and 8 lanes alone, since its programs are at eight
/// positions; a long output takes more calls.
pub const OUTPUT_BULK: [usize; 2] = [64, 8];

/// A string of `lanes` lanes as `OPEN`'s input and `WORDS` cut it: bulk
/// pieces, largest first, then the last, below 8.
pub fn string_pieces(lanes: usize) -> Vec<(usize, bool)> {
    pieces_of(lanes, &BULK)
}

/// The output of `lanes` lanes as `OPEN` cuts it: bulk pieces of
/// [`OUTPUT_BULK`], largest first, then the last, below 8.
pub fn output_pieces(lanes: usize) -> Vec<(usize, bool)> {
    pieces_of(lanes, &OUTPUT_BULK)
}

/// `lanes` cut into the largest of `bulk` that fit, the last 8, then the
/// last piece, below 8.
fn pieces_of(mut lanes: usize, bulk: &[usize]) -> Vec<(usize, bool)> {
    let mut out = Vec::new();
    while lanes >= 8 {
        let n = *bulk.iter().find(|&&n| n <= lanes).expect("8 fits");
        out.push((n, false));
        lanes -= n;
    }
    out.push((lanes, true));
    out
}

/// One program of a table: its name, its first op's rpc, its records and
/// counts, and the spec it was emitted under; and, once asked, the data a
/// call of it reads.
#[derive(Clone, Debug)]
pub struct Entry {
    pub rpc: u64,
    pub program: Program,
    pub spec: Spec,
    /// [`Entry::data`], read from the records once it is asked.
    data: OnceLock<u64>,
}

impl Entry {
    /// Its ops, a whole call's `COUNT`.
    pub fn ops(&self) -> u32 {
        u32::try_from(self.program.records.len()).expect("a program has fewer than 2^20 ops")
    }

    /// Its rows of each RX family.
    pub fn rows(&self) -> Rows {
        Rows::of(&self.program.counts)
    }

    /// The bytes a call of it reads at its data pointer: the end of the
    /// furthest lane its loads reach past `dp` (`docs/spec/rx.md` §2.3), so
    /// the data the plan lays out for one of its calls
    /// (`docs/spec/recursion.md` §2.4, §6.5). A load at an absolute address,
    /// the ledger's, reads none.
    pub fn data(&self) -> u64 {
        *self.data.get_or_init(|| data_of(&self.program.records))
    }
}

/// The end of the furthest lane `records`' loads reach past `dp`.
fn data_of(records: &[loader::RxRecord]) -> u64 {
    let lane = u64::from(LANE_BYTES);
    let mut end = 0;
    for record in records {
        let RxOp::Io(io) = RxOp::decode(record) else {
            continue;
        };
        let mask = IoMask::unpack(io.mask_a, io.mask_b).expect("an admitted op's masks");
        if mask.abs {
            continue;
        }
        for (j, slot) in mask.lanes.iter().enumerate() {
            if slot.acc && !slot.st {
                // Slot j's lane at base + 8j, in `Fp`: the base is below 0
                // where slot 0 is not the op's first lane.
                let at = Fp::from_u64(io.base) + Fp::from_u64(lane * j as u64);
                end = end.max(at.to_u64() + lane);
            }
        }
    }
    end
}

/// A class's table: its programs in order, op `t` of program `j`
/// at rpc `entries[j].rpc + t`.
#[derive(Clone, Debug)]
pub struct Table {
    pub class: Class,
    /// The leaf's parameters the table was emitted at.
    pub leaf: Leaf,
    /// Where the class's image puts the frames and the ledger, which the
    /// programs address.
    pub layout: Layout,
    pub entries: Vec<Entry>,
    /// `IDENTITY`'s and `POSITION`'s constants of each `(f, h)` of the
    /// configs the table opens, the circuit digest among them.
    pub circuits: BTreeMap<(u32, u32), Circuit>,
    index: BTreeMap<String, usize>,
}

impl Table {
    /// The program named `name`.
    pub fn get(&self, name: &str) -> Option<&Entry> {
        self.index.get(name).map(|&j| &self.entries[j])
    }

    /// Its rows of each RX family: every program's, which the family's
    /// program table holds below its height (`docs/spec/rx.md` §3.2).
    pub fn rows(&self) -> Rows {
        self.entries
            .iter()
            .fold(Rows::default(), |acc, e| acc.plus(&e.rows()))
    }

    /// Its programs' records, in order: the section `.apogee.rx`.
    pub fn programs(&self) -> impl Iterator<Item = &Program> {
        self.entries.iter().map(|e| &e.program)
    }
}

/// Why a class's table could not be emitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableError {
    /// A family of a config or a shape with no registered circuit at its
    /// height.
    NoCircuit { family: u32, height: u32 },
    /// A menu shape no table plans (`pcs_verify::Schedule::new`).
    NoPlan(Vec<Kind>),
    /// A successor size of the class set's range that a schedule plans but
    /// no template batch reaches (`recursion::classes::templates`): a leaf
    /// without its programs would refuse a legal batch, so none is built.
    NoTemplate { mu: u32 },
    /// The compiler refused a program, or it is beyond the class's limits.
    Emit { program: String, error: EmitError },
}

impl fmt::Display for TableError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            TableError::NoCircuit { family, height } => {
                write!(f, "no circuit of family {family} at height {height}")
            }
            TableError::NoPlan(kinds) => {
                write!(f, "no table plans a shape of {} positions", kinds.len())
            }
            TableError::NoTemplate { mu } => {
                write!(f, "no template batch reaches successor size 2^{mu}")
            }
            TableError::Emit { program, error } => write!(f, "{program}: {error}"),
        }
    }
}

impl std::error::Error for TableError {}

/// The programs as they are emitted, each once, in order.
struct Emitted {
    class: Class,
    entries: Vec<Entry>,
    index: BTreeMap<String, usize>,
    circuits: BTreeMap<(u32, u32), Circuit>,
    rpc: u64,
}

impl Emitted {
    /// `body` emitted as `name` under `spec` at the class's limits, unless a
    /// program of that name is in already.
    fn add(
        &mut self,
        name: String,
        spec: &Spec,
        body: impl FnOnce(&mut Emit),
    ) -> Result<(), TableError> {
        if self.index.contains_key(&name) {
            return Ok(());
        }
        let spec = Spec {
            limits: self.class.limits(),
            ..spec.clone()
        };
        let program = emit::program(&name, &spec, body).map_err(|error| TableError::Emit {
            program: name.clone(),
            error,
        })?;
        let rpc = self.rpc;
        self.rpc += program.records.len() as u64;
        self.index.insert(name, self.entries.len());
        self.entries.push(Entry {
            rpc,
            program,
            spec,
            data: OnceLock::new(),
        });
        Ok(())
    }
}

/// The registry's circuit of family `f` at height `h`.
fn registered(f: u32, h: u32) -> Result<verifier_core::FamilyCircuit, TableError> {
    let none = TableError::NoCircuit {
        family: f,
        height: h,
    };
    if !h.is_power_of_two() {
        return Err(none);
    }
    constraints::family_circuit(f, h.trailing_zeros()).ok_or(none)
}

/// A leaf's parameters (`docs/spec/recursion.md` §4.3, §5.1, §6.4): its
/// class, its batch bound `K`, the supported `(family, height)` pairs and
/// their kinds, the generic opening's fixed widths, and each successor size
/// `μ` its class set reaches — a batch's root plan at `μ`, which `ROOT(μ)`
/// and the tail of `μ` are compiled from, and the band of `ρ` at `μ`. What
/// [`table`] emits from and the native run names its calls by.
#[derive(Clone, Debug)]
pub struct Leaf {
    pub class: Class,
    pub k: usize,
    pub pairs: Vec<(u32, u32)>,
    pub kinds: Vec<KindAt>,
    pub generic: batch::Generic,
    pub roots: BTreeMap<usize, (Plan, (usize, usize))>,
}

impl Leaf {
    /// The leaf of `class` over `pairs` at batch bound `k`: the class set a
    /// conservative superset of every legal batch's — every `μ` of the
    /// layout bound's range that a schedule plans, each from a template
    /// batch (`recursion::classes::templates`), with the bound's band of `ρ`
    /// (`recursion::classes::Bounds`), never a sample. A pair with no
    /// registered circuit, a kind no root level covers, or a `μ` of the
    /// range no template reaches, is refused.
    pub fn new(class: Class, pairs: &[(u32, u32)], k: usize) -> Result<Leaf, TableError> {
        assert!(k >= 1, "a batch holds a shard");
        let mut kinds = Vec::with_capacity(pairs.len());
        for &(f, h) in pairs {
            registered(f, h)?;
            kinds.push(classes::kind_of(f, h).ok_or(TableError::NoCircuit {
                family: f,
                height: h,
            })?);
        }
        let ats = kinds
            .iter()
            .map(|kd| KindAt::of(kd).ok_or_else(|| TableError::NoPlan(vec![*kd])))
            .collect::<Result<Vec<_>, _>>()?;
        let plan_of = |ks: &[Kind]| Root::new(ks, Grouping::Shard).map(|r| r.plan);
        let longest = kinds
            .iter()
            .filter_map(|kd| plan_of(std::slice::from_ref(kd)))
            .max_by_key(profile_len)
            .ok_or_else(|| TableError::NoPlan(kinds.clone()))?;
        let root = ats[0].level.clone();
        let (first, steps) = rank_steps(&root);
        let bounds = classes::Bounds::new(&kinds, k);
        let generic = batch::Generic {
            root,
            mu_max: bounds.mu.1 as usize,
            rho_max: bounds.rho.1 as usize,
            fold_digits: ats.iter().map(|a| a.level.fold_digits).max().unwrap_or(0),
            profile: profile_len(&longest),
            fd: (first + steps.iter().map(|s| s.1).sum::<usize>()) * 256,
            plan: longest,
        };
        // Every successor size of the bound's range, each from a template:
        // a batch of any length that plans at it (`classes::templates`).
        let templates =
            classes::templates(&kinds, &bounds).map_err(|mu| TableError::NoTemplate { mu })?;
        let mut roots = BTreeMap::new();
        for (&mu, batch) in &templates {
            let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
            let plan = plan_of(&ks).ok_or_else(|| TableError::NoPlan(ks.clone()))?;
            assert_eq!(plan.mu(), mu as usize, "a template plans at its μ");
            let (lo, hi) = bounds.band(mu);
            roots.insert(mu as usize, (plan, (lo as usize, hi as usize)));
        }
        Ok(Leaf {
            class,
            k,
            pairs: pairs.to_vec(),
            kinds: ats,
            generic,
            roots,
        })
    }
}

/// The leaf's table (`docs/spec/recursion.md` §6.4): its programs at its
/// class's layout, or why one cannot be emitted.
pub fn table(leaf: &Leaf) -> Result<Table, TableError> {
    let class = leaf.class;
    let layout = class.layout();
    let ledger = layout.ledger;
    let phase = specs::phase(&ledger);
    let mut t = Emitted {
        class,
        entries: Vec::new(),
        index: BTreeMap::new(),
        circuits: BTreeMap::new(),
        rpc: 0,
    };

    // The fixed slots and the flip.
    t.add(names::START.into(), &specs::start(&layout), |b| {
        node::start(b, &layout)
    })?;
    t.add(names::FINISH.into(), &specs::finish(&ledger), |b| {
        node::finish(b, &ledger)
    })?;
    t.add(names::FLIP.into(), &specs::flip(&ledger), |b| {
        node::flip(b, &ledger)
    })?;

    // A batch: its begin, its positions, its shards, its walks.
    let k = leaf.k;
    t.add(names::batch_begin(k), &phase, |b| {
        batch::batch_begin(b, &ledger, k);
    })?;
    let mut ells = BTreeSet::new();
    for &(f, h) in &leaf.pairs {
        let fc = registered(f, h)?;
        ells.insert(shard::Shape::of(&fc.artifact).memory_lanes);
        t.add(names::shard(f, fc.artifact.trace_vars), &phase, |b| {
            shard::shard(b, &ledger, &fc);
        })?;
    }
    for &ell in &ells {
        for g in POSITIONS {
            t.add(names::statement(ell, g), &phase, |b| {
                shard::statement(b, &ledger, ell, g);
            })?;
        }
    }
    for at in BATCH_POSITIONS {
        t.add(names::shard_end(at), &phase, |b| {
            shard::shard_end(b, &ledger, at);
        })?;
    }
    for string in [INPUT_STRING, OUTPUT_STRING] {
        for (n, last) in every_piece() {
            t.add(names::words(string, n, last), &phase, |b| {
                shard::words(b, &ledger, string, n, last);
            })?;
        }
    }

    // The generic opening, and one tail a successor size.
    let roots: Vec<(Plan, (usize, usize))> = leaf.roots.values().cloned().collect();
    generic_programs(&mut t, &phase, &leaf.generic, &leaf.kinds, &roots)?;
    for (&mu, (plan, _)) in &leaf.roots {
        let schedule = plan.schedule.clone();
        let mu = mu as u32;
        for h in 1..schedule.folds() {
            t.add(names::fold(mu, h, TAIL_AT), &phase, |b| {
                batch::fold(b, &ledger, &schedule, h, TAIL_AT);
            })?;
        }
        t.add(names::terminal(mu, TAIL_AT), &phase, |b| {
            batch::terminal(b, &ledger, &schedule, TAIL_AT);
        })?;
        let term = Term::new(&schedule);
        let (bits, k, _) = term.lanes();
        let (bulk, r) = pieces(term.tm.m, k);
        for n in bulk {
            t.add(names::response(bits, n), &phase, |b| {
                batch::response(b, &ledger, bits, n);
            })?;
        }
        t.add(names::response_end(bits, r), &phase, |b| {
            batch::response_end(b, &ledger, bits, r);
        })?;
    }
    for first in [true, false] {
        t.add(names::merge(first).into(), &phase, |b| {
            batch::merge(b, &ledger, first);
        })?;
    }
    t.add(names::batch_end(Sink::Segs), &phase, |b| {
        batch::batch_end_to(b, &ledger, Sink::Segs);
    })?;

    Ok(Table {
        class,
        leaf: leaf.clone(),
        layout,
        entries: t.entries,
        circuits: t.circuits,
        index: t.index,
    })
}

/// A join's table (`docs/spec/recursion.md` §6.4): the batch programs of
/// `leaf`, over its children's statements, then the join's closing
/// programs ([`closing_programs`]) over the app `pairs` and `configs` it
/// closes and opens, and `IDENTITY` of each of `leaf`'s pairs besides:
/// `OPEN(0, NODE)`'s walk takes each node family's, as a base block's takes
/// each of its own.
pub fn join_table(
    leaf: &Leaf,
    pairs: &[(u32, u32)],
    configs: &[(u64, usize)],
) -> Result<Table, TableError> {
    let mut table = table(leaf)?;
    let rpc = table
        .entries
        .last()
        .map_or(0, |e| e.rpc + e.program.records.len() as u64);
    let mut t = Emitted {
        class: table.class,
        entries: std::mem::take(&mut table.entries),
        index: std::mem::take(&mut table.index),
        circuits: std::mem::take(&mut table.circuits),
        rpc,
    };
    let mut opened: Vec<(u32, u32)> = pairs.iter().chain(&leaf.pairs).copied().collect();
    opened.sort_unstable();
    opened.dedup();
    closing_into(&mut t, &opened, configs)?;
    table.entries = t.entries;
    table.index = t.index;
    table.circuits = t.circuits;
    Ok(table)
}

/// The join's closing programs (`docs/spec/recursion.md` §4.2, §4.4) at
/// `class`'s layout: `OPEN` of each `(kind, m)` in `configs` — a base
/// block's into `ctx1`, a child's into `ctx0` — with `IDENTITY` for each
/// `(family, height)` of `pairs` and `ADMIT`, `GLOBAL` and `BOUNDARY` at
/// every position of their sponges; `CLOSE` of a base block, first or next;
/// the takeover of a child, `CLOSE(0, NODE)`, `TAKE`, its `MERGE` and its
/// lists; `PASS`; and `BATCH_END(ctx0)`. Each program's name and ops, or the
/// first one the RX compiler refuses.
pub fn closing_programs(
    class: Class,
    pairs: &[(u32, u32)],
    configs: &[(u64, usize)],
) -> Result<Vec<(String, u32)>, TableError> {
    let mut t = Emitted {
        class,
        entries: Vec::new(),
        index: BTreeMap::new(),
        circuits: BTreeMap::new(),
        rpc: 0,
    };
    closing_into(&mut t, pairs, configs)?;
    let mut named: Vec<(usize, String)> = t.index.into_iter().map(|(n, i)| (i, n)).collect();
    named.sort();
    Ok(named
        .into_iter()
        .map(|(i, name)| (name, t.entries[i].ops()))
        .collect())
}

/// [`closing_programs`] into `t`, each pair's circuit recorded among `t`'s.
fn closing_into(
    t: &mut Emitted,
    pairs: &[(u32, u32)],
    configs: &[(u64, usize)],
) -> Result<(), TableError> {
    use crate::programs::frame::BASE;
    use crate::programs::open::{self, Frame};
    let layout = t.class.layout();
    let ledger = layout.ledger;
    let phase = specs::phase(&ledger);
    let circuits = pairs
        .iter()
        .map(|&(f, h)| Ok(((f, h), Circuit::of(&registered(f, h)?))))
        .collect::<Result<Vec<_>, TableError>>()?;
    // `ADMIT` at the one position its family count fixes (§6.4), where
    // every circuit the configs can hold moves the identity sponge by 2;
    // at every position otherwise.
    let aligned = circuits.iter().all(|(_, c)| open::setup_aligned(c));
    for &(kind, m) in configs {
        let fr = Frame {
            ledger,
            ctx: if kind == BASE { 1 } else { 0 },
        };
        t.add(names::header(fr.ctx, kind, m), &phase, |b| {
            open::header(b, &fr, kind, m);
        })?;
        let positions = match aligned {
            true => vec![open::admit_position(m)],
            false => POSITIONS.to_vec(),
        };
        for a in positions {
            t.add(names::admit(kind, m, a), &phase, |b| {
                open::admit(b, &ledger, kind, m, a);
            })?;
        }
    }
    for ((f, h), c) in circuits {
        t.circuits.insert((f, h), c.clone());
        for a in POSITIONS {
            t.add(names::identity(f, h, a), &phase, |b| {
                open::identity(b, &ledger, &c, a);
            })?;
        }
    }
    t.add(names::KEY.into(), &phase, |b| {
        open::key(b, &ledger);
    })?;
    for g in POSITIONS {
        t.add(names::global(g), &phase, |b| {
            open::global(b, &ledger, g);
        })?;
        t.add(names::boundary(g), &phase, |b| {
            open::boundary(b, &ledger, g);
        })?;
    }
    for ctx in [0, 1] {
        let fr = Frame { ledger, ctx };
        t.add(names::open_end(ctx), &phase, |b| {
            open::open_end(b, &fr);
        })?;
    }
    for first in [true, false] {
        t.add(names::close(first).into(), &phase, |b| {
            node::close(b, &ledger, first);
        })?;
        t.add(names::take_merge(first).into(), &phase, |b| {
            node::take::merge(b, &ledger, first);
        })?;
    }
    t.add(names::CLOSE_NODE.into(), &phase, |b| {
        node::take::close(b, &ledger);
    })?;
    t.add(names::TAKE.into(), &phase, |b| {
        node::take::take(b, &ledger);
    })?;
    for link in [Link::None, Link::First, Link::Next] {
        t.add(names::take_claims(link), &phase, |b| {
            node::take::claims(b, &ledger, link);
        })?;
    }
    for into in [TakeInto::Segs, TakeInto::First, TakeInto::Next] {
        t.add(names::take_segments(into), &phase, |b| {
            node::take::segments(b, &ledger, into);
        })?;
    }
    t.add(names::TAKE_END.into(), &phase, |b| {
        node::take::take_end(b, &ledger);
    })?;
    t.add(names::PASS.into(), &phase, |b| {
        node::take::pass(b, &ledger);
    })?;
    t.add(names::batch_end(Sink::Ctx(0)), &phase, |b| {
        batch::batch_end_to(b, &ledger, Sink::Ctx(0));
    })?;
    Ok(())
}

/// Every piece of a string: each bulk size, then each last size.
fn every_piece() -> impl Iterator<Item = (usize, bool)> {
    (BULK.iter().map(|&n| (n, false))).chain((0..8).map(|n| (n, true)))
}

/// A carried sponge's positions, 1 to 8: where a `STATEMENT` may resume
/// the global sponge.
const POSITIONS: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

/// Payloads an `OPENINGS` call absorbs: a power of two up to 128, so a
/// batch's `o` payloads are its binary pieces.
pub const OPENINGS_PIECES: [usize; 8] = [1, 2, 4, 8, 16, 32, 64, 128];

/// The generic opening's programs of a leaf (`docs/spec/recursion.md` §5.1,
/// §6.4), emitted under `class`'s limits: `OPENINGS` at every position and
/// piece, a `ROOT(μ)` at every position and a `ROOT_END(μ)` for each
/// successor size `roots` gives — a plan at that `μ` and its `ρ` band —
/// `PROFILE`, a `GROUP(κ)` a supported kind, and `OPENSLICE`. The tails,
/// the shards and the fixed programs are [`table`]'s.
pub fn generic_leaf(
    class: Class,
    g: &batch::Generic,
    kinds: &[KindAt],
    roots: &[(Plan, (usize, usize))],
) -> Result<Vec<Entry>, TableError> {
    let layout = class.layout();
    let phase = specs::phase(&layout.ledger);
    let mut t = Emitted {
        class,
        entries: Vec::new(),
        index: BTreeMap::new(),
        circuits: BTreeMap::new(),
        rpc: 0,
    };
    generic_programs(&mut t, &phase, g, kinds, roots)?;
    Ok(t.entries)
}

/// [`generic_leaf`]'s programs, added to `t`.
fn generic_programs(
    t: &mut Emitted,
    phase: &Spec,
    g: &batch::Generic,
    kinds: &[KindAt],
    roots: &[(Plan, (usize, usize))],
) -> Result<(), TableError> {
    let ledger = t.class.layout().ledger;
    for at in BATCH_POSITIONS {
        for n in OPENINGS_PIECES {
            for first in [true, false] {
                t.add(names::openings(at, n, first), phase, |b| {
                    batch::openings(b, &ledger, at, n, first);
                })?;
            }
        }
    }
    for (plan, band) in roots {
        let mu = plan.mu();
        for at in BATCH_POSITIONS {
            t.add(names::root_mu(mu, at), phase, |b| {
                batch::root_mu_phase(b, &ledger, g, plan, at, *band);
            })?;
        }
        t.add(names::root_end_mu(mu), phase, |b| {
            batch::root_end_generic(b, &ledger, g, mu, plan.terminal_next());
        })?;
    }
    t.add(names::PROFILE.into(), phase, |b| {
        batch::profile_generic(b, &ledger, g);
    })?;
    for k in kinds {
        t.add(names::group_kind(&k.kind), phase, |b| {
            batch::group_generic(b, &ledger, g, k);
        })?;
    }
    for first in [true, false] {
        t.add(names::openslice(first), phase, |b| {
            batch::slice_generic(b, &ledger, g, first);
        })?;
    }
    Ok(())
}
