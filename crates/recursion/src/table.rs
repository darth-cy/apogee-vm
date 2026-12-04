//! A class's table, `docs/spec/recursion.md` §6.4: the programs
//! [`table`] emits for a class and its menu, in a fixed order, which the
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
//! OPEN(k, kind)                             for each config the menu opens: a node class's,
//!                                           NODE into ctx0; a profile's, BASE into ctx0 and ctx1
//!   HEADER(k), STATEMENT_END(k)             a context's; the walk between them is both's
//!   IDENTITY, ADMIT, WINDOW                 at the positions the config fixes
//!   STRING, GLOBAL, COMMITMENT, BOUNDARY    a base block's at every position its counts and
//!                                           strings may put them; a node's at its one; the
//!                                           output's bulk pieces of 64 and 8 lanes alone
//!   FAMILY, POSITION                        one each for the families the key table holds;
//!                                           FAMILY(f) of INIT_TEARDOWN and ZERO_WINDOWS, and
//!                                           POSITION(f, h) a window family's (f, h)
//! BATCH_BEGIN, SHARD(f, h), SHARD_END(at)   a SHARD a (f, h) of the menu's shapes; at 2, 4, 6, 8
//! WORDS(string, n, last)                    both public strings, every piece
//! ROOT, PROFILE, GROUP, ROOT_END            a shape's (§5.1), ROOT at 2, 4, 6, 8
//! FOLD, TERMINAL, RESPONSE, RESPONSE_END    one tail a root class, at position 4; its walk
//! MERGE, BATCH_END, CLOSE, TAKE, …          the fixed programs; TAKE's walks in powers of two
//! ```
//!
//! The circuits' digests `IDENTITY` absorbs are constants of the table,
//! [`Table::circuits`], `verifier_core::circuit_digest` over the registry at
//! emission (`open::Circuit::of`).

use std::collections::BTreeMap;
use std::fmt;
use std::sync::OnceLock;

use constants::family;
use constants::recursion::NODE_INPUT_BYTES;
use field::Fp;
use pcs_verify::params::GROUPING;
use program::rx::{IoMask, RxOp};
use transcript::RATE;
use verifier_core::node::legacy::NODE_JOURNAL_BYTES;
use verifier_core::{Kind, Profile};

use crate::builder::LANE_BYTES;
use crate::class::{Class, Menu, Rows, WINDOW_HEIGHT};
use crate::emit::{self, Emit, EmitError, Program, Spec};
use crate::node::take::TAKE_MAX;
use crate::node::{self, batch, specs, take, Layout, Sink};
use crate::programs::frame::{BASE, NODE};
use crate::programs::open::{self, rank, run::WINDOWS_MAX, Circuit, Frame};
use crate::programs::opening::Root;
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
    use super::{Sink, BASE};
    use crate::programs::open::{is_kept, is_window};

    pub const START: &str = "START";
    pub const FINISH: &str = "FINISH";
    pub const FLIP: &str = "FLIP";
    pub const BATCH_BEGIN: &str = "BATCH_BEGIN";
    pub const CLOSE_NODE: &str = "CLOSE(0, NODE)";
    pub const TAKE: &str = "TAKE";

    fn kind(kind: u64) -> &'static str {
        match kind {
            BASE => "",
            _ => ", NODE",
        }
    }

    /// `HEADER(m)` of a `kind` statement into `ctx_k`: with
    /// [`statement_end`], the only `OPEN` programs of a context
    /// (`docs/spec/recursion.md` §4.2).
    pub fn header(k: usize, kind_: u64, m: usize) -> String {
        format!("HEADER(ctx{k}, {m}{})", kind(kind_))
    }

    /// `WINDOW(n)`, the global sponge at `g`.
    pub fn window(n: usize, g: u8) -> String {
        format!("WINDOW({n}, {g})")
    }

    /// `IDENTITY(f, h)`, the identity sponge at `a`.
    pub fn identity(f: u32, h: u32, a: u8) -> String {
        format!("IDENTITY({f}, {h}, {a})")
    }

    /// `ADMIT(m)` of a `kind` statement, the identity sponge at `a`.
    pub fn admit(kind_: u64, m: usize, a: u8) -> String {
        format!("ADMIT({m}, {a}{})", kind(kind_))
    }

    /// A piece of the input, `n` lanes, its sponge at `a`.
    pub fn input(n: usize, a: u8, last: bool) -> String {
        format!("STRING(input, {n}, {a}, {last})")
    }

    /// A child's whole input, `STRING(input, NODE)`, its sponge at `a`.
    pub fn child_input(a: u8) -> String {
        format!("STRING(input, NODE, {a})")
    }

    /// A piece of the output, `n` lanes, `io`'s sponge at `a` and `d_out`'s
    /// at `c`; the empty last piece, which absorbs nothing, at none.
    pub fn output(n: usize, a: u8, c: u8, last: bool) -> String {
        match (n, last) {
            (0, true) => "STRING(output, 0, true)".into(),
            _ => format!("STRING(output, {n}, {a}, {c}, {last})"),
        }
    }

    /// `GLOBAL`, the global sponge at `g`.
    pub fn global(g: u8) -> String {
        format!("GLOBAL({g})")
    }

    /// `FAMILY(f)` of `INIT_TEARDOWN` or `ZERO_WINDOWS`, and `FAMILY`, the one
    /// program of every other family (`docs/spec/recursion.md` §4.2 item 6).
    pub fn family(f: u32) -> String {
        match is_kept(f) {
            true => format!("FAMILY({f})"),
            false => "FAMILY".into(),
        }
    }

    /// `COMMITMENT(ℓ)`, a memory commitment of `ℓ` lanes, the global sponge
    /// at `g`.
    pub fn commitment(lanes: usize, g: u8) -> String {
        format!("COMMITMENT({lanes}, {g})")
    }

    /// `POSITION(f, h)` of a window family, and `POSITION`, the one program
    /// of every other family; neither absorbs, so neither has a position.
    pub fn position(f: u32, h: u32) -> String {
        match is_window(f) {
            true => format!("POSITION({f}, {h})"),
            false => "POSITION".into(),
        }
    }

    /// `BOUNDARY`, the global sponge at `g`.
    pub fn boundary(g: u8) -> String {
        format!("BOUNDARY({g})")
    }

    /// `STATEMENT_END(k)`, which seals the context into `ctx_k`.
    pub fn statement_end(k: usize) -> String {
        format!("STATEMENT_END(ctx{k})")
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

    /// `ROOT(𝔰)`, `𝔰` the menu's shape `s`, the batch sponge at `at`.
    pub fn root(s: usize, at: u8) -> String {
        format!("ROOT(s{s}, {at})")
    }

    /// `PROFILE(𝔰)`.
    pub fn profile(s: usize) -> String {
        format!("PROFILE(s{s})")
    }

    /// `GROUP(𝔰, g)`.
    pub fn group(s: usize, g: usize) -> String {
        format!("GROUP(s{s}, {g})")
    }

    /// `ROOT_END(𝔰)`.
    pub fn root_end(s: usize) -> String {
        format!("ROOT_END(s{s})")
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

    /// `CLOSE(k)` of a `BASE` context.
    pub fn close(k: usize) -> String {
        format!("CLOSE({k})")
    }

    /// The takeover's `MERGE`.
    pub fn take_merge(first: bool) -> &'static str {
        match first {
            true => "MERGE(first, take)",
            false => "MERGE(take)",
        }
    }

    /// `TAKE_CLAIMS(n, last)`.
    pub fn take_claims(n: usize, last: bool) -> String {
        format!("TAKE_CLAIMS({n}, {last})")
    }

    /// `TAKE_SEGMENTS(n, sink, last)`.
    pub fn take_segments(n: usize, sink: Sink, last: bool) -> String {
        format!("TAKE_SEGMENTS({n}, {sink:?}, {last})")
    }
}

/// The batch sponge's positions before a shard's `O2`: O1 is 6 lanes and
/// each O2 10, so 6, 8, 2, 4 (§4.3). `SHARD_END` and `ROOT` run at each.
pub const BATCH_POSITIONS: [u8; 4] = [2, 4, 6, 8];

/// Where `ROOT` and every `FOLD` leave the batch sponge, at the end of `s`'s
/// four lanes after a squeeze: the one position of `FOLD` and `TERMINAL`.
pub const TAIL_AT: u8 = 4;

/// The sizes a `TAKE_CLAIMS` or `TAKE_SEGMENTS` call that is not its walk's
/// last takes: powers of two up to `TAKE_MAX`. A walk's last call takes none
/// and holds the chain and the count (`node::run`).
pub const TAKE_SIZES: [usize; 6] = [32, 16, 8, 4, 2, 1];
const _: () = assert!(TAKE_SIZES[0] == TAKE_MAX);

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

/// A class's table at its menu: its programs in order, op `t` of program `j`
/// at rpc `entries[j].rpc + t`.
#[derive(Clone, Debug)]
pub struct Table {
    pub class: Class,
    pub menu: Menu,
    /// Where the class's image puts the frames and the ledger, which the
    /// programs address.
    pub layout: Layout,
    pub entries: Vec<Entry>,
    /// `IDENTITY`'s and `POSITION`'s constants of each `(f, h)` of the
    /// configs the table opens, the circuit digest among them.
    pub circuits: BTreeMap<(u32, u32), Circuit>,
    index: BTreeMap<String, usize>,
    /// The menu's shapes, made once as the table is emitted.
    shapes: Vec<Vec<Kind>>,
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

    /// The menu's shapes, as the native run takes them: `Menu::shapes`,
    /// made once when the table was emitted, for each shape's kinds are its
    /// families' circuits, built from the registry.
    pub fn shapes(&self) -> Vec<Vec<Kind>> {
        self.shapes.clone()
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
            TableError::Emit { program, error } => write!(f, "{program}: {error}"),
        }
    }
}

impl std::error::Error for TableError {}

/// A config the class opens, as its `OPEN` programs see it: a node class's,
/// whose counts are fixed, or a profile's, whose counts and strings vary
/// from block to block.
struct Opened {
    kind: u64,
    /// `(f, h)` in config order.
    families: Vec<(u32, u32)>,
    /// A node's statement: `(f, h, count)` in statement order. `None` for a
    /// base config.
    statement: Option<Vec<(u32, u32, u32)>>,
    /// The `(f, h)` its blocks have shards of: its profile's counted
    /// families. A family at 0 is walked by `OPEN` and has no position.
    shards: Vec<(u32, u32)>,
}

/// The `(f, h)` of `profile`'s counted families.
fn counted(profile: &Profile) -> Vec<(u32, u32)> {
    profile
        .families
        .iter()
        .filter(|&&(.., count)| count > 0)
        .map(|&(f, h, _)| (f, h))
        .collect()
}

impl Opened {
    fn node(class: Class) -> Opened {
        let profile = class.profile();
        let mut statement = profile.families.clone();
        statement.sort_by_key(|&(f, ..)| rank(f));
        Opened {
            kind: NODE,
            families: class.config(),
            statement: Some(statement),
            shards: counted(&profile),
        }
    }

    /// A profile's config, every family of it (`docs/spec/orchestration.md`
    /// §1.2), a family at 0 among them: `HEADER(m)` counts them and the walk
    /// takes each one's `IDENTITY` and `FAMILY`.
    fn base(profile: &Profile) -> Opened {
        let hw = profile
            .families
            .iter()
            .find(|(f, ..)| *f == family::INIT_TEARDOWN)
            .map_or(WINDOW_HEIGHT, |&(_, h, _)| h);
        let mut families: Vec<(u32, u32)> =
            profile.families.iter().map(|&(f, h, _)| (f, h)).collect();
        // Every config holds the window families (`docs/spec/program.md` §7).
        for (f, h) in [
            (family::INIT_TEARDOWN, hw),
            (family::ZERO_WINDOWS, hw),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, hw),
        ] {
            if !families.iter().any(|&(g, _)| g == f) {
                families.push((f, h));
            }
        }
        families.sort_unstable();
        Opened {
            kind: BASE,
            families,
            statement: None,
            shards: counted(profile),
        }
    }
}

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

    /// The table's view of `(f, h)`'s circuit.
    fn circuit(&mut self, f: u32, h: u32) -> Result<Circuit, TableError> {
        if let Some(c) = self.circuits.get(&(f, h)) {
            return Ok(c.clone());
        }
        let fc = registered(f, h)?;
        let c = Circuit::of(&fc);
        self.circuits.insert((f, h), c.clone());
        Ok(c)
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

/// The table of `class` at `menu` (`docs/spec/recursion.md` §6.4), its
/// programs at the class's layout, or why it cannot be emitted.
pub fn table(class: Class, menu: &Menu) -> Result<Table, TableError> {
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

    // OPEN, for each config the menu opens: a node class's into ctx0, a
    // profile's into ctx0 and, to close its blocks from segments, ctx1.
    let closes = !menu.profiles.is_empty();
    let mut opened: Vec<Opened> = menu.classes.iter().map(|&c| Opened::node(c)).collect();
    opened.extend(menu.profiles.iter().map(Opened::base));
    for o in &opened {
        let contexts: &[usize] = match o.kind {
            BASE => &[0, 1],
            _ => &[0],
        };
        for &k in contexts {
            open_programs(&mut t, &phase, &Frame { ledger, ctx: k }, o)?;
        }
    }

    // A batch: its begin, its shards, its walks.
    t.add(names::BATCH_BEGIN.into(), &phase, |b| {
        batch::batch_begin(b, &ledger);
    })?;
    let mut shards: Vec<(u32, u32)> = opened.iter().flat_map(|o| o.shards.clone()).collect();
    shards.sort_unstable();
    shards.dedup();
    for &(f, h) in &shards {
        let fc = registered(f, h)?;
        t.add(names::shard(f, fc.artifact.trace_vars), &phase, |b| {
            shard::shard(b, &ledger, &fc);
        })?;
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

    // Each shape's root fold, and one tail a root class.
    let shapes = menu.shapes();
    let mut tails = BTreeMap::new();
    for (s, kinds) in shapes.iter().enumerate() {
        let root = Root::new(kinds, GROUPING).ok_or_else(|| TableError::NoPlan(kinds.clone()))?;
        for at in BATCH_POSITIONS {
            t.add(names::root(s, at), &phase, |b| {
                batch::root(b, &ledger, &root, at);
            })?;
        }
        t.add(names::profile(s), &phase, |b| {
            batch::profile(b, &ledger, &root);
        })?;
        for g in 0..root.groups() {
            t.add(names::group(s, g), &phase, |b| {
                batch::group(b, &ledger, &root, g);
            })?;
        }
        t.add(names::root_end(s), &phase, |b| {
            batch::root_end(b, &ledger, &root);
        })?;
        let schedule = root.plan.schedule.clone();
        tails
            .entry(batch::root_class(&schedule).trailing_zeros())
            .or_insert(schedule);
    }
    for (&mu, schedule) in &tails {
        for h in 1..schedule.folds() {
            t.add(names::fold(mu, h, TAIL_AT), &phase, |b| {
                batch::fold(b, &ledger, schedule, h, TAIL_AT);
            })?;
        }
        t.add(names::terminal(mu, TAIL_AT), &phase, |b| {
            batch::terminal(b, &ledger, schedule, TAIL_AT);
        })?;
        let term = Term::new(schedule);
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
    let mut sinks = vec![Sink::Ctx(0), Sink::Segs];
    if closes {
        sinks.push(Sink::Ctx(1));
    }
    for &sink in &sinks {
        t.add(names::batch_end(sink), &phase, |b| {
            batch::batch_end_to(b, &ledger, sink);
        })?;
    }

    // Closing, and a child's takeover.
    let contexts: &[usize] = if closes { &[0, 1] } else { &[0] };
    for &k in contexts {
        t.add(names::close(k), &phase, |b| {
            node::close(b, &ledger, k);
        })?;
    }
    t.add(names::CLOSE_NODE.into(), &phase, |b| {
        take::close(b, &ledger);
    })?;
    t.add(names::TAKE.into(), &phase, |b| {
        take::take(b, &ledger);
    })?;
    for first in [true, false] {
        t.add(names::take_merge(first).into(), &phase, |b| {
            take::merge(b, &ledger, first);
        })?;
    }
    for n in TAKE_SIZES {
        t.add(names::take_claims(n, false), &phase, |b| {
            take::claims(b, &ledger, n, false);
        })?;
    }
    t.add(names::take_claims(0, true), &phase, |b| {
        take::claims(b, &ledger, 0, true);
    })?;
    let mut into = vec![Sink::Segs];
    if closes {
        into.push(Sink::Ctx(1));
    }
    for &sink in &into {
        for n in TAKE_SIZES {
            t.add(names::take_segments(n, sink, false), &phase, |b| {
                take::segments(b, &ledger, n, sink, false);
            })?;
        }
    }
    t.add(names::take_segments(0, Sink::Segs, true), &phase, |b| {
        take::segments(b, &ledger, 0, Sink::Segs, true);
    })?;

    Ok(Table {
        class,
        menu: menu.clone(),
        layout,
        entries: t.entries,
        circuits: t.circuits,
        index: t.index,
        shapes,
    })
}

/// Every piece of a string: each bulk size, then each last size.
fn every_piece() -> impl Iterator<Item = (usize, bool)> {
    every_piece_of(&BULK)
}

/// Every piece of `OPEN`'s output: each of [`OUTPUT_BULK`], then each last
/// size.
fn every_output_piece() -> impl Iterator<Item = (usize, bool)> {
    every_piece_of(&OUTPUT_BULK)
}

fn every_piece_of(bulk: &'static [usize]) -> impl Iterator<Item = (usize, bool)> {
    bulk.iter()
        .map(|&n| (n, false))
        .chain((0..8).map(|n| (n, true)))
}

/// Every position a carried sponge may be at.
const POSITIONS: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

/// `OPEN(k, kind)`'s programs for the config `o` into `fr.ctx`, at their
/// positions: `HEADER(k)` and `STATEMENT_END(k)`, then the walk, whose
/// programs name no context and are added once for both
/// (`docs/spec/recursion.md` §4.2). Each message is framed by two lanes
/// (`transcript.md` §3), so from the header's messages:
///
/// - the identity sponge holds `2m + 9` lanes after `HEADER(m)`, each
///   `IDENTITY` then adds its setup commitment's `2 + lanes`, and `ADMIT`
///   reads it after the last;
/// - the global sponge holds `3m + 11` after `HEADER(m)`, where every
///   `WINDOW` call but the last absorbs 8; then the window ids, `GLOBAL`'s
///   20 and each `COMMITMENT`'s memory commitment, `2 + lanes`;
/// - the input's sponge holds 2 after `ADMIT`, its bulk pieces keep it
///   there; the output's holds 2, and `io`'s `4 +` the input's last piece's
///   lanes once the input ends, `2 + 148 + 2` after a child's input.
///
/// A node's counts and strings are fixed, so its positions are exact; a base
/// block's window count moves the global sponge, and its input's length
/// `io`'s, so those programs are at every position. `POSITION`, `FAMILY` and
/// an empty last piece of the output absorb nothing, and are at none.
fn open_programs(t: &mut Emitted, phase: &Spec, fr: &Frame, o: &Opened) -> Result<(), TableError> {
    let k = fr.ctx;
    let ledger = fr.ledger;
    let m = o.families.len();
    let kind = o.kind;
    t.add(names::header(k, kind, m), phase, |b| {
        open::header(b, fr, kind, m);
    })?;
    t.add(names::statement_end(k), phase, |b| {
        open::statement_end(b, fr);
    })?;
    let mut a = 2 * m + 9;
    for &(f, h) in &o.families {
        let c = t.circuit(f, h)?;
        t.add(names::identity(f, h, position(a)), phase, |b| {
            open::identity(b, &ledger, &c, position(a));
        })?;
        a += 2 + c.setup_lanes;
    }
    t.add(names::admit(kind, m, position(a)), phase, |b| {
        open::admit(b, &ledger, kind, m, position(a));
    })?;
    for &(f, _) in &o.families {
        t.add(names::family(f), phase, |b| {
            open::family(b, &ledger, f);
        })?;
    }
    for &(f, h) in &o.shards {
        let c = t.circuit(f, h)?;
        t.add(names::position(f, h), phase, |b| {
            open::position_shard(b, &ledger, &c);
        })?;
    }
    let g0 = 3 * m + 11;
    let out_c = 2;
    match &o.statement {
        // A node's statement: no window, its strings a node input and a
        // node journal, its counts its class's.
        Some(statement) => {
            let input = NODE_INPUT_BYTES.div_ceil(7);
            let a_out = position(2 + input + 2);
            t.add(names::child_input(2), phase, |b| {
                open::child_input(b, &ledger, 2);
            })?;
            for (n, last) in output_pieces(NODE_JOURNAL_BYTES.div_ceil(7)) {
                t.add(names::output(n, a_out, out_c, last), phase, |b| {
                    open::string_out(b, &ledger, n, a_out, out_c, last);
                })?;
            }
            let mut g = g0;
            t.add(names::global(position(g)), phase, |b| {
                open::global(b, &ledger, position(g));
            })?;
            g += 20;
            for &(f, h, count) in statement {
                let lanes = t.circuit(f, h)?.memory_lanes;
                for _ in 0..count {
                    t.add(names::commitment(lanes, position(g)), phase, |b| {
                        open::commitment(b, &ledger, lanes, position(g));
                    })?;
                    g += 2 + lanes;
                }
            }
            t.add(names::boundary(position(g)), phase, |b| {
                open::boundary(b, &ledger, position(g));
            })?;
        }
        // A base block's: the window ids, any strings, any counts.
        None => {
            if o.shards.iter().any(|&(f, _)| f == family::ZERO_WINDOWS) {
                for n in 1..=WINDOWS_MAX {
                    t.add(names::window(n, position(g0)), phase, |b| {
                        open::window(b, &ledger, n, position(g0));
                    })?;
                }
            }
            for (n, last) in every_piece() {
                t.add(names::input(n, 2, last), phase, |b| {
                    open::string_in(b, &ledger, n, 2, last);
                })?;
            }
            for a in POSITIONS {
                for (n, last) in every_output_piece() {
                    t.add(names::output(n, a, out_c, last), phase, |b| {
                        open::string_out(b, &ledger, n, a, out_c, last);
                    })?;
                }
            }
            let mut lengths = Vec::new();
            for &(f, h) in &o.shards {
                lengths.push(t.circuit(f, h)?.memory_lanes);
            }
            lengths.sort_unstable();
            lengths.dedup();
            for g in POSITIONS {
                t.add(names::global(g), phase, |b| {
                    open::global(b, &ledger, g);
                })?;
                for &lanes in &lengths {
                    t.add(names::commitment(lanes, g), phase, |b| {
                        open::commitment(b, &ledger, lanes, g);
                    })?;
                }
                t.add(names::boundary(g), phase, |b| {
                    open::boundary(b, &ledger, g);
                })?;
            }
        }
    }
    Ok(())
}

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
    kinds: &[crate::programs::opening::generic::KindAt],
    roots: &[(crate::programs::opening::Plan, (usize, usize))],
) -> Result<Vec<Entry>, TableError> {
    let layout = class.layout();
    let ledger = layout.ledger;
    let phase = Spec {
        limits: class.limits(),
        ..specs::phase(&ledger)
    };
    let mut t = Emitted {
        class,
        entries: Vec::new(),
        index: BTreeMap::new(),
        circuits: BTreeMap::new(),
        rpc: 0,
    };
    for at in BATCH_POSITIONS {
        for n in OPENINGS_PIECES {
            for first in [true, false] {
                t.add(names::openings(at, n, first), &phase, |b| {
                    batch::openings(b, &ledger, at, n, first);
                })?;
            }
        }
    }
    for (plan, band) in roots {
        let mu = plan.mu();
        for at in BATCH_POSITIONS {
            t.add(names::root_mu(mu, at), &phase, |b| {
                batch::root_mu_phase(b, &ledger, g, plan, at, *band);
            })?;
        }
        t.add(names::root_end_mu(mu), &phase, |b| {
            batch::root_end_generic(b, &ledger, g, mu, plan.terminal_next());
        })?;
    }
    t.add(names::PROFILE.into(), &phase, |b| {
        batch::profile_generic(b, &ledger, g);
    })?;
    for k in kinds {
        t.add(names::group_kind(&k.kind), &phase, |b| {
            batch::group_generic(b, &ledger, g, k);
        })?;
    }
    for first in [true, false] {
        t.add(names::openslice(first), &phase, |b| {
            batch::slice_generic(b, &ledger, g, first);
        })?;
    }
    Ok(t.entries)
}
