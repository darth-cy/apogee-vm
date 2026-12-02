//! **Every supported table keeps a `−1` row below each height**
//! (`docs/spec/rx.md` §3.2, `docs/spec/recursion.md` §6.4,
//! `docs/spec/orchestration.md` §1.3, §1.5): each class's table at each
//! menu a deployment gives it holds fewer ops of `RX_IO`, `RX_ARITH` and
//! `RX_CHAL` than the family's height, or its image does not derive
//! (`RxTableTooShort`). **Every supported run fits its class**
//! (`docs/spec/orchestration.md` §1, §1.4): the reference leaf, and a join
//! of its class's fan-in. And what the tables take: each family's ops by
//! program kind, the largest programs, the frame each phase program
//! carries, what a node's run would take of its class, and what other
//! menus take. From the tables alone: no image is derived, no setup
//! committed and nothing proved.
//!
//! A run is estimated here from the names of the programs it calls, in the
//! native run's order (`recursion::node::run`), each call its program's
//! rows as `recursion::cost` counts them: every batch's positions marked, a
//! base block's strings empty, a child's lists one claim and no segment.
//! `recursion::cost` over a proved block or child is the measure.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use constants::family;
use constants::recursion::{seal, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use pcs_verify::params::GROUPING;
use recursion::builder::{Builder, LANE_BYTES};
use recursion::class::{Class, Menu, Rows};
use recursion::cost::{self, Price};
use recursion::emit::{self, Spec};
use recursion::node::batch::root_class;
use recursion::node::{specs, Sink};
use recursion::programs::frame::{self, Record, BASE, BLOB, NODE};
use recursion::programs::open::{rank, WALK_LANES, WORK_LANES};
use recursion::programs::opening::Root;
use recursion::programs::response::pieces;
use recursion::programs::shard::{Batch, INPUT_STRING, OUTPUT_STRING};
use recursion::programs::terminal::Term;
use recursion::table::{self, names, output_pieces, position, string_pieces, Table, TAIL_AT};
use verifier_core::{Kind, Profile};

/// A class at a menu a deployment gives it (`docs/spec/orchestration.md`
/// §1.2, §1.5).
struct Config {
    deployment: &'static str,
    class: Class,
    menu: Menu,
}

/// The configurations the repository's deployments run: the reference
/// deployment's (`tree::Deployment::reference`), `N20` and `N22` with the
/// reference profile at `N20`, `Menu::reference`'s menus, which every class
/// joins every class at; and each class deployed alone
/// (`tree::Deployment::new(&[c], &[])`), its menu its own node shape.
fn supported() -> Vec<Config> {
    let config = |deployment, class, menu| Config {
        deployment,
        class,
        menu,
    };
    vec![
        config("reference", Class::N20, Menu::reference(Class::N20)),
        config("reference", Class::N22, Menu::reference(Class::N22)),
        config("alone", Class::N20, Menu::new(&[Class::N20], &[])),
        config("alone", Class::N22, Menu::new(&[Class::N22], &[])),
    ]
}

/// A configuration's table.
struct Measured {
    deployment: &'static str,
    class: Class,
    table: Table,
}

impl Measured {
    fn name(&self) -> String {
        format!("{} ({})", self.class.name(), self.deployment)
    }
}

fn build(configs: Vec<Config>) -> Vec<Measured> {
    configs
        .into_iter()
        .map(|c| Measured {
            deployment: c.deployment,
            class: c.class,
            table: table::table(c.class, &c.menu)
                .unwrap_or_else(|e| panic!("{} ({}): {e}", c.class.name(), c.deployment)),
        })
        .collect()
}

/// The supported configurations' tables, built once for every test here.
fn measured() -> &'static [Measured] {
    static TABLES: OnceLock<Vec<Measured>> = OnceLock::new();
    TABLES.get_or_init(|| build(supported()))
}

/// The families with a program table (`docs/spec/rx.md` §3.2), each with
/// its ops and its height: `RX_ROUNDS` has none, its rows a run's.
fn program_tables(rows: &Rows, heights: &Rows) -> [(&'static str, u64, u64); 3] {
    [
        ("RX_IO", rows.io, heights.io),
        ("RX_ARITH", rows.arith, heights.arith),
        ("RX_CHAL", rows.chal, heights.chal),
    ]
}

/// **Every supported table keeps a `−1` row** in each RX family's program
/// table: fewer ops than the family's height (`docs/spec/rx.md` §3.2), as
/// derivation requires (`program::rx::check_fits`). Every family of every
/// configuration is checked before the test fails, and the failure names
/// each one over.
#[test]
fn every_supported_table_keeps_a_minus_one_row() {
    let mut over = Vec::new();
    for m in measured() {
        let heights = m.class.heights();
        for (what, ops, height) in program_tables(&m.table.rows(), &heights) {
            if ops >= height {
                over.push(format!(
                    "{}: {what} {ops} ops, {} fit below 2^{}",
                    m.name(),
                    height - 1,
                    height.trailing_zeros()
                ));
            }
        }
    }
    assert!(
        over.is_empty(),
        "tables whose images do not derive (RxTableTooShort):\n{}",
        over.join("\n")
    );
}

/// **Every supported run fits its class** (`docs/spec/orchestration.md` §1,
/// §1.4), by the estimate below, each call its program's rows: the reference
/// leaf, where the menu has its profile, passes none of its class's limits,
/// the prover slots or a family's height. The class's fan-in,
/// `recursion::cost::fan_in`, is two at least and the most children of a
/// class on its menu a join holds: of each class, a join of its most passes
/// no limit and one of a child more passes one, by
/// `recursion::cost::estimate`, which holds the advice to the windows too.
#[test]
fn every_supported_run_fits_its_class() {
    for m in measured() {
        let (t, class, name) = (&m.table, m.class, m.name());
        let heights = class.heights();
        let shapes = t.shapes();
        if t.menu.profiles.contains(&Profile::reference()) {
            let leaf = leaf_calls(t, &shapes, &Profile::reference(), [0, 0]);
            let (rows, calls) = run_rows(t, std::slice::from_ref(&leaf));
            assert_eq!(
                run_over(class, &heights, &rows, calls),
                None,
                "{name}: the reference leaf"
            );
            let c = cost::estimate(t, &leaf).expect("its programs are the table's");
            assert_eq!(c.rows, rows, "{name}: one count of the leaf's rows");
            assert_eq!(c.over(), None, "{name}: the reference leaf");
            println!(
                "{name}: the reference leaf, {} calls, {}, advice {} of {}",
                c.calls,
                line(&c.rows),
                c.advice,
                class.advice_bytes()
            );
        }
        let f = cost::fan_in(t);
        assert!(f >= 2, "{name}: its fan-in, {f}, joins two");
        let mut most = 0;
        for &child in &t.menu.classes {
            let join = |n: usize| {
                let calls = cost::join_calls(t, &vec![child; n]).expect("on the menu");
                cost::estimate(t, &calls).expect("its programs are the table's")
            };
            // The most children of this class a join holds, and the limit
            // one more passes.
            let n = (1..=f).rev().find(|&n| join(n).fits()).unwrap_or(0);
            let past = join(n + 1).over();
            assert!(
                past.is_some(),
                "{name}: {} children of {}",
                n + 1,
                child.name()
            );
            if n > 0 {
                let at = join(n);
                let one = child_calls(t, &shapes, child);
                let (rows, calls) = run_rows(t, &vec![one; n]);
                assert_eq!(
                    run_over(class, &heights, &rows, calls),
                    None,
                    "{name}: {n} children of {}",
                    child.name()
                );
                println!(
                    "{name}: a join of {n} {} children, {} calls, {}, advice {} of {}; one more: {past:?}",
                    child.name(),
                    at.calls,
                    line(&at.rows),
                    at.advice,
                    class.advice_bytes(),
                );
            }
            most = most.max(n);
        }
        assert_eq!(most, f, "{name}: the most children of a class on its menu");
    }
}

// -- what the tables take ------------------------------------------------------------

/// A program's kind: its name before its parameters.
fn kind(name: &str) -> &str {
    name.split('(').next().unwrap_or(name)
}

/// The part of the node a program is: `OPEN`'s walk, a batch's programs,
/// the closing, a child's takeover, the fixed slots.
fn part(name: &str) -> &'static str {
    match kind(name) {
        "HEADER" | "STATEMENT_END" | "IDENTITY" | "ADMIT" | "WINDOW" | "STRING" | "GLOBAL"
        | "COMMITMENT" | "POSITION" | "BOUNDARY" | "FAMILY" => "OPEN",
        "SHARD" => "SHARD",
        "SHARD_END" => "SHARD_END",
        "WORDS" => "WORDS",
        "ROOT" => "ROOT",
        "PROFILE" => "PROFILE",
        "GROUP" => "GROUP",
        "ROOT_END" => "ROOT_END",
        "FOLD" => "FOLD",
        "TERMINAL" => "TERMINAL",
        "RESPONSE" | "RESPONSE_END" => "RESPONSE*",
        "MERGE" if name.contains("take") => "TAKE_*",
        "MERGE" => "MERGE",
        "BATCH_BEGIN" | "BATCH_END" => "BATCH_*",
        "CLOSE" if name == names::CLOSE_NODE => "TAKE_*",
        "CLOSE" => "CLOSE",
        "TAKE" | "TAKE_CLAIMS" | "TAKE_SEGMENTS" => "TAKE_*",
        "START" => "START",
        "FLIP" => "FLIP",
        "FINISH" => "FINISH",
        _ => "other",
    }
}

/// The frame a phase program carries around its body, each emitted on an
/// empty body under the phase spec (`docs/spec/recursion.md` §3.2, §4.2,
/// §4.3): the ledger alone (op 0's `Σ`, `R` absorbed where it lies and held
/// to it, `Σ′` sealed and stored); with the batch blob `B` loaded, held to
/// `R.batch` and sealed again, as a `BATCH` program's `resume` and `finish`
/// do; with `OPEN`'s walk blob held where it lies and resealed; and with the
/// work blob too, as a body's.
fn frames(class: Class) -> Vec<(&'static str, Rows)> {
    let ledger = class.layout().ledger;
    let phase: Spec = specs::phase(&ledger);
    let record = LANE_BYTES * Record::<()>::LANES as u32;
    let emit = |name: &str, body: &dyn Fn(&mut emit::Emit)| {
        let p = emit::program(name, &phase, body).unwrap_or_else(|e| panic!("{name}: {e}"));
        Rows::of(&p.counts)
    };
    let ledger_only = emit("ledger", &|b| {
        let e = frame::enter(b, &ledger);
        frame::leave(b, &ledger, &e.record, e.anchor);
    });
    let batch = emit("batch", &|b| {
        let e = frame::enter(b, &ledger);
        let blob = Batch::load(b, record);
        let sealed = frame::seal_lanes(b, seal::BATCH, &blob.lanes());
        b.assert_all_eq(&sealed, &e.record.batch, BLOB);
        let mut r = e.record;
        r.batch = frame::seal_lanes(b, seal::BATCH, &blob.lanes());
        frame::leave(b, &ledger, &r, e.anchor);
    });
    let walk = |work: bool| {
        move |b: &mut emit::Emit| {
            let e = frame::enter(b, &ledger);
            let mut walk = frame::held(b, record, WALK_LANES, seal::CONTEXT, &e.record.batch);
            if work {
                let at = record + LANE_BYTES * WALK_LANES as u32;
                let sealed: [_; 8] = core::array::from_fn(|j| walk[1 + j]);
                let lanes = frame::held(b, at, WORK_LANES, seal::CONTEXT, &sealed);
                let resealed = b.seal(transcript_tag(), seal::CONTEXT, &lanes);
                walk[1..9].copy_from_slice(&resealed);
            }
            let mut r = e.record;
            r.batch = b.seal(transcript_tag(), seal::CONTEXT, &walk);
            frame::leave(b, &ledger, &r, e.anchor);
        }
    };
    let walk_only = emit("walk", &walk(false));
    let body = emit("body", &walk(true));
    vec![
        ("the ledger (every phase program)", ledger_only),
        ("the ledger and B (a BATCH program)", batch),
        ("the ledger and the walk blob (OPEN)", walk_only),
        ("the ledger, walk and work blobs (OPEN body)", body),
    ]
}

/// `NODE_SEAL`, the tag every seal is under.
fn transcript_tag() -> u64 {
    constants::transcript_tags::NODE_SEAL
}

/// Rows as one line: each family's ops, `RX_ROUNDS` its rows.
fn line(r: &Rows) -> String {
    format!(
        "RX_ARITH {:>9}  RX_IO {:>8}  RX_CHAL {:>7}  RX_ROUNDS {:>9}",
        r.arith, r.io, r.chal, r.rounds
    )
}

/// What `m`'s table takes: each family against its height, by part and by
/// kind, the largest programs, each shape's root fold and each tail.
fn report(m: &Measured) {
    let t = &m.table;
    let rows = t.rows();
    let heights = m.class.heights();
    let shapes = t.shapes();
    println!(
        "\n=== {}: {} programs, {} shapes",
        m.name(),
        t.entries.len(),
        shapes.len()
    );
    for ((what, n), (_, h)) in rows.named().into_iter().zip(heights.named()) {
        let table = what != "RX_ROUNDS";
        let verdict = match (table, n < h) {
            (false, _) => "no program table: a run's rows",
            (true, true) => "fits",
            (true, false) => "OVER",
        };
        println!(
            "  {what:9} {n:>10} of 2^{:<2} = {h:>9}  {:6.1}%  {verdict}",
            h.trailing_zeros(),
            100.0 * n as f64 / h as f64,
        );
    }

    let mut parts: BTreeMap<&str, (usize, Rows)> = BTreeMap::new();
    let mut kinds: BTreeMap<&str, (usize, Rows)> = BTreeMap::new();
    for e in &t.entries {
        for (map, key) in [
            (&mut parts, part(&e.program.name)),
            (&mut kinds, kind(&e.program.name)),
        ] {
            let slot = map.entry(key).or_default();
            slot.0 += 1;
            slot.1 = slot.1.plus(&e.rows());
        }
    }
    for (title, map) in [("by part", parts), ("by kind", kinds)] {
        let mut v: Vec<_> = map.into_iter().collect();
        v.sort_by_key(|(_, (_, r))| std::cmp::Reverse(r.arith));
        println!("  {title}, largest RX_ARITH first:");
        for (k, (n, r)) in v {
            println!(
                "    {k:14} {n:>5} programs  {}  ({:4.1}% of RX_ARITH)",
                line(&r),
                100.0 * r.arith as f64 / rows.arith as f64
            );
        }
    }

    let mut top: Vec<_> = t.entries.iter().collect();
    top.sort_by_key(|e| std::cmp::Reverse(e.program.counts.arith));
    println!("  the 15 largest programs by RX_ARITH:");
    for e in top.iter().take(15) {
        println!("    {:28} {}", e.program.name, line(&e.rows()));
    }

    // Each shape's root fold: ROOT at four positions, PROFILE, its GROUPs,
    // ROOT_END.
    for (s, kinds) in shapes.iter().enumerate() {
        let mut sum = Rows::default();
        let mut n = 0;
        for e in &t.entries {
            let name = &e.program.name;
            let of_shape = [
                format!("ROOT(s{s}, "),
                format!("PROFILE(s{s})"),
                format!("GROUP(s{s}, "),
                format!("ROOT_END(s{s})"),
            ]
            .iter()
            .any(|p| name.starts_with(p.as_str()));
            if of_shape {
                sum = sum.plus(&e.rows());
                n += 1;
            }
        }
        println!(
            "  shape s{s}: {} positions, its root fold {n} programs  {}",
            kinds.len(),
            line(&sum)
        );
    }
    // Each tail: its FOLDs and TERMINAL, by root class.
    let mut tails: BTreeMap<String, (usize, Rows)> = BTreeMap::new();
    for e in &t.entries {
        let name = &e.program.name;
        if matches!(kind(name), "FOLD" | "TERMINAL") {
            let mu = name
                .split(['(', ','])
                .nth(1)
                .unwrap_or_default()
                .to_string();
            let slot = tails.entry(mu).or_default();
            slot.0 += 1;
            slot.1 = slot.1.plus(&e.rows());
        }
    }
    for (mu, (n, r)) in tails {
        println!("  tail {mu}: {n} programs  {}", line(&r));
    }
}

// -- what a run takes, from the programs it calls ------------------------------------

/// `OPEN(0, kind)`'s calls for a statement of `profile`, as
/// `open::run::plan` steps it and the table names its programs: `HEADER`,
/// the window ids, an `IDENTITY` a family, `ADMIT`, the strings, `GLOBAL`,
/// then in statement order a `FAMILY` a family and a `COMMITMENT` and a
/// `POSITION` a shard, `BOUNDARY` and `STATEMENT_END`. A base block's
/// strings are `input` and `output` bytes long; a node's are a node input
/// and a journal.
fn open_calls(t: &Table, profile: &Profile, kind: u64, input: usize, output: usize) -> Vec<String> {
    // Config order, ascending, as the table walks it.
    let mut families = profile.families.clone();
    families.sort_unstable();
    let m = families.len();
    let c = |f: u32, h: u32| &t.circuits[&(f, h)];
    let mut calls = vec![names::header(0, kind, m)];
    let g0 = 3 * m + 11;
    let windows = families
        .iter()
        .find(|&&(f, ..)| f == family::ZERO_WINDOWS)
        .map_or(0, |&(.., n)| n as usize);
    if kind == BASE && windows > 0 {
        for chunk in (0..windows).collect::<Vec<_>>().chunks(8) {
            calls.push(names::window(chunk.len(), position(g0)));
        }
    }
    let mut a = 2 * m + 9;
    for &(f, h, _) in &families {
        calls.push(names::identity(f, h, position(a)));
        a += 2 + c(f, h).setup_lanes;
    }
    calls.push(names::admit(kind, m, position(a)));
    let mut g = g0;
    match kind {
        BASE => {
            let pieces = string_pieces(input.div_ceil(7));
            let last = pieces.last().map_or(0, |p| p.0);
            calls.extend(pieces.iter().map(|&(n, l)| names::input(n, 2, l)));
            let at = position(4 + last);
            calls.extend(
                output_pieces(output.div_ceil(7))
                    .iter()
                    .map(|&(n, l)| names::output(n, at, 2, l)),
            );
            g += 2 + windows;
        }
        _ => {
            calls.push(names::child_input(2));
            let at = position(2 + NODE_INPUT_BYTES.div_ceil(7) + 2);
            calls.extend(
                output_pieces(NODE_JOURNAL_BYTES.div_ceil(7))
                    .iter()
                    .map(|&(n, l)| names::output(n, at, 2, l)),
            );
        }
    }
    calls.push(names::global(position(g)));
    g += 20;
    let mut order = families.clone();
    order.sort_by_key(|&(f, ..)| rank(f));
    for (f, h, count) in order {
        calls.push(names::family(f));
        for _ in 0..count {
            let lanes = c(f, h).memory_lanes;
            calls.push(names::commitment(lanes, position(g)));
            g += 2 + lanes;
            calls.push(names::position(f, h));
        }
    }
    calls.push(names::boundary(position(g)));
    calls.push(names::statement_end(0));
    calls
}

/// One opening batch's calls under menu shape `s`, every position marked,
/// as `node::run::batch` makes them: `BATCH_BEGIN`; a `SHARD` and its
/// `SHARD_END` a shard, a public window's followed by its string's `WORDS`;
/// `ROOT`, `PROFILE`, a `GROUP` a position, `ROOT_END`; the tail's `FOLD`s
/// and `TERMINAL`, the response's walk; `MERGE` and `BATCH_END(0)`.
fn batch_calls(s: usize, kinds: &[Kind], profile: &Profile, strings: [usize; 2]) -> Vec<String> {
    let mut calls = vec![names::BATCH_BEGIN.to_string()];
    for &(f, h, count) in &profile.families {
        for _ in 0..count {
            calls.push(names::shard(f, h.trailing_zeros()));
            calls.push(names::shard_end(6));
            let string = match f {
                family::PUBLIC_INPUT => Some((INPUT_STRING, strings[0])),
                family::PUBLIC_OUTPUT => Some((OUTPUT_STRING, strings[1])),
                _ => None,
            };
            if let Some((string, bytes)) = string {
                for (n, last) in string_pieces(bytes.div_ceil(7)) {
                    calls.push(names::words(string, n, last));
                }
            }
        }
    }
    let root = Root::new(kinds, GROUPING).expect("a menu shape plans");
    calls.push(names::root(s, 6));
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
    calls.push(names::merge(false).into());
    calls.push(names::batch_end(Sink::Ctx(0)));
    calls
}

/// A child of class `c`'s calls: its `OPEN(0, NODE)`, its one batch, then
/// `CLOSE(0, NODE)`, `TAKE`, the takeover's `MERGE` and its lists' walks,
/// one claim and no segment.
fn child_calls(t: &Table, shapes: &[Vec<Kind>], c: Class) -> Vec<String> {
    let shape = c.shape().expect("a node shape");
    let s = shapes
        .iter()
        .position(|k| *k == shape)
        .unwrap_or_else(|| panic!("{} is not on the menu", c.name()));
    let profile = c.profile();
    let mut calls = open_calls(t, &profile, NODE, 0, 0);
    calls.extend(batch_calls(
        s,
        &shapes[s],
        &profile,
        [NODE_INPUT_BYTES, NODE_JOURNAL_BYTES],
    ));
    calls.extend([
        names::CLOSE_NODE.to_string(),
        names::TAKE.to_string(),
        names::take_merge(false).to_string(),
        names::take_claims(1, false),
        names::take_claims(0, true),
        names::take_segments(0, Sink::Segs, true),
    ]);
    calls
}

/// A leaf's calls over a block of `profile`, one batch, its strings
/// `strings` bytes: `OPEN(0)`, the batch, `CLOSE(0)`.
fn leaf_calls(
    t: &Table,
    shapes: &[Vec<Kind>],
    profile: &Profile,
    strings: [usize; 2],
) -> Vec<String> {
    let shape = profile.shape().expect("a profile shape");
    let s = shapes
        .iter()
        .position(|k| *k == shape)
        .expect("the profile is on the menu");
    let mut calls = open_calls(t, profile, BASE, strings[0], strings[1]);
    calls.extend(batch_calls(s, &shapes[s], profile, strings));
    calls.push(names::close(0));
    calls
}

/// A run of `items`' calls: `START`, each call followed by `FLIP`, `FINISH`.
/// Its rows as `recursion::cost` counts them — every call's program's, and
/// a frame row a slot among `RX_IO`'s — and its calls in the prover slots.
fn run_rows(t: &Table, items: &[Vec<String>]) -> (Rows, u64) {
    let rows = |name: &str| {
        t.get(name)
            .unwrap_or_else(|| panic!("{name} is not in {}'s table", t.class.name()))
            .rows()
    };
    let mut total = rows(names::START).plus(&rows(names::FINISH));
    let mut calls = 0;
    for name in items.iter().flatten() {
        total = total.plus(&rows(name)).plus(&rows(names::FLIP));
        calls += 2;
    }
    total.io += u64::from(t.class.slots());
    (total, calls)
}

/// The first of `class`'s run limits `rows` and `calls` pass at `heights`:
/// the prover slots, then each RX family's one shard.
fn run_over(class: Class, heights: &Rows, rows: &Rows, calls: u64) -> Option<String> {
    let slots = u64::from(class.slots()) - 2;
    if calls > slots {
        return Some(format!("slots {calls} > {slots}"));
    }
    rows.named()
        .into_iter()
        .zip(heights.named())
        .find(|((_, n), (_, h))| n > h)
        .map(|((what, n), (_, h))| format!("{what} {n} > {h}"))
}

/// `calls`' rows by part, largest `RX_ARITH` first, with each part's calls.
fn by_part(t: &Table, calls: &[String]) {
    let mut parts: BTreeMap<&str, (usize, Rows)> = BTreeMap::new();
    for name in calls {
        let slot = parts.entry(part(name)).or_default();
        slot.0 += 1;
        slot.1 = slot.1.plus(&t.get(name).expect("in the table").rows());
    }
    let mut v: Vec<_> = parts.into_iter().collect();
    v.sort_by_key(|(_, (_, r))| std::cmp::Reverse(r.arith));
    for (k, (n, r)) in v {
        println!("      {k:14} {n:>4} calls  {}", line(&r));
    }
}

/// What a leaf over the reference block and each join takes of its class,
/// estimated from the programs its calls run: the rows a run takes, beside
/// the heights, by part for the leaf and for one child; and a join's most
/// children, the first limit it passes.
fn report_runs(t: &Table, heights: &Rows) {
    let class = t.class;
    let name = class.name();
    let shapes = t.shapes();
    if t.menu.profiles.contains(&Profile::reference()) {
        let leaf = leaf_calls(t, &shapes, &Profile::reference(), [0, 0]);
        let (rows, calls) = run_rows(t, std::slice::from_ref(&leaf));
        let over = run_over(class, heights, &rows, calls);
        println!(
            "  {name} leaf, the reference block (strings empty): {} calls  {}  {}",
            calls,
            line(&rows),
            over.as_deref().unwrap_or("fits")
        );
        by_part(t, &leaf);
    }
    // A join's rows and calls are its run's fixed part and each child's.
    let (fixed, _) = run_rows(t, &[]);
    for (j, &child) in t.menu.classes.iter().enumerate() {
        let one = child_calls(t, &shapes, child);
        if j == 0 {
            println!("    one {} child, by part:", child.name());
            by_part(t, &one);
        }
        let (rows, calls) = run_rows(t, std::slice::from_ref(&one));
        let each = Rows {
            io: rows.io - fixed.io,
            arith: rows.arith - fixed.arith,
            chal: rows.chal - fixed.chal,
            rounds: rows.rounds - fixed.rounds,
        };
        let mut n = 0;
        let mut why = String::new();
        for k in 1..=64u64 {
            let r = Rows {
                io: fixed.io + k * each.io,
                arith: fixed.arith + k * each.arith,
                chal: fixed.chal + k * each.chal,
                rounds: fixed.rounds + k * each.rounds,
            };
            match run_over(class, heights, &r, k * calls) {
                None => n = k,
                Some(w) => {
                    why = w;
                    break;
                }
            }
        }
        println!(
            "  {name} join, one {} child: {} calls  {};  at most {n} children ({why} at {})",
            child.name(),
            calls,
            line(&rows),
            n + 1
        );
    }
}

// -- what would make a table smaller ---------------------------------------------------

/// The sum of `entries`' rows.
fn sum<'a>(entries: impl Iterator<Item = &'a table::Entry>) -> Rows {
    entries.fold(Rows::default(), |acc, e| acc.plus(&e.rows()))
}

/// What `t` would lose, measured from its programs' rows, to each cut that
/// keeps its programs' work: programs whose records are another's; a
/// shape's `GROUP`s of one kind shared by its positions (each kept once,
/// its largest); `WORDS` beyond a node's strings, where the menu has no
/// profile; the takeover's walks without the sizes 16 to 2; and `ROOT_END`
/// against its shape's root blocks.
fn report_cuts(t: &Table) {
    println!("  {} ({} programs):", t.class.name(), t.entries.len());
    let mut seen: BTreeMap<&[loader::RxRecord], &str> = BTreeMap::new();
    let mut same = Rows::default();
    for e in &t.entries {
        match seen.get(e.program.records.as_slice()) {
            Some(first) => {
                same = same.plus(&e.rows());
                println!("    {} is {first}'s records", e.program.name);
            }
            None => {
                seen.insert(&e.program.records, &e.program.name);
            }
        }
    }
    println!("    identical programs: {}", line(&same));

    let mut shared = Rows::default();
    let mut kept = 0;
    let mut all = 0;
    for (s, kinds) in t.shapes().iter().enumerate() {
        let mut by_kind: BTreeMap<_, Vec<Rows>> = BTreeMap::new();
        for (g, kind) in kinds.iter().enumerate() {
            let e = t.get(&names::group(s, g)).expect("a GROUP a position");
            by_kind.entry(*kind).or_default().push(e.rows());
        }
        for rows in by_kind.values() {
            let largest = rows.iter().map(|r| r.arith).max().unwrap_or(0);
            let total = rows.iter().fold(Rows::default(), |a, r| a.plus(r));
            shared.arith += total.arith - largest;
            kept += 1;
            all += rows.len();
        }
        // ROOT_END against the shape's root blocks, each GROUP's RX_CHAL
        // `258 + 12` a block.
        let blocks: u64 = (0..kinds.len())
            .map(|g| (t.get(&names::group(s, g)).expect("a GROUP").rows().chal - 258) / 12)
            .sum();
        let end = t.get(&names::root_end(s)).expect("ROOT_END").rows().arith;
        println!(
            "    shape s{s}: {} positions, {} kinds, {blocks} root blocks; ROOT_END {end} RX_ARITH",
            kinds.len(),
            by_kind.len()
        );
    }
    println!(
        "    a shape's GROUPs shared by kind, {all} programs to {kept}: RX_ARITH {} fewer (E: each position's offsets as data)",
        shared.arith
    );

    if t.menu.profiles.is_empty() {
        let node: Vec<String> = [
            (INPUT_STRING, NODE_INPUT_BYTES),
            (OUTPUT_STRING, NODE_JOURNAL_BYTES),
        ]
        .iter()
        .flat_map(|&(string, bytes)| {
            string_pieces(bytes.div_ceil(7))
                .into_iter()
                .map(move |(n, last)| names::words(string, n, last))
        })
        .collect();
        let beyond = sum(t
            .entries
            .iter()
            .filter(|e| kind(&e.program.name) == "WORDS" && !node.contains(&e.program.name)));
        println!("    WORDS beyond a node's strings: {}", line(&beyond));
    }

    let middle = sum(t.entries.iter().filter(|e| {
        let name = &e.program.name;
        matches!(kind(name), "TAKE_CLAIMS" | "TAKE_SEGMENTS")
            && [16, 8, 4, 2]
                .iter()
                .any(|n| name.contains(&format!("({n}, ")))
    }));
    println!(
        "    the takeover's walks at 32 and 1 alone: {}",
        line(&middle)
    );
}

/// The frame of a `BATCH` program with `B` absorbed into its seal where it
/// lies, as `frame::held` absorbs a blob, beside `B` loaded and sealed as
/// values (`frames`' second): the cut a `BATCH` program, on an empty body.
fn batch_held(class: Class) -> Rows {
    let ledger = class.layout().ledger;
    let record = LANE_BYTES * Record::<()>::LANES as u32;
    let p = emit::program("batch held", &specs::phase(&ledger), |b| {
        let e = frame::enter(b, &ledger);
        let lanes = frame::held(b, record, Batch::<()>::LANES, seal::BATCH, &e.record.batch);
        let mut r = e.record;
        r.batch = b.seal(transcript_tag(), seal::BATCH, &lanes);
        frame::leave(b, &ledger, &r, e.anchor);
    })
    .expect("a phase program");
    Rows::of(&p.counts)
}

/// **What each supported table takes**, printed: each family against its
/// height, by part and by kind, the 15 largest programs, each shape's root
/// fold and each tail; what a leaf over the reference block and each join
/// would take of the class, estimated from the programs their calls run;
/// each class's price and setup; the frame every phase program carries; and
/// the cuts that keep the programs' work. The parts sum to the table.
#[test]
fn what_each_supported_table_takes() {
    for m in measured() {
        report(m);
        let parts = m
            .table
            .entries
            .iter()
            .fold(Rows::default(), |acc, e| acc.plus(&e.rows()));
        assert_eq!(parts, m.table.rows(), "{}: the parts sum to it", m.name());
        assert!(
            m.table
                .entries
                .iter()
                .all(|e| part(&e.program.name) != "other"),
            "{}: every program in a part",
            m.name()
        );
    }

    println!("\n=== runs, estimated from the programs their calls run (no proof run)");
    for m in measured() {
        report_runs(&m.table, &m.class.heights());
    }

    println!("\n=== each class's node proof (recursion::cost's price) and setup");
    for class in Class::ALL {
        let p = Price::of(class);
        let setup: u64 = class
            .config()
            .into_iter()
            .map(|(f, h)| {
                let c = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
                (c.artifact.setup.len() as u64) << c.artifact.trace_vars
            })
            .sum();
        println!(
            "  {}: {:7.1} CPU-s (GKR {:6.1}, commitment {:5.1}, opening {:5.1}); cells {}, committed {}, successor {}; setup entries {setup}",
            class.name(),
            p.cpu(),
            p.gkr(),
            p.commitment(),
            p.opening(),
            p.cells,
            p.committed,
            p.successor
        );
    }
    for m in measured() {
        let ops: u64 = m.table.entries.iter().map(|e| u64::from(e.ops())).sum();
        println!(
            "  {}: {ops} ops in .apogee.rx, {} KiB of records",
            m.name(),
            ops * 7 * 8 / 1024
        );
    }

    println!("\n=== the frame a phase program carries, on an empty body");
    for class in Class::ALL {
        for (what, r) in frames(class) {
            println!("  {}: {what:44} {}", class.name(), line(&r));
        }
    }

    println!("\n=== cuts that keep the programs' work, measured from the tables");
    for m in measured() {
        report_cuts(&m.table);
    }
    for class in Class::ALL {
        let batch = frames(class)[1].1;
        let held = batch_held(class);
        println!(
            "  {}: B held where it lies, a BATCH program: RX_ARITH {} fewer ({} to {})",
            class.name(),
            batch.arith - held.arith,
            batch.arith,
            held.arith
        );
    }
}

/// **What other menus take**, printed: a class's table at the menus a
/// deployment could give it instead — the reference profile without `𝔫(N22)`,
/// alone, or at `N22`; `N20` without the profile. Light, as the tables alone
/// are, but five more of them: run it by name.
#[test]
#[ignore = "light, but five more tables: run by name"]
fn what_other_menus_take() {
    println!("\n=== other menus: each class's table");
    let reference = [Profile::reference()];
    let menus = [
        (
            "N20, N20 + reference",
            Class::N20,
            Menu::new(&[Class::N20], &reference),
        ),
        (
            "N20, reference alone",
            Class::N20,
            Menu::new(&[], &reference),
        ),
        (
            "N20, N20 + N22",
            Class::N20,
            Menu::new(&[Class::N20, Class::N22], &[]),
        ),
        (
            "N22, N22 + reference",
            Class::N22,
            Menu::new(&[Class::N22], &reference),
        ),
        (
            "N22, N20 + N22 + reference",
            Class::N22,
            Menu::new(&[Class::N20, Class::N22], &reference),
        ),
    ];
    for (what, class, menu) in menus {
        let t = table::table(class, &menu).unwrap_or_else(|e| panic!("{what}: {e}"));
        let rows = t.rows();
        let over: Vec<_> = program_tables(&rows, &class.heights())
            .into_iter()
            .filter(|&(_, ops, h)| ops >= h)
            .map(|(w, ..)| w)
            .collect();
        println!(
            "  {what:28} {:>4} programs  {}  {}",
            t.entries.len(),
            line(&rows),
            if over.is_empty() {
                "fits".into()
            } else {
                format!("over: {over:?}")
            }
        );
    }
}
