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
//!
//! **Compiled out** until stage 3: the probe over the menu tables, which the leaf's table replaces (K-shard stage 3b).
#![cfg(any())]

use std::collections::BTreeMap;
use std::sync::OnceLock;

use constants::family;
use constants::recursion::{seal, NODE_INPUT_BYTES};
// The old programs' journal, which their tables read until K-shard stage 4b.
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
use verifier_core::node::legacy::NODE_JOURNAL_BYTES;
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

// -- the K-shard leaf (docs/spec/recursion.md §6.4's gate) -----------------------

/// The K-shard leaf's table and worst run against `N22`'s heights, at each
/// candidate `K` (`docs/spec/recursion.md` §6.4, "Whether the leaf's table
/// fits is open, and a gate decides it"), from what stage 3a builds:
///
/// - **exact, emitted**: each `μ`'s tail (every `FOLD`, the `TERMINAL`) and
///   the response walks, once a field width; `SHARD(f, h_f)` at every
///   supported pair; a statement absorb (`COMMITMENT`, standing in for
///   `STATEMENT`) at every memory-commitment length and position; the fixed
///   programs, `N22`'s;
/// - **compiled stand-ins, emitted**: `ROOT` at four positions and `ROOT_END`
///   of a sampled batch of each `μ`, the generic `ROOT(c)`'s parts the same
///   but its layout check, added as emitted data arithmetic, and `ROOT_END(c)`
///   at a single shard's, its slices' terms `GROUP`'s and `OPENSLICE`'s; a
///   single shard's compiled `GROUP` of each kind, plus the tables and joined
///   runs its data offsets build, emitted with `programs::opening::data`;
/// - the class set: the superset (sound) and the sampled classes (a lower
///   bound), and the first fallback, `ROOT` and `ROOT_END` generic over `ρ`,
///   one of each a `μ`;
/// - **the generic programs (stage 3), emitted** (the `GENERIC` lines): each
///   body over its state as a program loads it — `GROUP(κ)` at every
///   supported pair, `OPENSLICE`, the `D` profile, `OPENINGS`, `ROOT(μ)` at
///   its widest `ρ` band and `ROOT_END(μ)` — each phase wrapper the compiled
///   program's rows less its compiled body's, and the generic state's extra
///   lanes loaded and sealed: the table and the worst run the design
///   decides `K` from.
#[test]
#[ignore = "the K-shard table-fit probe: emits every tail, root, group and shard program"]
fn the_k_shard_leaf_table_and_worst_run() {
    use pcs_verify::params::Schedule;
    use recursion::classes::{kind_of, sampled, standard_pairs, superset, Bounds, Parts};
    use recursion::node::batch;
    use recursion::programs::open::{self as openp, Circuit};
    use recursion::programs::opening::data::{open_matrix, Factors, Joined, RunTables};
    use recursion::programs::shard;
    use recursion::Emit;
    use std::collections::BTreeSet;

    let class = Class::N22;
    let heights = class.heights();
    let layout = class.layout();
    let ledger = layout.ledger;
    let phase = Spec {
        limits: class.limits(),
        ..specs::phase(&ledger)
    };
    let rows = |name: &str, body: &dyn Fn(&mut Emit)| -> Rows {
        let p = emit::program(name, &phase, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"));
        Rows::of(&p.counts)
    };
    // A body of data arithmetic alone, which stores nothing.
    let bare = Spec {
        limits: class.limits(),
        ..Spec::new(recursion::Stores::None)
    };
    let data_rows = |name: &str, body: &dyn Fn(&mut Emit)| -> Rows {
        let p = emit::program(name, &bare, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"));
        Rows::of(&p.counts)
    };
    let fixed_table = table::table(class, &Menu::reference(class)).expect("N22's table");
    let fixed = |name: &str| fixed_table.get(name).expect("a fixed program").rows();

    let pairs = standard_pairs();
    let kinds: Vec<Kind> = pairs.iter().map(|&(f, h)| kind_of(f, h).unwrap()).collect();
    let parts: Vec<Parts> = kinds.iter().map(|k| Parts::of(k).unwrap()).collect();

    // Exact: each pair's SHARD, and the statement absorbs.
    let mut shards = Vec::new();
    let mut lengths = BTreeSet::new();
    for &(f, h) in &pairs {
        let fc = constraints::family_circuit(f, h.trailing_zeros()).unwrap();
        lengths.insert(Circuit::of(&fc).memory_lanes);
        shards.push(rows(&format!("SHARD({f}, {h})"), &|b| {
            shard::shard(b, &ledger, &fc);
        }));
    }
    let mut statements = Rows::default();
    let mut statement_most = Rows::default();
    for &lanes in &lengths {
        for g in 1..=8u8 {
            let r = rows("STATEMENT", &|b| {
                openp::commitment(b, &ledger, lanes, g);
            });
            statements = statements.plus(&r);
            if r.arith > statement_most.arith {
                statement_most = r;
            }
        }
    }

    // The classes every candidate reaches, sampled once at the largest.
    let k_most = 231usize;
    let all = sampled(&kinds, k_most, 600, 5);
    let mut rep_of_mu: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (c, batch) in &all.classes {
        let e = rep_of_mu.entry(c.0).or_insert_with(|| batch.clone());
        if batch.len() < e.len() {
            *e = batch.clone();
        }
    }

    // Exact: each μ's tail, and the walks once a width.
    let mut tails: BTreeMap<u32, (Rows, u64)> = BTreeMap::new();
    let mut walks: BTreeMap<(u32, usize, bool), Rows> = BTreeMap::new();
    let mut walk_of: BTreeMap<u32, Vec<(u32, usize, bool)>> = BTreeMap::new();
    // Stand-ins: each μ's ROOT at four positions and its ROOT_END.
    let mut roots: BTreeMap<u32, (Rows, Rows)> = BTreeMap::new();
    for (&mu, batch) in &rep_of_mu {
        let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
        let shapes: Vec<_> = ks.iter().map(Kind::shape).collect();
        let schedule = Schedule::plan(&shapes, GROUPING).expect("it plans");
        let mut t = Rows::default();
        let mut calls = 0;
        for h in 1..schedule.folds() {
            t = t.plus(&rows("FOLD", &|b| {
                batch::fold(b, &ledger, &schedule, h, TAIL_AT);
            }));
            calls += 1;
        }
        t = t.plus(&rows("TERMINAL", &|b| {
            batch::terminal(b, &ledger, &schedule, TAIL_AT);
        }));
        calls += 1;
        tails.insert(mu, (t, calls));
        let term = Term::new(&schedule);
        let (bits, k, _) = term.lanes();
        let (bulk, r) = pieces(term.tm.m, k);
        let mut keys = Vec::new();
        for n in bulk {
            keys.push((bits, n, false));
            walks.entry((bits, n, false)).or_insert_with(|| {
                rows("RESPONSE", &|b| {
                    batch::response(b, &ledger, bits, n);
                })
            });
        }
        keys.push((bits, r, true));
        walks.entry((bits, r, true)).or_insert_with(|| {
            rows("RESPONSE_END", &|b| {
                batch::response_end(b, &ledger, bits, r);
            })
        });
        walk_of.insert(mu, keys);
        let root = Root::new(&ks, GROUPING).expect("it plans");
        let mut at4 = Rows::default();
        let mut one = Rows::default();
        for at in table::BATCH_POSITIONS {
            let r = rows("ROOT", &|b| {
                batch::root(b, &ledger, &root, at);
            });
            at4 = at4.plus(&r);
            if r.arith > one.arith {
                one = r;
            }
        }
        roots.insert(mu, (at4, one));
    }
    // ROOT_END(c) at a single shard's, the least over the kinds; its slices'
    // terms are GROUP's and OPENSLICE's in the generic opening.
    let root_end = kinds
        .iter()
        .map(|k| {
            let root = Root::new(std::slice::from_ref(k), GROUPING).unwrap();
            rows("ROOT_END", &|b| {
                batch::root_end(b, &ledger, &root);
            })
        })
        .min_by_key(|r| r.arith)
        .unwrap();
    // The generic ROOT's layout from the totals: the open matrix, twelve
    // segment starts rounded up and the two log₂ checks, as data arithmetic.
    let root0 = kinds[0].shape().root().unwrap();
    let layout_check = data_rows("ROOT layout", &|b| {
        let x = b.base(1000);
        let m = open_matrix(b, x, &root0, CLASS);
        let mut acc = m.rank;
        for _ in 0..12 + 4 {
            let s = b.split(acc, 16, CLASS);
            acc = b.add(s, x);
        }
        b.assert_zero(acc, CLASS);
    });

    // Stand-ins: each kind's single-shard compiled GROUP, plus its data
    // offsets' tables and joined runs, emitted.
    let mu_top = 36usize;
    let mut groups = Vec::new();
    for (kd, p) in kinds.iter().zip(&parts) {
        let root = Root::new(std::slice::from_ref(kd), GROUPING).unwrap();
        let compiled = rows("GROUP", &|b| {
            batch::group(b, &ledger, &root, 0);
        });
        let l = kd.shape().root().unwrap();
        let places = l.places();
        // Each run family: its run's log₂ length and its runs.
        let fold = l.d_op() * places;
        let image = l.d_a * places;
        let plane = l.m * l.src_digits * l.d_a;
        let families: Vec<(usize, usize)> = vec![
            (fold.trailing_zeros() as usize, p.blocks), // partials
            (fold.trailing_zeros() as usize, 1),        // fold quotient
            (plane.trailing_zeros() as usize, l.fold_digits), // response planes
            (image.trailing_zeros() as usize, p.blocks * l.n_a), // images
            (image.trailing_zeros() as usize, l.n_a),   // inner quotients
            (fold.trailing_zeros() as usize, p.blocks), // scalar row
            (image.trailing_zeros() as usize, p.blocks * l.n_a), // B uses
            (plane.trailing_zeros() as usize, l.fold_digits), // A use
            ((64 * places).trailing_zeros() as usize, p.outer), // outer quotients
            (6, p.outer * 64),                          // chains' digits
            (6, p.slices),                              // gadgets
            (6, p.slices),                              // first-map quotients
            (6, p.slices),                              // second-map quotients
        ];
        let overhead = data_rows("GROUP data", &|b| {
            let r2: Vec<_> = (0..mu_top).map(|i| b.base(3 + i as u64)).collect();
            let tau1: Vec<_> = (0..16).map(|i| b.base(5 + i as u64)).collect();
            let x = b.base(1);
            let mut acc = b.zero();
            // The rows: one table set over τ₁, a joined run each family.
            for runs in [1 + l.n_a, p.outer, p.slices, p.slices] {
                if runs > 0 {
                    let j = Joined::new(b, &tau1, x, runs, 3, CLASS);
                    for u in 0..runs {
                        let w = j.weight(b, u, CLASS);
                        acc = b.add(acc, w);
                    }
                }
            }
            // One table set a run length, shared by its families.
            let mut tables: BTreeMap<usize, RunTables<_, _>> = BTreeMap::new();
            for (j, runs) in &families {
                if *runs == 0 {
                    continue;
                }
                if !tables.contains_key(j) {
                    let k = (mu_top - j).div_ceil(6).max(2);
                    let t = RunTables::new(b, &r2[*j..], k);
                    tables.insert(*j, t);
                }
                let jt = Joined::over(b, &tables[j], x, *runs, CLASS);
                for u in 0..*runs {
                    let w = jt.weight(b, u, CLASS);
                    acc = b.add(acc, w);
                }
            }
            // ζ^a's power carried, the running offsets advanced.
            let f = Factors::new(b, &r2[..6], 1);
            let one = f.of(b, x, CLASS);
            acc = b.add(acc, one);
            b.assert_zero(acc, CLASS);
        });
        // Each block's coordinate, F + k, and its two OUT1s.
        let challenges = Rows {
            arith: 3 * p.blocks as u64,
            ..Rows::default()
        };
        groups.push((compiled, overhead.plus(&challenges)));
    }
    let profile = {
        let longest = kinds
            .iter()
            .max_by_key(|k| Parts::of(k).unwrap().outer)
            .unwrap();
        let root = Root::new(std::slice::from_ref(longest), GROUPING).unwrap();
        rows("PROFILE", &|b| {
            batch::profile(b, &ledger, &root);
        })
    };
    // OPENSLICE: its blocks' D view at data offsets, 256 runs of n_D rows,
    // and its payload and chain; OPENINGS: a call of 2048 payloads' absorbs.
    let rank_most = recursion::programs::opening::data::rank_at(&root0, 256);
    let openslice = data_rows("OPENSLICE", &|b| {
        let r2: Vec<_> = (0..mu_top).map(|i| b.base(3 + i as u64)).collect();
        let tau1: Vec<_> = (0..16).map(|i| b.base(5 + i as u64)).collect();
        let x = b.base(1);
        let ws = Joined::new(b, &tau1, x, rank_most + 4, 3, CLASS);
        let jt = Joined::new(b, &r2[11..], x, 256, 5, CLASS);
        let mut acc = b.zero();
        for u in 0..256 {
            let w = jt.weight(b, u, CLASS);
            for r in 0..rank_most {
                let wr = ws.weight(b, r, CLASS);
                acc = b.muladd(w, wr, acc);
            }
        }
        b.assert_zero(acc, CLASS);
    });
    let openings_call = {
        let n = 2048 / 8;
        data_rows("OPENINGS", &|b| {
            let mut sp = b.fresh();
            for i in 0..n {
                b.append_ram(
                    &mut sp,
                    constants::transcript_tags::PCS_MESSAGE,
                    recursion::At::Dp(64 * i as u32),
                    8,
                );
            }
            let d = b.digest(sp);
            b.assert_zero(d[0], CLASS);
        })
    };

    // The generic programs (stage 3), emitted: each body over its state as
    // a program loads it; each phase wrapper the compiled program's rows
    // less its compiled body's; and the generic state's lanes past the
    // compiled one's, each loaded and absorbed at the wrapper's two seals.
    use recursion::programs::frame::Cursor;
    use recursion::programs::opening::generic::{
        group_kappa, open_slice, openings as openings_body, root_end_mu, root_mu, state_lanes,
        GPending, Gen, KindAt, Running,
    };
    use recursion::programs::opening::terms::profile_len;
    use recursion::programs::opening::{self as op, Pending};
    let minus = |a: &Rows, b: &Rows| Rows {
        io: a.io.saturating_sub(b.io),
        arith: a.arith.saturating_sub(b.arith),
        chal: a.chal.saturating_sub(b.chal),
        rounds: a.rounds.saturating_sub(b.rounds),
    };
    let times = |r: &Rows, n: u64| Rows {
        io: r.io * n,
        arith: r.arith * n,
        chal: r.chal * n,
        rounds: r.rounds * n,
    };
    // Words absorbed into a seal: an op and a rate block's permutation each
    // eight.
    let sealed = |words: u64| Rows {
        arith: words,
        rounds: 16 * words.div_ceil(8),
        ..Rows::default()
    };
    let rho_top = 24usize;
    let fold_digits_max = kinds
        .iter()
        .map(|k| k.shape().root().unwrap().fold_digits)
        .max()
        .unwrap();
    let prof_len = kinds
        .iter()
        .map(|k| profile_len(&Root::new(std::slice::from_ref(k), GROUPING).unwrap().plan))
        .max()
        .unwrap();
    let old_lanes = |plan: &recursion::programs::opening::Plan| {
        2 * (3 + plan.mu() + plan.tau1()) + 1 + 46 + 18 + 8
    };
    let extra = |old: usize| sealed(2 * state_lanes(mu_top, rho_top).saturating_sub(old) as u64);
    let mut groups_gen = Vec::new();
    let mut wrap_min: Option<Rows> = None;
    for (i, kd) in kinds.iter().enumerate() {
        let ka = KindAt::of(kd).unwrap();
        let root = Root::new(std::slice::from_ref(kd), GROUPING).unwrap();
        let plan = &root.plan;
        let n = profile_len(plan);
        let old_body = data_rows("GROUP body", &|b| {
            let mut cur = Cursor(0);
            let mut p = Pending::load(b, plan, &mut cur);
            let f = b.load_ext(cur.take(2 * n), n);
            let _ = op::group_with(b, &root, 0, &mut p, Some(&f), &mut cur);
        });
        let gen_body = data_rows("GROUP(κ) body", &|b| {
            let mut cur = Cursor(0);
            let mut p = GPending::load(b, &mut cur, mu_top, rho_top);
            let prof = b.load_ext(cur.take(2 * prof_len), prof_len);
            let mut gen = Gen::new(
                b,
                &root0,
                mu_top,
                rho_top,
                fold_digits_max,
                p.alpha,
                &p.r2,
                &p.tau1,
                &p.claim.rho,
            );
            let read = group_kappa(b, &ka, &mut gen, &mut p, &prof, &mut cur);
            let chi = b.load(cur.take(8), 8);
            let chi: [_; 8] = core::array::from_fn(|j| chi[j]);
            let s = b.load(cur.take(1), 1)[0];
            let _ = op::claim_link(b, &chi, s, kd, &read);
        });
        let wrap = minus(&groups[i].0, &old_body).plus(&extra(old_lanes(plan)));
        if wrap_min.is_none_or(|w| wrap.arith < w.arith) {
            wrap_min = Some(wrap);
        }
        groups_gen.push(wrap.plus(&gen_body));
    }
    let wrap_min = wrap_min.unwrap();
    // OPENSLICE: its body, the D profile's lanes held to their seal.
    let (rank_first, rank_steps) = recursion::programs::opening::data::rank_steps(&root0);
    let n_fd = (rank_first + rank_steps.iter().map(|s| s.1).sum::<usize>()) * 256;
    let openslice_gen = data_rows("OPENSLICE body", &|b| {
        let mut cur = Cursor(0);
        let mut p = GPending::load(b, &mut cur, mu_top, rho_top);
        let fd = b.load_ext(cur.take(2 * n_fd), n_fd);
        let mut gen = Gen::new(
            b,
            &root0,
            mu_top,
            rho_top,
            fold_digits_max,
            p.alpha,
            &p.r2,
            &p.tau1,
            &p.claim.rho,
        );
        open_slice(b, &mut gen, &mut p, &fd, 16, &mut cur);
    })
    .plus(&wrap_min)
    .plus(&sealed(2 * n_fd as u64));
    // PROFILE: the compiled B profile's program and the D profile, sealed.
    let profile_gen = profile
        .plus(&data_rows("PROFILE D body", &|b| {
            let mut cur = Cursor(0);
            let rho = b.load_ext(cur.take(44), 22);
            let r2 = b.load_ext(cur.take(2 * mu_top), mu_top);
            let a = b.load_ext(cur.take(2), 1)[0];
            let mut gen = Gen::new(
                b,
                &root0,
                mu_top,
                rho_top,
                fold_digits_max,
                a,
                &r2,
                &[],
                &rho,
            );
            let _ = gen.profile_d(b);
        }))
        .plus(&sealed(2 * n_fd as u64));
    // OPENINGS: a call of 128 payloads of 16 lanes, each absorbed and linked.
    let openings_gen = data_rows("OPENINGS body", &|b| {
        let mut cur = Cursor(0);
        let (mut sp, _) = b.restore_load(cur.take(16), 0, 2);
        let z = b.zero();
        let _ = openings_body(b, &mut sp, &mut cur, [z; 8], 128, 16);
    })
    .plus(&wrap_min);
    // ROOT(μ) and ROOT_END(μ), a successor size's, at its widest ρ band.
    let wide = superset(&Bounds::new(&kinds, k_most));
    let mut bands: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    for &(m, r) in wide.iter() {
        let e = bands.entry(m).or_insert((r as usize, r as usize));
        e.0 = e.0.min(r as usize);
        e.1 = e.1.max(r as usize);
    }
    let end_kind = kinds
        .iter()
        .min_by_key(|k| {
            let root = Root::new(std::slice::from_ref(*k), GROUPING).unwrap();
            rows("ROOT_END", &|b| {
                batch::root_end(b, &ledger, &root);
            })
            .arith
        })
        .unwrap();
    let end_root = Root::new(std::slice::from_ref(end_kind), GROUPING).unwrap();
    let end_old_body = data_rows("ROOT_END body", &|b| {
        let mut cur = Cursor(0);
        let p = Pending::load(b, &end_root.plan, &mut cur);
        let _ = op::root_end(b, &end_root, &p);
    });
    let end_wrap = minus(&root_end, &end_old_body).plus(&extra(old_lanes(&end_root.plan)));
    let mut roots_gen: BTreeMap<u32, (Rows, Rows, Rows)> = BTreeMap::new();
    for (&mu, batch) in &rep_of_mu {
        let ks: Vec<Kind> = batch.iter().map(|&i| kinds[i]).collect();
        let root = Root::new(&ks, GROUPING).expect("it plans");
        let plan = &root.plan;
        let band = bands
            .get(&mu)
            .copied()
            .unwrap_or((plan.tau1(), plan.tau1()));
        let band = (band.0.min(plan.tau1()), band.1.max(plan.tau1()));
        let old_body = data_rows("ROOT body", &|b| {
            let mut cur = Cursor(0);
            let (mut sp, _) = b.restore_load(cur.take(16), 0, 2);
            let _ = op::root(b, &root, &mut sp, &mut cur);
        });
        let gen_body = data_rows("ROOT(μ) body", &|b| {
            let mut cur = Cursor(0);
            let (mut sp, _) = b.restore_load(cur.take(16), 0, 2);
            let t = b.load(cur.take(9), 9);
            let totals = Running::of_lanes(&t);
            let _ = root_mu(b, plan, &mut sp, &mut cur, &totals, band, mu_top, rho_top);
        });
        let half = extra(old_lanes(plan));
        let half = Rows {
            arith: half.arith / 2,
            rounds: half.rounds / 2,
            ..half
        };
        let (at4, one) = roots[&mu];
        let root4 = minus(&at4, &times(&old_body, 4))
            .plus(&times(&gen_body, 4))
            .plus(&times(&half, 4));
        let root1 = minus(&one, &old_body).plus(&gen_body).plus(&half);
        let end_body = data_rows("ROOT_END(μ) body", &|b| {
            let mut cur = Cursor(0);
            let p = GPending::load(b, &mut cur, mu_top, rho_top);
            let _ = root_end_mu(b, &p, mu as usize, false);
        });
        roots_gen.insert(mu, (root4, root1, end_wrap.plus(&end_body)));
        if mu == *rep_of_mu.keys().next().unwrap() {
            println!(
                "  generic bodies at μ {mu}, ρ band {band:?}: ROOT {} (compiled {}), ROOT_END {} (compiled {})",
                gen_body.arith, old_body.arith, end_body.arith, end_old_body.arith
            );
        }
    }
    for (i, &(f, h)) in pairs.iter().enumerate() {
        println!(
            "  GROUP({f}, {h}): generic {} RX_ARITH, {} RX_CHAL; stand-in {} + {}",
            groups_gen[i].arith, groups_gen[i].chal, groups[i].0.arith, groups[i].1.arith
        );
    }
    println!(
        "  generic OPENSLICE {} | PROFILE {} | OPENINGS {} | the D profile {} lanes",
        openslice_gen.arith, profile_gen.arith, openings_gen.arith, n_fd
    );

    // The fixed programs, N22's.
    let mut fixed_rows = fixed(names::START)
        .plus(&fixed(names::FINISH))
        .plus(&fixed(names::FLIP))
        .plus(&fixed(names::BATCH_BEGIN))
        .plus(&fixed(names::merge(true)))
        .plus(&fixed(names::merge(false)))
        .plus(&fixed(&names::batch_end(Sink::Segs)));
    for at in table::BATCH_POSITIONS {
        fixed_rows = fixed_rows.plus(&fixed(&names::shard_end(at)));
    }
    for e in fixed_table.programs() {
        if e.name.starts_with("WORDS(") {
            fixed_rows = fixed_rows.plus(&Rows::of(&e.counts));
        }
    }

    let sum = |xs: &mut dyn Iterator<Item = Rows>| xs.fold(Rows::default(), |a, r| a.plus(&r));
    let shard_rows = sum(&mut shards.iter().copied());
    let group_rows = sum(&mut groups.iter().map(|(c, o)| c.plus(o)));
    let walk_rows = sum(&mut walks.values().copied());
    let pct = |n: u64| 100.0 * n as f64 / heights.arith as f64;
    println!(
        "per part: SHARDs {} | GROUPs {} | statements {} | walks {} | fixed {} | PROFILE {} | OPENSLICE {} | ROOT_END {} | layout {}",
        shard_rows.arith, group_rows.arith, statements.arith, walk_rows.arith, fixed_rows.arith,
        profile.arith, openslice.arith, root_end.arith, layout_check.arith
    );
    for (mu, (t, calls)) in &tails {
        println!(
            "  μ {mu}: tail {} ({calls} calls), ROOT×4 {}",
            t.arith, roots[mu].0.arith
        );
    }

    for k in [1usize, 2, 4, 8, 16, 32, 64, 128, 184, 231] {
        let b = Bounds::new(&kinds, k);
        let sup = superset(&b);
        let mus: Vec<u32> = (b.mu.0..=b.mu.1).collect();
        let sampled_k: BTreeSet<(u32, u32)> = all
            .classes
            .iter()
            .filter(|(_, batch)| batch.len() <= k)
            .map(|(c, _)| *c)
            .collect();
        let tail_rows = sum(&mut mus.iter().map(|m| tails[m].0));
        let per_class = |c: &(u32, u32)| {
            roots[&c.0].0.plus(&root_end).plus(
                &layout_check
                    .plus(&layout_check)
                    .plus(&layout_check)
                    .plus(&layout_check),
            )
        };
        let base_rows = shard_rows
            .plus(&group_rows)
            .plus(&statements)
            .plus(&walk_rows)
            .plus(&fixed_rows)
            .plus(&profile)
            .plus(&openslice)
            .plus(&openings_call)
            .plus(&tail_rows);
        let with = |cs: &mut dyn Iterator<Item = (u32, u32)>| {
            cs.fold(base_rows, |a, c| a.plus(&per_class(&c)))
        };
        let table_sup = with(&mut sup.iter().copied());
        let table_sam = with(&mut sampled_k.iter().copied());
        let table_fb = with(&mut mus.iter().map(|&m| (m, 0)));

        // The worst run: K shards of the costliest kind in RX_ARITH, its
        // blocks, its slices and the costliest tail it may reach.
        let worst = (0..kinds.len())
            .max_by_key(|&i| shards[i].arith + groups[i].0.arith + groups[i].1.arith)
            .unwrap();
        let n_max = parts.iter().map(|p| p.blocks).max().unwrap();
        let blocks = k * n_max;
        let slices = blocks.div_ceil(256);
        let opening_calls = blocks.div_ceil(2048);
        let mu_hi = b.mu.1;
        let mut run = fixed(names::START).plus(&fixed(names::FINISH));
        let mut calls = 0u64;
        // `n` calls whose rows are `r` each; or, `once`, `n` calls whose rows
        // together are `r`.
        let mut call = |r: &Rows, n: u64, run: &mut Rows| {
            for _ in 0..n {
                *run = run.plus(r).plus(&fixed(names::FLIP));
            }
            calls += 2 * n;
        };
        let once = |r: &Rows, n: u64, run: &mut Rows, calls: &mut u64| {
            *run = run.plus(r);
            for _ in 0..n {
                *run = run.plus(&fixed(names::FLIP));
            }
            *calls += 2 * n;
        };
        if k == 1 {
            println!(
                "  the worst shard, ({}, {}): SHARD {} GROUP {} + {} data, statement {}",
                pairs[worst].0,
                pairs[worst].1,
                shards[worst].arith,
                groups[worst].0.arith,
                groups[worst].1.arith,
                statement_most.arith
            );
        }
        let one_shard = shards[worst]
            .plus(&groups[worst].0)
            .plus(&groups[worst].1)
            .plus(&statement_most)
            .plus(&fixed(&names::shard_end(2)));
        call(&fixed(names::BATCH_BEGIN), 1, &mut run);
        call(&one_shard, k as u64 * 4 / 4, &mut run);
        call(&openings_call, opening_calls as u64, &mut run);
        call(&roots[&mu_hi].1, 1, &mut run);
        call(&profile, 1, &mut run);
        call(&openslice, slices as u64, &mut run);
        call(&root_end, 1, &mut run);
        let mut tail_calls = 0;
        once(&tails[&mu_hi].0, tails[&mu_hi].1, &mut run, &mut tail_calls);
        for key in &walk_of[&mu_hi] {
            call(&walks[key], 1, &mut run);
        }
        call(&fixed(names::merge(true)), 1, &mut run);
        call(&fixed(&names::batch_end(Sink::Segs)), 1, &mut run);
        // Its RX_CHAL rows: each shard's challenges and the tail's.
        let chal = k as u64 * (258 + 12 * n_max as u64) + tails[&mu_hi].0.chal;
        run.chal = chal;
        let calls = calls + tail_calls;
        let over = run_over(class, &heights, &run, calls);
        println!(
            "K {k:>3}: classes {:>3} superset / {:>3} sampled / {:>2} μ | table RX_ARITH {:>8} ({:5.1}%) superset, {:>8} ({:5.1}%) sampled, {:>8} ({:5.1}%) fallback | worst run RX_ARITH {:>8} ({:5.1}%), RX_ROUNDS {:>8}, RX_CHAL {:>8}, {} calls: {}",
            sup.len(),
            sampled_k.len(),
            mus.len(),
            table_sup.arith,
            pct(table_sup.arith),
            table_sam.arith,
            pct(table_sam.arith),
            table_fb.arith,
            pct(table_fb.arith),
            run.arith,
            pct(run.arith),
            run.rounds,
            run.chal,
            calls,
            over.unwrap_or_else(|| "fits".into()),
        );
        println!(
            "        superset table RX_CHAL {} of {}, RX_IO {} of {}",
            table_sup.chal, heights.chal, table_sup.io, heights.io
        );

        // The generic programs' table and worst run.
        let groups_all = sum(&mut groups_gen.iter().copied());
        let mut table_gen = shard_rows
            .plus(&groups_all)
            .plus(&statements)
            .plus(&walk_rows)
            .plus(&fixed_rows)
            .plus(&profile_gen)
            .plus(&openslice_gen)
            .plus(&openings_gen)
            .plus(&tail_rows);
        for m in &mus {
            table_gen = table_gen.plus(&roots_gen[m].0).plus(&roots_gen[m].2);
        }
        let worst_g = (0..kinds.len())
            .max_by_key(|&i| shards[i].arith + groups_gen[i].arith)
            .unwrap();
        let mut run_g = fixed(names::START).plus(&fixed(names::FINISH));
        let mut calls_g = 0u64;
        let mut call_g = |r: &Rows, n: u64, run: &mut Rows| {
            for _ in 0..n {
                *run = run.plus(r).plus(&fixed(names::FLIP));
            }
            calls_g += 2 * n;
        };
        let one_shard_g = shards[worst_g]
            .plus(&groups_gen[worst_g])
            .plus(&statement_most)
            .plus(&fixed(&names::shard_end(2)));
        call_g(&fixed(names::BATCH_BEGIN), 1, &mut run_g);
        call_g(&one_shard_g, k as u64, &mut run_g);
        call_g(&openings_gen, opening_calls as u64, &mut run_g);
        call_g(&roots_gen[&mu_hi].1, 1, &mut run_g);
        call_g(&profile_gen, 1, &mut run_g);
        call_g(&openslice_gen, slices as u64, &mut run_g);
        call_g(&roots_gen[&mu_hi].2, 1, &mut run_g);
        for key in &walk_of[&mu_hi] {
            call_g(&walks[key], 1, &mut run_g);
        }
        call_g(&fixed(names::merge(true)), 1, &mut run_g);
        call_g(&fixed(&names::batch_end(Sink::Segs)), 1, &mut run_g);
        let mut tail_calls_g = 0;
        once(
            &tails[&mu_hi].0,
            tails[&mu_hi].1,
            &mut run_g,
            &mut tail_calls_g,
        );
        run_g.chal = k as u64 * (258 + 12 * n_max as u64) + tails[&mu_hi].0.chal;
        let calls_g = calls_g + tail_calls_g;
        let over_g = run_over(class, &heights, &run_g, calls_g);
        println!(
            "  GENERIC K {k:>3}: {} μ | table RX_ARITH {:>8} ({:5.1}%), RX_CHAL {} ({:5.1}%), RX_ROUNDS {} | worst run RX_ARITH {:>8} ({:5.1}%), RX_ROUNDS {:>8} ({:5.1}%), RX_CHAL {:>8} ({:5.1}%), {} calls: {}",
            mus.len(),
            table_gen.arith,
            pct(table_gen.arith),
            table_gen.chal,
            100.0 * table_gen.chal as f64 / heights.chal as f64,
            table_gen.rounds,
            run_g.arith,
            pct(run_g.arith),
            run_g.rounds,
            100.0 * run_g.rounds as f64 / heights.rounds as f64,
            run_g.chal,
            100.0 * run_g.chal as f64 / heights.chal as f64,
            calls_g,
            over_g.unwrap_or_else(|| "fits".into()),
        );
    }
}

const CLASS: verifier_core::VerifyError = verifier_core::VerifyError::Constraint { layer: 1 };
