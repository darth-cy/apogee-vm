//! **The leaf fits its class** (`docs/spec/recursion.md` §6.4,
//! `docs/spec/orchestration.md` §1.3): at `K`, 32, the leaf's
//! table over the standard pairs keeps a `−1` row below each of `N22`'s
//! program-table heights (`docs/spec/rx.md` §3.2), or its image would not
//! derive; and the worst run a legal batch of `K` shards can make fits
//! `N22`: its phase calls within the prover slots, its advice within the
//! windows, and every RX family's rows within its height. From the tables
//! alone: no image is derived and nothing proved.
//!
//! **The worst run** is a bound, priced by [`estimate`] from
//! the calls the leaf's native run makes (`recursion::node::run`), each the
//! most of its own part, so that no legal batch's run passes it: `K` times
//! the costliest pair's `STATEMENT` (at its costliest position), `SHARD`
//! and `GROUP`, with the costliest `SHARD_END`; both public strings at
//! their longest in `WORDS` pieces; the `OPENINGS` pieces and `OPENSLICE`s
//! of the most opening slices `K` shards make; the costliest successor
//! size's `ROOT` (at its costliest position), `PROFILE`, `ROOT_END` and
//! tail (every `FOLD`, the `TERMINAL` and the response's walk); the costlier
//! `MERGE`; `BATCH_BEGIN(K)` and `BATCH_END`.

use constants::guest_memory::PUBLIC_PAYLOAD_BYTES;
use constants::K;
use pcs_verify::params::OPEN_SLICE;
use recursion::class::{self, Rows, ADVICE_BYTES, HEIGHTS, SLOTS};
use recursion::classes::{standard_pairs, Parts};
use recursion::image::FRAME_BYTES;
use recursion::node::Sink;
use recursion::programs::response::pieces;
use recursion::programs::shard::run::{words_steps, Step};
use recursion::programs::shard::{Shape, INPUT_STRING, OUTPUT_STRING};
use recursion::programs::terminal::Term;
use recursion::table::{names, Leaf, Table, BATCH_POSITIONS, OPENINGS_PIECES, TAIL_AT};
use recursion::PlanError;

/// What a node takes to verify its items (`docs/spec/orchestration.md`
/// §1.4).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cost {
    /// Each RX family's rows, as the plan counts them: every call's
    /// program's, `START`'s and `FINISH`'s, and a frame row a slot among
    /// `RX_IO`'s.
    rows: Rows,
    /// Its calls in the prover slots 1 to `T − 2`: every call but `START`
    /// and `FINISH`, the `FLIP` after each phase call among them.
    calls: u64,
    /// Its advice's bytes, as the plan lays it: the payload, word 0, its
    /// length, the executor's (`docs/spec/recursion.md` §2.4).
    advice: u64,
    /// Each RX family's part of the class's table, which derivation holds
    /// below the family's height.
    table: Rows,
}

impl Cost {
    /// The first of the class's limits the node passes: the
    /// `PlanError::Capacity` `recursion::plan` returns for the same items, in
    /// its order — the `T − 2` prover slots, the advice's `k` windows, one
    /// shard of each RX family — then the table's, an RX family's part at or
    /// above its height, which derivation refuses (`RxTableTooShort`); `None`
    /// where the class holds the node.
    fn over(&self) -> Option<PlanError> {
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
fn estimate(table: &Table, calls: &[String]) -> Result<Cost, PlanError> {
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

/// A program's rows in the table.
fn rows(t: &Table, name: &str) -> Rows {
    t.get(name)
        .unwrap_or_else(|| panic!("{name} in the table"))
        .rows()
}

/// The costliest of `names`, by `RX_ARITH`, then `RX_ROUNDS`.
fn costliest(t: &Table, names: impl IntoIterator<Item = String>) -> String {
    names
        .into_iter()
        .max_by_key(|n| {
            let r = rows(t, n);
            (r.arith, r.rounds)
        })
        .expect("a name")
}

/// The tail of successor size `μ`, as the native run calls it: every
/// `FOLD`, the `TERMINAL`, then the response's walk.
fn tail(leaf: &Leaf, mu: usize) -> Vec<String> {
    let (plan, _) = &leaf.roots[&mu];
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
    out
}

/// The worst run's phase calls (the module's note), in the native run's
/// order; `START`, the `FLIP`s and `FINISH` are `estimate`'s.
fn worst_calls(leaf: &Leaf, t: &Table) -> Vec<String> {
    let k = leaf.k;
    let arith = |n: &str| rows(t, n).arith;
    let mut calls = vec![names::batch_begin(k)];

    // The costliest shard: its STATEMENT, SHARD and GROUP, SHARD_END the
    // costliest at any position.
    let shard_end = costliest(t, BATCH_POSITIONS.map(names::shard_end));
    let shards: Vec<[String; 3]> = leaf
        .pairs
        .iter()
        .zip(&leaf.kinds)
        .map(|(&(f, h), ka)| {
            let fc = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
            let ell = Shape::of(&fc.artifact).memory_lanes;
            [
                costliest(t, (1..=8u8).map(|g| names::statement(ell, g))),
                names::shard(f, h.trailing_zeros()),
                names::group_kind(&ka.kind),
            ]
        })
        .collect();
    let worst = shards
        .iter()
        .max_by_key(|s| s.iter().map(|n| arith(n)).sum::<u64>())
        .expect("a pair");
    for _ in 0..k {
        calls.extend([worst[0].clone(), worst[1].clone(), shard_end.clone()]);
    }

    // Both public strings at their longest.
    let bytes = vec![0; PUBLIC_PAYLOAD_BYTES as usize];
    for s in [INPUT_STRING, OUTPUT_STRING] {
        for step in words_steps(s, &bytes) {
            let Step::Words { lanes, last, .. } = step else {
                unreachable!("a string's walk is WORDS calls")
            };
            calls.push(names::words(s, lanes, last));
        }
    }

    // The opening: the most opening slices `K` shards make, its payloads
    // in pieces, largest first.
    let blocks = k * leaf
        .kinds
        .iter()
        .map(|ka| Parts::of(&ka.kind).expect("a root").blocks)
        .max()
        .expect("a kind");
    let slices = blocks.div_ceil(OPEN_SLICE);
    let (mut left, mut first) = (slices, true);
    while left > 0 {
        let n = *OPENINGS_PIECES
            .iter()
            .rev()
            .find(|&&p| p <= left)
            .expect("a piece");
        calls.push(costliest(
            t,
            BATCH_POSITIONS.map(|at| names::openings(at, n, first)),
        ));
        first = false;
        left -= n;
    }

    // The costliest successor size's root and tail.
    let root = |mu: usize| costliest(t, BATCH_POSITIONS.map(|at| names::root_mu(mu, at)));
    let mu = *leaf
        .roots
        .keys()
        .max_by_key(|&&mu| {
            arith(&root(mu))
                + arith(&names::root_end_mu(mu))
                + tail(leaf, mu).iter().map(|n| arith(n)).sum::<u64>()
        })
        .expect("a successor size");
    calls.push(root(mu));
    calls.push(names::PROFILE.into());
    for _ in 0..k {
        calls.push(worst[2].clone());
    }
    for s in 0..slices {
        calls.push(names::openslice(s == 0));
    }
    calls.push(names::root_end_mu(mu));
    calls.extend(tail(leaf, mu));
    calls.push(costliest(
        t,
        [
            names::merge(true).to_string(),
            names::merge(false).to_string(),
        ],
    ));
    calls.push(names::batch_end(Sink::Segs));
    calls
}

fn pct(n: u64, h: u64) -> f64 {
    100.0 * n as f64 / h as f64
}

/// The leaf's line: its successor sizes, programs, table and worst run
/// against `N22`.
fn line(leaf: &Leaf, t: &Table, c: &Cost) -> String {
    let h = class::HEIGHTS;
    let tr = t.rows();
    format!(
        "K {K}: {:>2} μ, {:>3} programs | table ARITH {:5.1}% ROUNDS {:5.1}% IO {:5.1}% CHAL {:5.1}% | \
         worst run ARITH {:6.1}% ROUNDS {:6.1}% IO {:5.1}% CHAL {:5.1}%, {} of {} slots | {}",
        leaf.roots.len(),
        t.entries.len(),
        pct(tr.arith, h.arith),
        pct(tr.rounds, h.rounds),
        pct(tr.io, h.io),
        pct(tr.chal, h.chal),
        pct(c.rows.arith, h.arith),
        pct(c.rows.rounds, h.rounds),
        pct(c.rows.io, h.io),
        pct(c.rows.chal, h.chal),
        c.calls,
        class::SLOTS - 2,
        match c.over() {
            None => "fits".to_string(),
            Some(e) => format!("over: {e:?}"),
        }
    )
}

/// **The leaf at `K` fits `N22`**: its table over the standard pairs, the one
/// `prove_final` sets up, keeps a `−1` row below each program-table height,
/// and its worst run passes none of the class's limits. A node's statement is
/// one batch: its shape is at most `K` positions.
#[test]
fn the_leaf_at_k_fits_n22() {
    let leaf = Leaf::new(&standard_pairs(), K as usize).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let t = recursion::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let c = estimate(&t, &worst_calls(&leaf, &t)).unwrap_or_else(|e| panic!("{e:?}"));
    println!("{}", line(&leaf, &t, &c));
    assert_eq!(c.over(), None, "the worst run at K");
    assert!(
        class::shape().expect("the node shape").len() <= K as usize,
        "a node's statement is one batch"
    );
}

/// **W fits its class** (`docs/spec/recursion.md` §4.8): its table keeps a
/// `−1` row below each program-table height of `class::WRAP`, and its worst
/// run — its child's batch at its worst, every closing program of its table
/// once, `START` and `FINISH`, a bound for a top proved under the node
/// shape — passes none of W's limits.
#[test]
fn w_fits_its_class() {
    let w = class::WRAP;
    assert!(w.profile().shape().is_some(), "W's families have circuits");
    let shape = class::shape().expect("the node shape");
    let nodes = Leaf::new(&class::config(), shape.len()).expect("the node statement's leaf");
    let t = recursion::table::wrap_table(&nodes).expect("W's table");
    let mut calls = worst_calls(&nodes, &t);
    let node = (recursion::programs::frame::NODE, nodes.pairs.len());
    let closing = recursion::table::closing_programs(&nodes.pairs, &[node]).expect("closing");
    calls.extend(closing.into_iter().map(|(name, _)| name));
    let c = estimate(&t, &calls).unwrap_or_else(|e| panic!("{e:?}"));
    println!(
        "W: table {:?}, run {:?}, {} calls, {} advice bytes",
        t.rows(),
        c.rows,
        c.calls,
        c.advice
    );
    let (h, tr) = (w.heights, t.rows());
    assert!(c.calls <= u64::from(SLOTS) - 2 && c.advice <= w.advice_bytes());
    for ((what, n), (_, height)) in c.rows.named().into_iter().zip(h.named()) {
        assert!(n <= height, "W's run: {n} {what} rows, above {height}");
    }
    for (n, height) in [(tr.io, h.io), (tr.arith, h.arith), (tr.chal, h.chal)] {
        assert!(n < height, "W's table: {n} rows, at or above {height}");
    }
    let img = loader::load_elf(&recursion::image(&t)).expect("W's image loads");
    let (_, config) =
        program::decode_program(&img, &w.params()).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(config.families, w.config(), "W's image derives its class");
}
