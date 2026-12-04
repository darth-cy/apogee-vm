//! The leaf's table, its image and its plan (`docs/spec/recursion.md` §2,
//! §6.4, §6.5): each class's node shape; the walks' positions and pieces;
//! every program of the leaf's table admitted under its spec within its
//! class's heights, each named once, the fixed programs and one a pair, a
//! kind and a successor size among them; the image loads and derives its
//! class's R-profile, slots 0 and `K − 1` holding `START` and `FINISH`; a
//! plan's frames flip after every phase call and run nothing past the last,
//! and a plan refuses what the table and the slots do not hold.

use std::collections::BTreeMap;

use constants::delegation::rx::{COUNT, DATA, PROG, ZERO};
use constants::ecall;
use constants::family;
use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use loader::{load_elf, Slot as Code};
use pcs_verify::SetupClaim;
use recursion::class::{Class, Rows};
use recursion::classes::standard_pairs;
use recursion::emit;
use recursion::image::{self, driver_len, finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{Call, Run};
use recursion::node::{Sink, CLAIM_LANES};
use recursion::plan::{lay, PlanError};
use recursion::programs::frame::{Record, NODE_LANES};
use recursion::table::{
    self, names, position, string_pieces, Leaf, Table, BATCH_POSITIONS, TAIL_AT,
};
use verifier_core::{NodeJournal, NodeLists, ZERO_DIGEST};

/// The leaf's `K` here.
const K: usize = 8;

/// `N22`'s leaf over the standard pairs at `K = 8`, and its table.
fn leaf() -> (Leaf, Table) {
    let leaf =
        Leaf::new(Class::N22, &standard_pairs(), K).unwrap_or_else(|e| panic!("the leaf: {e}"));
    let t = table::table(&leaf).unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    (leaf, t)
}

// -- the classes -------------------------------------------------------------------

/// orchestration.md §1.1: each class's node shape has `G` positions, `k`
/// advice windows among them, `N20`'s payload `4(k·h − 1)` bytes; §1's
/// heights, `K` and `k`, every height of its R-profile on the trace-height
/// menu, or no image of it derives (`HeightNotOnMenu`).
#[test]
fn each_class_has_its_node_shape() {
    for (class, g) in [(Class::N20, 14), (Class::N22, 24)] {
        let shape = class
            .shape()
            .expect("the registry holds every R-profile circuit");
        assert_eq!(shape.len(), g, "{}", class.name());
        let config = class.config();
        assert_eq!(config.len(), 10, "{}'s R-profile", class.name());
        assert!(config.windows(2).all(|p| p[0].0 < p[1].0), "ascending");
        assert!(class.heights().chal <= 1 << 20, "RX_CHAL at most 2^20");
        let params = class.params();
        for (f, h) in config {
            assert_eq!(params.heights[f as usize], h);
            assert!(
                family::HEIGHT_MENU.contains(&h),
                "{}: family {f} at {h}, off the menu",
                class.name()
            );
        }
    }
    let rows = |[io, arith, chal, rounds]: [u64; 4]| Rows {
        io,
        arith,
        chal,
        rounds,
    };
    assert_eq!(
        Class::N20.heights(),
        rows([1 << 18, 1 << 22, 1 << 18, 1 << 22])
    );
    assert_eq!(
        Class::N22.heights(),
        rows([1 << 20, 1 << 22, 1 << 20, 1 << 22])
    );
    assert_eq!(Class::N20.slots(), 1 << 11);
    assert_eq!(Class::N20.windows(), 6);
    assert_eq!(Class::N20.advice_bytes(), 6_291_452, "4(k·h − 1)");
}

/// The positions the walks' programs are emitted at: a fresh sponge's
/// `t`-th lane leaves `(t − 1) mod 8 + 1` in the open block, and a string's
/// pieces keep the position until the last.
#[test]
fn positions_and_pieces() {
    assert_eq!(
        (1..=17).map(position).collect::<Vec<_>>(),
        [1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8, 1]
    );
    assert_eq!(string_pieces(82), [(64, false), (16, false), (2, true)]);
    assert_eq!(string_pieces(0), [(0, true)]);
    assert_eq!(string_pieces(2340).iter().filter(|p| p.0 == 256).count(), 9);
    for lanes in 0..600 {
        let pieces = string_pieces(lanes);
        assert_eq!(pieces.iter().map(|p| p.0).sum::<usize>(), lanes);
        assert!(pieces.last().is_some_and(|&(n, last)| last && n < 8));
    }
}

/// The output's pieces (`docs/spec/recursion.md` §4.2 item 4): bulk pieces
/// of 64 and 8 lanes alone, largest first, then the last, below 8.
#[test]
fn the_outputs_pieces_are_64_and_8_lanes() {
    use recursion::table::{output_pieces, OUTPUT_BULK};

    assert_eq!(OUTPUT_BULK, [64, 8]);
    assert_eq!(
        output_pieces(82),
        [(64, false), (8, false), (8, false), (2, true)]
    );
    assert_eq!(output_pieces(0), [(0, true)]);
    assert_eq!(output_pieces(2340).len(), 36 + 4 + 1);
    for lanes in 0..3000 {
        let pieces = output_pieces(lanes);
        assert_eq!(pieces.iter().map(|p| p.0).sum::<usize>(), lanes);
        let (last, bulk) = pieces.split_last().expect("a last piece");
        assert!(last.1 && last.0 < 8);
        assert!(bulk
            .iter()
            .all(|&(n, last)| !last && OUTPUT_BULK.contains(&n)));
        assert!(bulk.iter().filter(|p| p.0 == 8).count() < 8, "{lanes}");
        assert!(bulk.windows(2).all(|w| w[0].0 >= w[1].0), "largest first");
    }
}

// -- the table ---------------------------------------------------------------------

/// **Every program in the leaf's table is admitted** (`docs/spec/recursion.md`
/// §6.6 item 4): `emit::check` re-runs every static check over its records
/// alone — `program::rx_check`, L2–L5 under its spec — and its rows fit its
/// class's heights; the names are one a program, the rpcs the programs
/// concatenated; and the table holds the fixed programs, a `SHARD` a pair, a
/// `GROUP` a kind, and `ROOT(μ)` at every batch position and `ROOT_END(μ)`
/// and its tail's `TERMINAL` for every successor size of the class set.
#[test]
fn every_program_in_the_leafs_table_is_admitted_and_fits_its_class() {
    let (leaf, t) = leaf();
    let heights = t.class.heights();
    let mut rpc = 0;
    for e in &t.entries {
        let name = &e.program.name;
        assert_eq!(e.rpc, rpc, "{name}: the programs concatenated");
        rpc += e.program.records.len() as u64;
        let counts =
            emit::check(&e.program.records, &e.spec).unwrap_or_else(|err| panic!("{name}: {err}"));
        assert_eq!(counts, e.program.counts, "{name}");
        let rows = Rows::of(&counts);
        for ((what, n), (_, h)) in rows.named().into_iter().zip(heights.named()) {
            assert!(n <= h, "{name}: {n} {what} rows, above {h}");
        }
        assert!(u64::from(e.ops()) < 1 << 20, "{name}: one call");
        assert!(
            std::ptr::eq(t.get(name).expect("by its name"), e),
            "{name} once"
        );
    }
    for name in [
        names::START,
        names::FINISH,
        names::FLIP,
        names::PROFILE,
        &names::batch_begin(K),
        &names::batch_end(Sink::Segs),
        names::merge(true),
        names::merge(false),
        &names::openslice(true),
        &names::openslice(false),
    ] {
        assert!(t.get(name).is_some(), "{name}");
    }
    for at in BATCH_POSITIONS {
        assert!(t.get(&names::shard_end(at)).is_some(), "SHARD_END({at})");
    }
    for &(f, h) in &leaf.pairs {
        let shard = names::shard(f, h.trailing_zeros());
        assert!(t.get(&shard).is_some(), "{shard}");
    }
    for k in &leaf.kinds {
        let group = names::group_kind(&k.kind);
        assert!(t.get(&group).is_some(), "{group}");
    }
    for &mu in leaf.roots.keys() {
        for at in BATCH_POSITIONS {
            let root = names::root_mu(mu, at);
            assert!(t.get(&root).is_some(), "{root}");
        }
        let end = names::root_end_mu(mu);
        assert!(t.get(&end).is_some(), "{end}");
        let terminal = names::terminal(mu as u32, TAIL_AT);
        assert!(t.get(&terminal).is_some(), "{terminal}");
    }
    // The circuit digests IDENTITY absorbs, the registry's.
    for (&(f, h), c) in &t.circuits {
        let fc = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
        assert_eq!(c.digest, verifier_core::circuit_digest(&fc), "({f}, {h})");
    }
}

/// **The leaf's image loads and derives its class's R-profile**: its
/// programs in table order, its one delegation `RX_RUN`, its config the
/// class's; and two emissions are the same bytes.
#[test]
fn the_image_loads_and_derives_the_r_profile() {
    let (_, t) = leaf();
    let class = t.class;
    let elf = image::image(&t);
    assert_eq!(elf, image::image(&leaf().1), "one image");
    let img = load_elf(&elf).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(img.delegations, [ecall::RX_RUN]);
    let records: Vec<_> = t.programs().map(|p| p.records.clone()).collect();
    assert_eq!(img.rx, records, "the table's programs, in order");
    let (_, config) =
        program::decode_program(&img, &class.params()).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(config.families, class.config());
}

/// **The driver is two instructions a slot**, and slots 0 and `K − 1` hold
/// `START` and `FINISH` (`docs/spec/recursion.md` §2.2, §2.3): each its
/// program's rpc and ops, `START`'s data the frame list, `FINISH`'s right
/// after it; every other frame word 0; the ledger behind the frames.
#[test]
fn slots_0_and_k_minus_1_hold_start_and_finish() {
    let (_, t) = leaf();
    let class = t.class;
    let img = load_elf(&image::image(&t)).expect("the image loads");
    let k = class.slots();
    let code: Vec<u32> = img
        .slots
        .iter()
        .filter_map(|s| match s {
            Code::Instruction { word, .. } => Some(*word),
            _ => None,
        })
        .collect();
    assert_eq!(code.len() as u32, driver_len(k), "2K + 5 instructions");
    for pair in code[4..4 + 2 * (k as usize - 1)].chunks(2) {
        assert_eq!(pair, [0x0105_0513, 0x0000_0073]);
    }
    assert_eq!(code[3], 0x0000_0073, "slot 0's ecall");

    let layout = class.layout();
    let word =
        |slot: u32, w: usize| img.initial_word(layout.frames + FRAME_BYTES * slot + 4 * w as u32);
    let start = t.get(names::START).expect("START");
    let finish = t.get(names::FINISH).expect("FINISH");
    assert_eq!(word(0, PROG), start.rpc as u32);
    assert_eq!(word(0, COUNT), start.ops());
    assert_eq!(word(0, DATA), START_DATA);
    assert_eq!(word(k - 1, PROG), finish.rpc as u32);
    assert_eq!(word(k - 1, COUNT), finish.ops());
    assert_eq!(word(k - 1, DATA), finish_data(class));
    assert_eq!(finish_data(class), ADVICE_ORIGIN + 4 + 16 * (k - 2));
    for slot in [1, k / 2, k - 2] {
        for w in 0..4 {
            assert_eq!(word(slot, w), 0, "slot {slot} is START's to write");
        }
    }
    assert_eq!(word(0, ZERO), 0);
    assert_eq!(layout.ledger.input, layout.frames + FRAME_BYTES * k);
}

// -- the plan ----------------------------------------------------------------------

fn journal() -> NodeJournal {
    NodeJournal {
        layer: 1,
        fam: ZERO_DIGEST,
        setup: SetupClaim {
            rho: [Fp2::ZERO; pcs_verify::SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 0,
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: ZERO_DIGEST,
        segs: ZERO_DIGEST,
    }
}

/// A run of `phases`, each `(program, lanes of data)`, as the native run
/// records one: `START`, each phase call then its `FLIP`, `FINISH`.
fn synthetic(phases: &[(String, usize)]) -> Run {
    let record = Record::from_lanes(&[Fp::ZERO; Record::<Fp>::LANES]);
    let call = |program: &str, data: Vec<Fp>| Call {
        program: program.into(),
        data,
        record,
    };
    let mut calls = vec![call(names::START, Vec::new())];
    for (j, (name, lanes)) in phases.iter().enumerate() {
        let data = (0..*lanes)
            .map(|i| Fp::from_u64((1000 * j + i + 1) as u64))
            .collect();
        calls.push(call(name, data));
        calls.push(call(names::FLIP, Vec::new()));
    }
    let finish = Record::<Fp>::LANES + NODE_LANES + CLAIM_LANES;
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); finish]));
    Run {
        journal: journal(),
        lists: NodeLists::default(),
        calls,
    }
}

/// The advice's word at the address `at`: the payload's, which begins at
/// `START_DATA`, word 0 at `ADVICE_ORIGIN` the executor's
/// (`docs/spec/recursion.md` §2.4).
fn word(advice: &[u8], at: u32) -> u32 {
    assert_eq!(START_DATA, ADVICE_ORIGIN + 4, "the payload after word 0");
    let at = (at - START_DATA) as usize;
    u32::from_le_bytes(advice[at..at + 4].try_into().expect("a word"))
}

/// **A plan's frames** (`docs/spec/recursion.md` §6.5): slot `j` the run's
/// `j`-th call after `START`, a `FLIP` after each phase call reading no
/// data, each frame its program's rpc and ops, its data where the advice
/// holds the call's lanes; `COUNT = 0` in every slot past the last; the
/// advice the payload, word 0 excluded: the frame list from its first byte,
/// `FINISH`'s data at the image's pointer.
#[test]
fn a_plan_flips_after_every_phase_call_and_runs_nothing_past_the_last() {
    let (_, t) = leaf();
    let class = t.class;
    let phases: Vec<(String, usize)> = vec![
        (names::batch_begin(K), 63),
        (names::shard_end(6), 144),
        (names::merge(true).into(), 210),
        (names::batch_end(Sink::Segs), 151),
    ];
    let p = lay(&t, synthetic(&phases)).expect("a plan");
    let slots = class.slots() as usize - 2;
    assert_eq!(p.frames.len(), slots);
    for (j, (name, lanes)) in phases.iter().enumerate() {
        let (call, flip) = (&p.frames[2 * j], &p.frames[2 * j + 1]);
        assert_eq!(call.program.as_deref(), Some(name.as_str()));
        let e = t.get(name).expect("in the table");
        assert_eq!((call.prog, call.count), (e.rpc as u32, e.ops()));
        assert_eq!(flip.program.as_deref(), Some(names::FLIP));
        let f = t.get(names::FLIP).expect("FLIP");
        assert_eq!(
            (flip.prog, flip.count, flip.data),
            (f.rpc as u32, f.ops(), 0)
        );
        let at = (call.data - START_DATA) as usize;
        let first = u64::from_le_bytes(p.advice[at..at + 8].try_into().expect("a lane"));
        assert_eq!(first, (1000 * j + 1) as u64);
        assert!(at + 8 * lanes <= p.advice.len());
    }
    for f in &p.frames[2 * phases.len()..] {
        assert_eq!((f.program.as_ref(), f.count), (None, 0), "runs nothing");
    }
    assert_eq!(word(&p.advice, START_DATA), p.frames[0].prog);
    let (last, lanes) = (&p.frames[2 * phases.len() - 2], phases[phases.len() - 1].1);
    assert_eq!(
        (last.data - START_DATA) as usize + 8 * lanes,
        p.advice.len(),
        "no word 0 in the payload"
    );
    for (j, f) in p.frames.iter().enumerate().take(2 * phases.len() + 2) {
        for (w, &x) in f.words().iter().enumerate() {
            let at = START_DATA + FRAME_BYTES * j as u32 + 4 * w as u32;
            assert_eq!(word(&p.advice, at), x, "slot {}'s word {w}", j + 1);
        }
    }
    assert_eq!(word(&p.advice, finish_data(class)), 7);
    assert!(p.rows.io >= u64::from(class.slots()), "a frame row a slot");
}

/// The plan refuses what the leaf does not hold: a call whose program its
/// table lacks (a join's `CLOSE`), and more calls than its prover slots.
#[test]
fn a_plan_refuses_beyond_the_table_and_the_slots() {
    let (_, t) = leaf();
    let off = lay(&t, synthetic(&[(names::close(false).to_string(), 33)])).map(|_| ());
    assert_eq!(
        off,
        Err(PlanError::NoProgram(names::close(false).to_string()))
    );
    let slots = t.class.slots() as usize - 2;
    let many = vec![(names::batch_begin(K), 33); slots / 2 + 1];
    match lay(&t, synthetic(&many)) {
        Err(PlanError::Capacity { what, needs, has }) => {
            assert_eq!(what, "prover slots");
            assert_eq!((needs, has), (2 * (slots as u64 / 2 + 1), slots as u64));
        }
        other => panic!("{:?}", other.map(|_| ())),
    }
}

// -- what the table takes ----------------------------------------------------------

/// **The leaf's table's rows by program kind**, recorded: each RX family's
/// rows against its height, then the rows by kind, largest first. Each
/// family must stay below its height for the image to derive.
#[test]
fn the_leafs_table_rows_by_kind() {
    let (leaf, t) = leaf();
    let rows = t.rows();
    let h = t.class.heights();
    println!(
        "the leaf at K = {K}: {} programs, {} successor sizes",
        t.entries.len(),
        leaf.roots.len()
    );
    for ((what, n), (_, height)) in rows.named().into_iter().zip(h.named()) {
        println!(
            "  {what:9} {n:>10} rows, height {height:>8} ({:5.1}%)",
            100.0 * n as f64 / height as f64
        );
        assert!(n < height, "{n} {what} rows, at or above {height}");
    }
    let mut kinds: BTreeMap<&str, (usize, Rows)> = BTreeMap::new();
    for e in &t.entries {
        let kind = e.program.name.split('(').next().unwrap_or_default();
        let slot = kinds.entry(kind).or_default();
        slot.0 += 1;
        slot.1 = slot.1.plus(&e.rows());
    }
    let mut kinds: Vec<_> = kinds.into_iter().collect();
    kinds.sort_by_key(|(_, (_, r))| std::cmp::Reverse(r.arith));
    for (kind, (n, r)) in kinds {
        println!(
            "    {kind:14} {n:>4} programs  RX_ARITH {:>8}  RX_CHAL {:>7}  RX_IO {:>7}  RX_ROUNDS {:>8}",
            r.arith, r.chal, r.io, r.rounds
        );
    }
}
