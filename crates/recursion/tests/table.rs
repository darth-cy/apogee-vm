//! A class's table, its image and its plan (`docs/spec/recursion.md` §2,
//! §6.4, §6.5): the image loads and derives its class's R-profile and one
//! identity; slots 0 and `K − 1` hold `START` and `FINISH`; every program is
//! admitted under its spec within its class's heights; a plan's frames flip
//! after every phase call and run nothing past the last; and, recorded at
//! the first run, each table's rows against §6.4.
//!
//! **Compiled out** until stage 3: the menu tables' tests, which the leaf's table replaces (K-shard stage 3b).
#![cfg(any())]

use std::collections::BTreeMap;

use constants::delegation::rx::{COUNT, DATA, PROG, ZERO};
use constants::ecall;
use constants::family;
use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use loader::{load_elf, Slot as Code};
use pcs_verify::SetupClaim;
use recursion::class::{Class, Menu, Rows};
use recursion::emit;
use recursion::image::{self, driver_len, finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{Call, Run};
use recursion::plan::{lay, PlanError};
use recursion::programs::frame::Record;
use recursion::table::{self, names, position, string_pieces, Table};
use verifier_core::node::legacy::{NodeJournal, NodeLists};
use verifier_core::ZERO_DIGEST;

/// `class`'s table at the reference deployment's menu.
fn reference(class: Class) -> Table {
    table::table(class, &Menu::reference(class))
        .unwrap_or_else(|e| panic!("{}'s table: {e}", class.name()))
}

/// `N20`'s table deployed alone, its menu its own node shape: no profile,
/// so it closes no block from segments.
fn alone() -> Table {
    table::table(Class::N20, &Menu::new(&[Class::N20], &[]))
        .unwrap_or_else(|e| panic!("N20's table: {e}"))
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

/// orchestration.md §1.2: `N20`'s menu is `𝔫(N20)`, `𝔫(N22)` and the
/// reference shape, `N22`'s the two node shapes.
#[test]
fn the_reference_menus() {
    let node = |c: Class| c.shape().expect("a node shape");
    let reference = verifier_core::Profile::reference()
        .shape()
        .expect("the reference shape");
    assert_eq!(reference.len(), 43);
    assert_eq!(
        Menu::reference(Class::N20).shapes(),
        [node(Class::N20), node(Class::N22), reference]
    );
    assert_eq!(
        Menu::reference(Class::N22).shapes(),
        [node(Class::N20), node(Class::N22)]
    );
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
    // A node's input, 148 lanes, then the output's frame: io at 8.
    assert_eq!(position(2 + 148 + 2), 8);
    // A node's journal, 82 lanes: 64, 16, then the last 2.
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
/// of 64 and 8 lanes alone, largest first, then the last, below 8; a node's
/// journal, 82 lanes, in four calls; the longest output, 2,340 lanes, in 41.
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

/// **Every program in the table is admitted** (`docs/spec/recursion.md`
/// §6.6 item 4): `emit::check` re-runs every static check over its records
/// alone — `program::rx_check`, L2–L5 under its spec — and its rows fit its
/// class's heights; the names are one a program, the rpcs the programs
/// concatenated; and the table holds every fixed program.
#[test]
fn every_program_in_the_table_is_admitted_and_fits_its_class() {
    for class in Class::ALL {
        let t = reference(class);
        let heights = class.heights();
        let mut rpc = 0;
        for e in &t.entries {
            let name = &e.program.name;
            assert_eq!(e.rpc, rpc, "{name}: the programs concatenated");
            rpc += e.program.records.len() as u64;
            let counts = emit::check(&e.program.records, &e.spec)
                .unwrap_or_else(|err| panic!("{} {name}: {err}", class.name()));
            assert_eq!(counts, e.program.counts, "{name}");
            let rows = Rows::of(&counts);
            for ((what, n), (_, h)) in rows.named().into_iter().zip(heights.named()) {
                assert!(
                    n <= h,
                    "{} {name}: {n} {what} rows, above {h}",
                    class.name()
                );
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
            names::BATCH_BEGIN,
            names::CLOSE_NODE,
            names::TAKE,
        ] {
            assert!(t.get(name).is_some(), "{}: {name}", class.name());
        }
        for at in [2, 4, 6, 8] {
            assert!(t.get(&names::shard_end(at)).is_some());
        }
        // A shape's root fold: ROOT at four positions, a GROUP a position.
        for (s, kinds) in t.shapes().iter().enumerate() {
            assert!(t.get(&names::profile(s)).is_some());
            assert!(t.get(&names::root_end(s)).is_some());
            for g in 0..kinds.len() {
                assert!(t.get(&names::group(s, g)).is_some(), "GROUP(s{s}, {g})");
            }
        }
        // The circuit digests IDENTITY absorbs, the registry's.
        for (&(f, h), c) in &t.circuits {
            let fc = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
            assert_eq!(c.digest, verifier_core::circuit_digest(&fc), "({f}, {h})");
        }
    }
}

/// A class with a profile closes its blocks, and its table holds `ctx1`'s
/// programs; one with none holds none of them.
#[test]
fn only_a_class_with_a_profile_closes() {
    let n20 = reference(Class::N20);
    let n22 = reference(Class::N22);
    for name in [
        names::close(1),
        names::batch_end(recursion::node::Sink::Ctx(1)),
    ] {
        assert!(n20.get(&name).is_some(), "N20: {name}");
        assert!(n22.get(&name).is_none(), "N22: {name}");
    }
    let header = |t: &Table, k: usize| {
        t.entries
            .iter()
            .any(|e| e.program.name.starts_with(&format!("HEADER(ctx{k}")))
    };
    assert!(header(&n20, 1) && !header(&n22, 1));
    assert!(header(&n20, 0) && header(&n22, 0));
}

/// **A profile opens every family of its config** (`docs/spec/orchestration.md`
/// §1.2, `docs/spec/recursion.md` §6.4): of a config whose `POSEIDON2`,
/// stack and advice have no shard, `Profile::of` keeps the three at 0, and
/// the table's `HEADER` counts all seven families into both contexts, with
/// an `IDENTITY` and a `FAMILY` a family; the three at 0 have no `SHARD`,
/// the two window families no `POSITION` and, for `ZERO_WINDOWS`, no window
/// ids' `WINDOW`, and the profile's shape is its four counted shards.
#[test]
fn a_profile_opens_every_family_of_its_config() {
    use recursion::programs::frame::BASE;
    use verifier_core::{Profile, VmConfig};

    const W: u32 = 1 << 16;
    let config = VmConfig {
        families: vec![
            (family::ADD_SUB_LUI_AUIPC, family::ADD_SUB_COMPACT_HEIGHT),
            (family::INIT_TEARDOWN, W),
            (family::ZERO_WINDOWS, W),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, W),
            (family::POSEIDON2, W),
        ],
        bytecode_size_words: 1 << 20,
    };
    let at_zero = [
        family::ZERO_WINDOWS,
        family::ADVICE_WINDOWS,
        family::POSEIDON2,
    ];
    let profile = Profile::of(&config, &[1, 1, 0, 1, 1, 0, 0]);
    for f in at_zero {
        assert!(profile.families.contains(&(f, W, 0)), "family {f} at 0");
    }
    assert_eq!(profile.shape().map(|s| s.len()), Some(4), "four shards");

    let t = table::table(Class::N20, &Menu::new(&[Class::N20], &[profile]))
        .unwrap_or_else(|e| panic!("N20's table: {e}"));
    let m = config.families.len();
    for k in 0..2 {
        let name = names::header(k, BASE, m);
        assert!(t.get(&name).is_some(), "{name}");
    }
    let named = |prefix: &str| t.entries.iter().any(|e| e.program.name.starts_with(prefix));
    for &(f, h) in &config.families {
        assert!(named(&format!("IDENTITY({f}, {h}, ")), "IDENTITY({f}, {h})");
        assert!(t.get(&names::family(f)).is_some(), "FAMILY({f})");
        let counted = !at_zero.contains(&f);
        // A window family's POSITION is its own; every other family's is
        // the one `POSITION` the counted ones share (`docs/spec/recursion.md`
        // §6.4 item 4).
        if recursion::programs::open::is_window(f) {
            assert_eq!(
                t.get(&names::position(f, h)).is_some(),
                counted,
                "POSITION({f}, {h})"
            );
        }
        // N20's own families at 0 or at other heights add none of these.
        assert_eq!(
            t.get(&names::shard(f, h.trailing_zeros())).is_some(),
            counted,
            "SHARD({f}, {h})"
        );
    }
    assert!(!named("WINDOW("), "no window ids: no ZERO_WINDOWS shard");
}

/// **`OPEN`'s walk is shared across positions and contexts**
/// (`docs/spec/recursion.md` §4.2, §6.4 item 4): in `N20`'s table, which
/// opens the reference profile into `ctx0` and `ctx1` and two node classes'
/// configs into `ctx0`, only `HEADER` and `STATEMENT_END` name a context; the
/// output's pieces are its two bulk sizes and seven last ones at each of
/// eight positions and the empty last piece; `GLOBAL`, `BOUNDARY` and a
/// `COMMITMENT` of each of the profile's memory commitment lengths at every
/// position, a `POSITION` for each `(f, h)`; and all of `OPEN`'s programs are
/// fewer than one context's walk was with a program at every position (D8's
/// table at 1c8f5c3).
#[test]
fn opens_walk_is_shared_across_positions_and_contexts() {
    use recursion::programs::open::run::WINDOWS_MAX;
    use recursion::table::OUTPUT_BULK;

    const OPEN: [&str; 11] = [
        "HEADER",
        "WINDOW",
        "IDENTITY",
        "ADMIT",
        "STRING",
        "GLOBAL",
        "FAMILY",
        "COMMITMENT",
        "POSITION",
        "BOUNDARY",
        "STATEMENT_END",
    ];
    let t = reference(Class::N20);
    let kind = |name: &str| name.split('(').next().unwrap_or_default().to_string();
    let open: Vec<&str> = t
        .entries
        .iter()
        .map(|e| e.program.name.as_str())
        .filter(|name| OPEN.contains(&kind(name).as_str()))
        .collect();
    for name in &open {
        let k = kind(name);
        let ends = k == "HEADER" || k == "STATEMENT_END";
        assert_eq!(name.contains("ctx"), ends, "{name}");
    }
    for k in 0..2 {
        assert!(
            t.get(&names::statement_end(k)).is_some(),
            "STATEMENT_END(ctx{k})"
        );
    }
    let outputs = open
        .iter()
        .filter(|n| n.starts_with("STRING(output"))
        .count();
    assert_eq!(
        outputs,
        8 * (OUTPUT_BULK.len() + 7) + 1,
        "the output's pieces"
    );
    assert!(
        t.get(&names::output(0, 3, 2, true)).is_some(),
        "the empty last piece"
    );

    let profile = verifier_core::Profile::reference();
    for &(f, h, _) in &profile.families {
        let lanes = t.circuits[&(f, h)].memory_lanes;
        assert!(
            t.get(&names::position(f, h)).is_some(),
            "POSITION({f}, {h})"
        );
        for g in 1..=8 {
            assert!(
                t.get(&names::commitment(lanes, g)).is_some(),
                "COMMITMENT({lanes}, {g})"
            );
        }
    }
    for g in 1..=8 {
        assert!(t.get(&names::global(g)).is_some(), "GLOBAL({g})");
        assert!(t.get(&names::boundary(g)).is_some(), "BOUNDARY({g})");
    }

    // One context's walk as D8 emitted it: HEADER, ADMIT, an IDENTITY and a
    // FAMILY a family, the window pieces, 14 input pieces, and at each of
    // eight positions 14 output pieces, GLOBAL, STATEMENT_END and a POSITION
    // a (f, h).
    let m = profile.families.len();
    let one_context = 2 + 2 * m + WINDOWS_MAX + 14 + 8 * (14 + 2 + m);
    assert_eq!(one_context, 362);
    assert!(
        open.len() < one_context,
        "{} OPEN programs; one context's walk was {one_context}",
        open.len()
    );
}

/// **The statement walk is shared across families**
/// (`docs/spec/recursion.md` §4.2 item 6, §6.4 item 4): in every class's
/// table `FAMILY` is three programs, `FAMILY(f)` of `INIT_TEARDOWN` and
/// `ZERO_WINDOWS` and the one `FAMILY` of every other family; and
/// `POSITION` is the one `POSITION` and a `POSITION(f, h)` for each window
/// family's `(f, h)` its configs' shards have: `N20`, which opens the
/// reference profile beside the node configs, seven of them, where it had
/// 31 `POSITION`s and 25 `FAMILY`s, and `N22`, the node configs alone,
/// four.
#[test]
fn the_statement_walk_is_shared_across_families() {
    use family::{
        ADVICE_WINDOWS as ADV, INIT_TEARDOWN as INIT, PUBLIC_INPUT as PIN, PUBLIC_OUTPUT as POUT,
        PUBLIC_WINDOW_HEIGHT as P, ZERO_WINDOWS as ZERO,
    };
    let named = |t: &Table, kind: &str| -> Vec<String> {
        let mut v: Vec<String> = t
            .entries
            .iter()
            .map(|e| e.program.name.clone())
            .filter(|n| n.split('(').next() == Some(kind))
            .collect();
        v.sort();
        v
    };
    let sorted = |mut v: Vec<String>| {
        v.sort();
        v
    };
    let tables: Vec<Table> = Class::ALL.iter().map(|&c| reference(c)).collect();
    let of = |class: Class| {
        tables
            .iter()
            .find(|t| t.class == class)
            .expect("every class's table")
    };
    for t in &tables {
        let want = sorted(vec![
            names::family(INIT),
            names::family(ZERO),
            "FAMILY".into(),
        ]);
        assert_eq!(named(t, "FAMILY"), want, "{}", t.class.name());
    }
    let (w, r) = (recursion::class::WINDOW_HEIGHT, 1 << 16);
    let n20 = sorted(vec![
        "POSITION".into(),
        names::position(INIT, r),
        names::position(INIT, w),
        names::position(ZERO, r),
        names::position(PIN, P),
        names::position(POUT, P),
        names::position(ADV, r),
        names::position(ADV, w),
    ]);
    assert_eq!(named(of(Class::N20), "POSITION"), n20);
    let n22 = sorted(vec![
        "POSITION".into(),
        names::position(INIT, w),
        names::position(PIN, P),
        names::position(POUT, P),
        names::position(ADV, w),
    ]);
    assert_eq!(named(of(Class::N22), "POSITION"), n22);
    // Every family the tables' configs hold finds its FAMILY, and every
    // other than the window families the one POSITION.
    for t in &tables {
        for &(f, h) in t.circuits.keys() {
            assert!(t.get(&names::family(f)).is_some(), "FAMILY of {f}");
            if !recursion::programs::open::is_window(f) {
                assert_eq!(names::position(f, h), "POSITION");
            }
        }
        assert!(t.get("POSITION").is_some());
    }
}

// -- the image ---------------------------------------------------------------------

/// **The image loads and derives its class** (`docs/spec/recursion.md`
/// §2.1): `load_elf` reads it, with `RX_RUN` declared and the table's
/// programs in `.apogee.rx`; derivation gives the R-profile at the class's
/// heights, every RX family's table below its height; and two emissions are
/// the same bytes.
#[test]
fn the_image_loads_and_derives_the_r_profile() {
    for class in Class::ALL {
        let t = reference(class);
        let elf = image::image(&t);
        assert_eq!(
            elf,
            image::image(&reference(class)),
            "{}: one image",
            class.name()
        );
        let img = load_elf(&elf).unwrap_or_else(|e| panic!("{}: {e:?}", class.name()));
        assert_eq!(img.delegations, [ecall::RX_RUN]);
        let records: Vec<_> = t.programs().map(|p| p.records.clone()).collect();
        assert_eq!(img.rx, records, "the table's programs, in order");
        let (_, config) = program::decode_program(&img, &class.params())
            .unwrap_or_else(|e| panic!("{}: {e:?}", class.name()));
        assert_eq!(config.families, class.config(), "{}", class.name());
        assert!(config
            .families
            .iter()
            .all(|&(f, _)| f != family::JUMP_BRANCH_SLT));
    }
}

/// **The driver is two instructions a slot**, and slots 0 and `K − 1` hold
/// `START` and `FINISH` (`docs/spec/recursion.md` §2.2, §2.3): each its
/// program's rpc and ops, `START`'s data the frame list, `FINISH`'s right
/// after it; every other frame word 0; the ledger behind the frames, in no
/// file byte.
#[test]
fn slots_0_and_k_minus_1_hold_start_and_finish() {
    for class in Class::ALL {
        let t = reference(class);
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
        // Past the first four, `addi a0, a0, 16; ecall` a slot.
        for pair in code[4..4 + 2 * (k as usize - 1)].chunks(2) {
            assert_eq!(pair, [0x0105_0513, 0x0000_0073]);
        }
        assert_eq!(code[3], 0x0000_0073, "slot 0's ecall");

        let layout = class.layout();
        let word = |slot: u32, w: usize| {
            img.initial_word(layout.frames + FRAME_BYTES * slot + 4 * w as u32)
        };
        let start = t.get(names::START).expect("START");
        let finish = t.get(names::FINISH).expect("FINISH");
        assert_eq!(word(0, PROG), start.rpc as u32);
        assert_eq!(word(0, COUNT), start.ops());
        assert_eq!(word(0, DATA), START_DATA);
        assert_eq!(word(k - 1, PROG), finish.rpc as u32);
        assert_eq!(word(k - 1, COUNT), finish.ops());
        assert_eq!(word(k - 1, DATA), finish_data(class));
        assert_eq!(finish_data(class), ADVICE_ORIGIN + 4 + 16 * (k - 2));
        for slot in 1..k - 1 {
            for w in 0..4 {
                assert_eq!(word(slot, w), 0, "slot {slot} is START's to write");
            }
        }
        assert_eq!(word(0, ZERO), 0);
        assert_eq!(layout.ledger.input, layout.frames + FRAME_BYTES * k);
        let data = img
            .segments
            .iter()
            .find(|s| s.vaddr == layout.frames)
            .expect("the frames' segment");
        assert_eq!(
            data.bytes.len() as u32,
            FRAME_BYTES * k,
            "the frames' bytes"
        );
        assert_eq!(data.mem_len, FRAME_BYTES * k + 128, "the ledger's zeros");
    }
}

/// **One identity a class** (`docs/spec/program.md` §8): two emissions of a
/// class's table derive the same identity, and the two classes two.
#[test]
#[ignore = "heavy: commits every setup column of two node images, twice"]
fn each_class_derives_one_identity() {
    let identity = |class: Class| {
        let img = load_elf(&image::image(&reference(class))).expect("the image loads");
        let (tables, config) =
            program::decode_program(&img, &class.params()).expect("the image derives");
        program::program_identity(&img, &tables, &config).expect("an identity")
    };
    let ids: Vec<_> = Class::ALL.iter().map(|&c| identity(c)).collect();
    for (&class, id) in Class::ALL.iter().zip(&ids) {
        assert_eq!(identity(class), *id, "{}: one identity", class.name());
    }
    assert_ne!(ids[0], ids[1]);
}

// -- the plan ----------------------------------------------------------------------

fn journal() -> NodeJournal {
    NodeJournal {
        fam: ZERO_DIGEST,
        layer: 1,
        setup: SetupClaim {
            rho: [Fp2::ZERO; pcs_verify::SETUP_VARS],
            s: Fp2::ZERO,
        },
        nblocks: 0,
        blocks: ZERO_DIGEST,
        nsegs: 0,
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
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); 115]));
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
    let t = alone();
    let phases: Vec<(String, usize)> = vec![
        (names::BATCH_BEGIN.into(), 33 + 30),
        (names::shard_end(6), 33 + 95 + 16),
        (names::merge(true).into(), 33 + 95 + 46 + 36),
        (names::close(0), 33 + 82 + 36),
    ];
    let p = lay(&t, synthetic(&phases)).expect("a plan");
    let slots = Class::N20.slots() as usize - 2;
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
        // The call's lanes at its data pointer.
        let at = (call.data - START_DATA) as usize;
        let first = u64::from_le_bytes(p.advice[at..at + 8].try_into().expect("a lane"));
        assert_eq!(first, (1000 * j + 1) as u64);
        assert!(at + 8 * lanes <= p.advice.len());
    }
    for f in &p.frames[2 * phases.len()..] {
        assert_eq!((f.program.as_ref(), f.count), (None, 0), "runs nothing");
    }
    // The payload: the frame list from its first byte, FINISH's data, then
    // the calls', the last call's lanes its end.
    assert_eq!(word(&p.advice, START_DATA), p.frames[0].prog);
    let (last, lanes) = (&p.frames[2 * phases.len() - 2], phases[phases.len() - 1].1);
    assert_eq!(
        (last.data - START_DATA) as usize + 8 * lanes,
        p.advice.len(),
        "no word 0 in the payload"
    );
    for (j, f) in p.frames.iter().enumerate() {
        for (w, &x) in f.words().iter().enumerate() {
            let at = START_DATA + FRAME_BYTES * j as u32 + 4 * w as u32;
            assert_eq!(word(&p.advice, at), x, "slot {}'s word {w}", j + 1);
        }
    }
    assert_eq!(word(&p.advice, finish_data(Class::N20)), 7);
    assert!(
        p.rows.io >= u64::from(Class::N20.slots()),
        "a frame row a slot"
    );
}

/// The plan refuses what the class does not hold: a call whose program the
/// table lacks (`N20` alone closes no block from segments: no `CLOSE(1)`),
/// and more calls than its prover slots.
#[test]
fn a_plan_refuses_beyond_the_table_and_the_slots() {
    let t = alone();
    let off = lay(&t, synthetic(&[(names::close(1), 33)])).map(|_| ());
    assert_eq!(off, Err(PlanError::NoProgram(names::close(1))));
    let slots = Class::N20.slots() as usize - 2;
    let many = vec![(names::BATCH_BEGIN.to_string(), 33); slots / 2 + 1];
    match lay(&t, synthetic(&many)) {
        Err(PlanError::Capacity { what, needs, has }) => {
            assert_eq!(what, "prover slots");
            assert_eq!((needs, has), (2 * (slots as u64 / 2 + 1), slots as u64));
        }
        other => panic!("{:?}", other.map(|_| ())),
    }
}

// -- what the tables take ------------------------------------------------------------

/// **Each table's rows against §6.4** (`docs/spec/recursion.md` §6.4,
/// `docs/spec/orchestration.md` §1.3), recorded at the first run: each RX
/// family's rows, the measured rows beside it, then the rows by program
/// kind, largest first; a node shape's `GROUP`s' `RX_CHAL` against
/// `258·G + 12·B`. Each family must stay below its height for the image to
/// derive.
#[test]
#[ignore = "record at the first dev-server run"]
fn each_tables_rows_against_the_spec() {
    // (RX_IO, RX_ARITH, RX_CHAL) as `tests/capacity.rs` measures them,
    // orchestration.md §1.3.
    let measured = [
        (Class::N20, [106_255u64, 1_660_652, 160_444]),
        (Class::N22, [50_050, 839_905, 68_152]),
    ];
    // orchestration.md §1.1: a node shape's GROUP calls' RX_CHAL ops.
    let node_chal = [(Class::N20, 22_464u64), (Class::N22, 33_636)];
    for (class, [io, arith, chal]) in measured {
        let t = reference(class);
        let rows = t.rows();
        let h = class.heights();
        println!("{}: {} programs", class.name(), t.entries.len());
        for ((what, n), (_, height)) in rows.named().into_iter().zip(h.named()) {
            let est = match what {
                "RX_IO" => io.to_string(),
                "RX_ARITH" => arith.to_string(),
                "RX_CHAL" => chal.to_string(),
                _ => "-".into(),
            };
            println!(
                "  {what:9} {n:>10} rows, height {height:>8} ({:5.1}%), measured {est}",
                100.0 * n as f64 / height as f64
            );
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
        for (s, kinds) in t.shapes().iter().enumerate() {
            let groups: u64 = (0..kinds.len())
                .map(|g| {
                    t.get(&names::group(s, g))
                        .expect("a GROUP")
                        .program
                        .counts
                        .chal
                })
                .sum();
            println!(
                "  shape s{s}: {} positions, GROUPs' RX_CHAL {groups}",
                kinds.len()
            );
            for (c, want) in node_chal {
                if c.shape().as_ref() == Some(kinds) {
                    println!("    𝔫({}): 258·G + 12·B = {want}", c.name());
                }
            }
        }
        for ((what, n), (_, height)) in rows.named().into_iter().zip(h.named()) {
            assert!(
                n < height,
                "{}: {n} {what} rows, at or above {height}",
                class.name()
            );
        }
    }
}
