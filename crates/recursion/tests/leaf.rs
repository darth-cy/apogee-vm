//! A node proved (`docs/spec/orchestration.md` §1.1, §2.1,
//! `docs/spec/recursion.md` §2.4): what the host hands a node's executor,
//! its input and its plan's payload padded to the class's `k` windows,
//! held to the executor's layout; and, `#[ignore]`d for the dev server, a
//! leaf proved and verified at layer 1 (`recursion::prove_leaf`), its
//! journal read back: over `guests/public-io`'s block, and over the
//! reference block, stage D's check (the recursion design's §10).
//!
//! **The reference block** is `guests/amazon`'s measured run of 2026-11-22
//! (`metrics/apogee-amazon-proving-2026-11-22-18-51-58`): the guest built at
//! the release profile, its 72-byte input and its advice, at that run's
//! heights, every family at `2^16` but the cycle-owning ones at `2^20` and
//! `ADD_SUB_LUI_AUIPC` at `2^22`; its statement is the reference profile
//! (`verifier_core::Profile::reference`). Proved for recursion it is one
//! batch under the reference shape, and
//! [`the_reference_block_proved_for_recursion_is_archived`] writes it where
//! `APOGEE_REFERENCE_LEAF` names, `<directory>/<stem>`
//! (`verifier::proof_archive`), for this file's leaf and `tests/cost.rs`'s
//! `the_reference_leaf_fits_n20` to read:
//!
//! ```text
//! APOGEE_REFERENCE_RUN=<the run's raw/>  APOGEE_REFERENCE_LEAF=<dir>/<stem> \
//!   cargo test --release -p recursion --test leaf -- --ignored --test-threads=1 \
//!   the_reference_block_proved_for_recursion_is_archived
//! ```

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use constants::family;
use constants::guest_memory::ADVICE_ORIGIN;
use emulator::GuestIo;
use field::{Fp, Fp2};
use pcs_verify::SetupClaim;
use program::ProgramParams;
use prover::BatchCut;
use recursion::class::{Class, Menu, WINDOW_HEIGHT};
use recursion::image::{finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{Call, Item, Run};
use recursion::plan::{lay, PlanError};
use recursion::programs::frame::Record;
use recursion::table::{self, names, Table};
use recursion::{prove, prove_leaf, NodeProof, NodeSetup};
use verifier_core::{
    blocks_chain, check_setup_claim, BlockClaim, BlockProof, NodeInput, NodeJournal, NodeLists,
    Profile, ProgramIdentity, VerifyingKey, ZERO_DIGEST,
};

/// A leaf's input: layer 1, admitting `admitted`.
fn leaf_input(admitted: &[ProgramIdentity]) -> NodeInput {
    NodeInput {
        layer: 1,
        admitted: admitted.to_vec(),
    }
}

// ---------------------------------------------------------------------------
// What the host hands a node's executor
// ---------------------------------------------------------------------------

/// `FINISH`'s data in a synthetic run: `R`, the node blob, the running
/// claim.
const FINISH_LANES: usize = 115;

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
    calls.push(call(names::FINISH, vec![Fp::from_u64(7); FINISH_LANES]));
    Run {
        journal: journal(),
        lists: NodeLists::default(),
        calls,
    }
}

/// `class`'s table at the reference deployment's menu.
fn reference(class: Class) -> Table {
    table::table(class, &Menu::reference(class))
        .unwrap_or_else(|e| panic!("{}'s table: {e}", class.name()))
}

/// **A node's executor gets its input and its payload, in exactly its
/// class's windows** (`docs/spec/recursion.md` §2.4,
/// `docs/spec/orchestration.md` §1.1): `prove::io` hands the input's bytes
/// and the plan's advice, then zeros to `Class::advice_bytes`, so the region
/// the executor lays out, its length word first, is `k·h` words, `k`
/// `ADVICE_WINDOWS` shards; in that region word 0 is the payload's length,
/// slot `j`'s frame lies at `START_DATA + 16j`, `FINISH`'s data at the
/// image's pointer and each call's at its frame's. The class's payload
/// holds a call of the most lanes that fit and refuses one lane more.
#[test]
fn a_nodes_executor_gets_its_payload_in_exactly_its_windows() {
    let class = Class::N20;
    let t = table::table(class, &Menu::new(&[class], &[]))
        .unwrap_or_else(|e| panic!("N20's table: {e}"));
    let phases: Vec<(String, usize)> = vec![
        (names::BATCH_BEGIN.into(), 33 + 30),
        (names::shard_end(6), 33 + 95 + 16),
        (names::merge(true).into(), 33 + 95 + 46 + 36),
    ];
    let plan = lay(&t, synthetic(&phases)).expect("a plan");
    let input = leaf_input(&[ProgramIdentity([Fp::from_u64(7); 8])]);
    let io = prove::io(class, &input, &plan);
    assert_eq!(io.input, input.to_bytes(), "the node's input");
    assert_eq!(io.advice.len() as u64, class.advice_bytes());
    assert_eq!(&io.advice[..plan.advice.len()], &plan.advice[..]);
    assert!(
        io.advice[plan.advice.len()..].iter().all(|&b| b == 0),
        "zeros past the plan's payload"
    );
    let (k, h) = (class.windows(), WINDOW_HEIGHT);
    assert_eq!(
        trace::advice_region_words(&io.advice),
        u64::from(k) * u64::from(h)
    );
    assert_eq!(trace::advice_window_count(&io.advice, h), k, "k windows");

    // The region as the executor lays it out, word by word from
    // ADVICE_ORIGIN.
    let word = |addr: u32| trace::advice_word(&io.advice, u64::from((addr - ADVICE_ORIGIN) / 4));
    assert_eq!(word(ADVICE_ORIGIN) as usize, io.advice.len(), "word 0");
    for (j, f) in plan.frames.iter().enumerate() {
        for (w, &x) in f.words().iter().enumerate() {
            let at = START_DATA + FRAME_BYTES * j as u32 + 4 * w as u32;
            assert_eq!(word(at), x, "slot {}'s word {w}", j + 1);
        }
    }
    assert_eq!(word(finish_data(class)), 7, "FINISH's data");
    for j in 0..phases.len() {
        let frame = &plan.frames[2 * j];
        assert_eq!(word(frame.data), (1000 * j + 1) as u32, "call {j}'s data");
    }

    // The most lanes one call's data can have in the class's payload, and
    // one more.
    let fixed = FRAME_BYTES as usize * (class.slots() as usize - 2) + 8 * FINISH_LANES;
    let most = (class.advice_bytes() as usize - fixed) / 8;
    let call = |lanes: usize| synthetic(&[(names::BATCH_BEGIN.to_string(), lanes)]);
    let full = lay(&t, call(most)).expect("the most lanes the windows hold");
    assert_eq!(full.advice.len(), fixed + 8 * most);
    let io = prove::io(class, &input, &full);
    assert_eq!(trace::advice_window_count(&io.advice, h), k);
    assert_eq!(
        lay(&t, call(most + 1)).map(|_| ()),
        Err(PlanError::Capacity {
            what: "advice bytes",
            needs: (fixed + 8 * (most + 1)) as u64,
            has: class.advice_bytes(),
        })
    );
}

// ---------------------------------------------------------------------------
// A leaf proved: what holds it
// ---------------------------------------------------------------------------

/// **A leaf over one block, held** (`docs/spec/orchestration.md` §2.1,
/// `docs/spec/proof.md` §10.4, `docs/spec/recursion.md` §1): `leaf`, proved
/// by `prove_leaf` in `node` admitting `admitted` over `block` under `vk`
/// whole, which `verify_block` accepts at layer 0:
///
/// - its statement is the node's: its input the leaf's `NodeInput`, its
///   output the journal, its counts the class's profile, one batch under
///   the class's node shape, every position marked;
/// - its block verifies at layer 1 and at no other;
/// - its journal: layer 1, the input's `fam`, one claim, the block's
///   `(identity, io)`, its chain, no segment; its setup claim holds over the
///   base key's setup, which is the node's;
/// - and it is a final proof (`verify_final`) of that claim.
fn holds_the_leaf(
    node: &NodeSetup,
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
    leaf: &NodeProof,
) {
    let class = node.class();
    let base = block.statement();
    let public = leaf.public();
    let input = leaf_input(admitted);
    assert_eq!(public.input, input.to_bytes(), "the leaf's input");
    assert_eq!(public.output, leaf.journal.to_bytes(), "the leaf's journal");
    assert_eq!(
        Profile::of(&node.vk().config, &public.shard_counts),
        class.profile(),
        "{}'s statement",
        class.name()
    );
    assert_eq!(leaf.block.openings.len(), 1, "one batch");
    let opened = leaf.block.openings[0]
        .shape
        .as_ref()
        .expect("under its node shape");
    assert_eq!(opened.kinds, node.shape, "𝔫({})", class.name());
    assert!(opened.mask.iter().all(|&m| m), "every position marked");

    let own = leaf
        .verify(node.vk())
        .unwrap_or_else(|e| panic!("the leaf verifies at layer 1: {e}"));
    assert_eq!(own.len(), 1, "its one batch's setup claim");
    for layer in [0, 2] {
        assert!(
            verifier::verify_block(node.vk(), &leaf.block, public, layer).is_err(),
            "the leaf at layer {layer}"
        );
    }

    let claim = BlockClaim {
        identity: vk.identity,
        io: transcript::io_digest(&base.input, &base.output),
    };
    let j = &leaf.journal;
    assert_eq!((j.layer, j.fam), (1, input.fam()));
    assert_eq!(leaf.lists.claims, [claim], "the block's claim");
    assert!(leaf.lists.segments.is_empty(), "no open segment");
    assert_eq!((j.nblocks, j.blocks), (1, blocks_chain(&[claim])));
    assert_eq!((j.nsegs, j.segs), (0, ZERO_DIGEST));
    check_setup_claim(vk, &j.setup).expect("the leaf's setup claim, over the base key");
    check_setup_claim(node.vk(), &j.setup).expect("and over the node's: one setup prefix");

    let claims = verifier::verify_final(admitted, node.vk(), &leaf.block, public, &[claim])
        .unwrap_or_else(|e| panic!("the leaf is a final proof: {e}"));
    assert_eq!(claims, [claim]);
}

/// What proving `leaf` took, for the measurement (D11).
fn report(what: &str, leaf: &NodeProof, wall: f64) {
    let r = &leaf.report;
    println!(
        "{what}: {wall:.1} s; {} cycles, {} shards, pass 1 {:.1} s, pass 2 {:.1} s, openings \
         {:.1} s, {} held bytes; RX rows {:?}",
        r.cycles,
        r.shards,
        r.pass1_ns as f64 / 1e9,
        r.pass2_ns as f64 / 1e9,
        r.open_ns as f64 / 1e9,
        r.held_bytes,
        leaf.rows
    );
}

/// `guests/public-io`'s advice, as `tests/node.rs` proves it.
fn public_io_advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **`guests/public-io`'s leaf proves and verifies** (`docs/spec/
/// orchestration.md` §2.1): the block, its statement's own profile its one
/// shape (every family of its config, `Profile::of`), one batch; its leaf in
/// `N20` with that profile on its menu, proved and verified at layer 1 by
/// `prove_leaf`, admitting `N20`'s identity, held as `holds_the_leaf` holds
/// it. A smaller check than the reference block's, and one that needs no
/// archive.
#[test]
#[ignore = "proves guests/public-io's block (a 2^20 statement), sets up N20's image and proves an N20 node, an N20 node is about 0.7 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn a_public_io_blocks_leaf_proves_and_verifies() {
    let setup = common::public_io_setup();
    let io = common::public_io_io(&public_io_advice());
    let archive = common::archive_of(&setup.program, &io);
    let counts = prover::statement_inputs(&setup, &archive)
        .expect("the statement")
        .shard_counts;
    let profile = Profile::of(&setup.vk.config, &counts);
    let shape = profile.shape().expect("the registry's circuits");
    let block = common::streamed_cut(
        &setup,
        &io,
        BatchCut::for_leaf(vec![shape], BatchCut::DEFAULT),
    );
    let vk = &setup.vk;
    verifier::verify_block(vk, &block, block.statement(), 0).expect("the block verifies");

    let menu = Menu::new(&[Class::N20], &[profile]);
    let t = table::table(Class::N20, &menu).unwrap_or_else(|e| panic!("N20's table: {e}"));
    let node = NodeSetup::new(t).unwrap_or_else(|e| panic!("N20's image: {e}"));
    let admitted = vec![node.identity()];
    let items = [Item::Block { vk, block: &block }];
    let started = Instant::now();
    let leaf = prove_leaf(&node, &admitted, &items, common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the leaf: {e}"));
    report("public-io's leaf", &leaf, started.elapsed().as_secs_f64());
    holds_the_leaf(&node, &admitted, vk, &block, &leaf);
}

// ---------------------------------------------------------------------------
// The reference block
// ---------------------------------------------------------------------------

/// The reference heights, the measured run's (`h20`): every family at
/// `2^16`, the cycle-owning ones at `2^20` and `ADD_SUB_LUI_AUIPC` at its
/// default, `2^22`; derivation pins the public windows at `2^12`.
fn reference_params() -> ProgramParams {
    let mut heights = [1u32 << 16; family::COUNT as usize];
    for (f, h) in heights.iter_mut().enumerate() {
        if family::CYCLE_OWNING[f] {
            *h = 1 << 20;
        }
    }
    let add = family::ADD_SUB_LUI_AUIPC as usize;
    heights[add] = family::DEFAULT_HEIGHTS[add];
    ProgramParams {
        heights,
        ..ProgramParams::defaults()
    }
}

/// `guests/<name>` built at the release profile, as the measured run built
/// it (`cd guests/amazon && cargo build --release`): `test_support`'s
/// command, `--release`, into `target/guests`, the environment's flags
/// cleared. `test_support::guest_elf` builds the dev profile, another
/// statement.
fn release_elf(name: &str) -> Vec<u8> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let target = root.join("target/guests");
    let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    command
        .current_dir(root.join("guests").join(name))
        .args([
            "build",
            "--release",
            "--target",
            "riscv64imac-unknown-none-elf",
        ])
        .env("CARGO_TARGET_DIR", &target);
    for key in [
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_BUILD_RUSTFLAGS",
        "CARGO_BUILD_TARGET",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
    ] {
        command.env_remove(key);
    }
    let out = command
        .output()
        .unwrap_or_else(|e| panic!("running cargo for guests/{name}: {e}"));
    assert!(
        out.status.success(),
        "guests/{name} does not build at release:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let path = target
        .join("riscv64imac-unknown-none-elf/release")
        .join(name);
    std::fs::read(&path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
}

/// The measured run's input and advice, and the journal it committed:
/// `amazon.input`, `amazon.advice` and `amazon.journal` in the directory
/// `APOGEE_REFERENCE_RUN` names (the run's `raw/`, or the batch the
/// `bizbench` driver wrote).
fn reference_run() -> (GuestIo, Vec<u8>) {
    let dir = std::env::var("APOGEE_REFERENCE_RUN")
        .expect("APOGEE_REFERENCE_RUN names the reference run's directory");
    let read = |what: &str| {
        let path = Path::new(&dir).join(format!("amazon.{what}"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    (
        GuestIo {
            input: read("input"),
            advice: read("advice"),
        },
        read("journal"),
    )
}

/// `APOGEE_REFERENCE_LEAF`, `<directory>/<stem>`: where the reference block
/// proved for recursion is archived (`verifier::proof_archive`).
fn reference_leaf_path() -> (PathBuf, String) {
    let path = std::env::var("APOGEE_REFERENCE_LEAF")
        .expect("APOGEE_REFERENCE_LEAF names the reference block's archive, <directory>/<stem>");
    let path = Path::new(&path);
    let dir = path
        .parent()
        .expect("APOGEE_REFERENCE_LEAF is <directory>/<stem>");
    let stem = path
        .file_name()
        .and_then(|s| s.to_str())
        .expect("APOGEE_REFERENCE_LEAF is <directory>/<stem>");
    (dir.to_path_buf(), stem.to_string())
}

/// The reference profile's counts, one a family of `config`, 0 for a
/// family it does not name.
fn reference_counts(config: &verifier_core::VmConfig) -> Vec<u32> {
    let profile = Profile::reference();
    config
        .families
        .iter()
        .map(|&(f, _)| {
            profile
                .families
                .iter()
                .find(|p| p.0 == f)
                .map_or(0, |p| p.2)
        })
        .collect()
}

/// **The reference block, proved for recursion and archived**
/// (`docs/spec/orchestration.md` §1.2, §4): `guests/amazon` at release over
/// the measured run's input and advice, at its heights, under
/// `BatchCut::for_leaf([the reference shape], machine)`, `machine` this
/// machine's cut of a statement of the reference counts: one batch under the
/// reference shape; its journal the measured run's; `verify_block` accepts
/// it at layer 0; and its key and block are written to
/// `APOGEE_REFERENCE_LEAF`, which `the_reference_blocks_leaf_proves_and_
/// verifies` here and `tests/cost.rs`'s reference leaf read. Its statement's
/// profile is printed beside the reference profile: a statement with fewer
/// shards is the same batch, padded.
///
/// A machine whose budget is below the reference shape's root class refuses
/// it, `ProverError::Menu` (P1's note): run it where the budget holds `2^30`.
#[test]
#[ignore = "proves the reference block, guests/amazon's measured run: 5.4 million cycles, 43 shards, about 40 GiB at 8 in flight, about a minute on the dev server, --test-threads=1; needs APOGEE_REFERENCE_RUN and APOGEE_REFERENCE_LEAF"]
fn the_reference_block_proved_for_recursion_is_archived() {
    let (io, journal) = reference_run();
    let (dir, stem) = reference_leaf_path();
    let setup = host::setup(&release_elf("amazon"), &reference_params())
        .unwrap_or_else(|e| panic!("guests/amazon: {e}"));
    let shape = Profile::reference().shape().expect("the reference shape");
    let machine = setup
        .machine_cut(&reference_counts(&setup.vk.config), common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the machine's cut: {e:?}"));
    let cut = BatchCut::for_leaf(vec![shape.clone()], machine);
    let started = Instant::now();
    let (block, report) =
        prover::prove_block_streaming_batched(&setup, &io, common::IN_FLIGHT, cut, 0)
            .unwrap_or_else(|e| panic!("the reference block under its shape: {e:?}"));
    let wall = started.elapsed().as_secs_f64();
    let public = block.statement();
    assert_eq!(public.output, journal, "the measured run's journal");

    let found = Profile::of(&setup.vk.config, &public.shard_counts);
    let sorted = |p: &Profile| {
        let mut f = p.families.clone();
        f.sort_unstable();
        f
    };
    if sorted(&found) != sorted(&Profile::reference()) {
        println!(
            "the reference block's statement is not the reference profile: {:?}",
            found.families
        );
    }
    assert_eq!(block.openings.len(), 1, "one batch");
    let opened = block.openings[0].shape.as_ref().expect("under a shape");
    assert_eq!(opened.kinds, shape, "the reference shape");
    verifier::verify_block(&setup.vk, &block, public, 0).expect("the reference block verifies");

    let paths = verifier::proof_archive::write_proof(&dir, &stem, &setup.vk, &block)
        .unwrap_or_else(|e| panic!("writing the archive: {e}"));
    println!(
        "the reference block: {wall:.1} s, {} cycles, {} shards, {} of {} positions marked, \
         pass 1 {:.1} s, pass 2 {:.1} s, openings {:.1} s; archived at {}",
        report.cycles,
        report.shards,
        opened.mask.iter().filter(|&&m| m).count(),
        opened.kinds.len(),
        report.pass1_ns as f64 / 1e9,
        report.pass2_ns as f64 / 1e9,
        report.open_ns as f64 / 1e9,
        paths.block.display()
    );
}

/// The reference block proved for recursion, and its key: the archive
/// `APOGEE_REFERENCE_LEAF` names.
fn reference_block() -> (VerifyingKey, BlockProof) {
    let (dir, stem) = reference_leaf_path();
    let (vk, _, public, block) =
        verifier::proof_archive::read_proof(&dir, &stem).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(&public, block.statement(), "the archive's statement");
    (vk, block)
}

/// **The reference block's leaf proves and verifies**: stage D's check
/// (the recursion design's §10, `docs/spec/orchestration.md` §2.1). The
/// reference block, one batch under the reference shape, `verify_block`'s
/// at layer 0; a leaf over it whole in `N20` at the reference deployment's
/// menu, admitting `N20`'s identity: planned (the native run accepts it, as
/// `verify_block` does: §6.6's check 1), proved at layer 1 under
/// `BatchCut::for_node(𝔫(N20))`, its journal the native run's (check 2's
/// value for value, at the journal), verified at layer 1 by `prove_leaf`;
/// held as `holds_the_leaf` holds it: its claim the block's `(identity,
/// io)`, its setup claim holding, a final proof of that claim.
#[test]
#[ignore = "needs APOGEE_REFERENCE_LEAF, the archive the_reference_block_proved_for_recursion_is_archived writes; sets up N20's image and proves an N20 node, an N20 node is about 0.7 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
fn the_reference_blocks_leaf_proves_and_verifies() {
    let (vk, block) = reference_block();
    let shape = Profile::reference().shape().expect("the reference shape");
    assert_eq!(block.openings.len(), 1, "one batch");
    assert_eq!(
        block.openings[0].shape.as_ref().map(|s| &s.kinds),
        Some(&shape),
        "under the reference shape"
    );
    verifier::verify_block(&vk, &block, block.statement(), 0)
        .expect("the reference block verifies");

    let started = Instant::now();
    let node = NodeSetup::new(reference(Class::N20)).unwrap_or_else(|e| panic!("N20's image: {e}"));
    println!(
        "N20's image set up in {:.1} s: {} programs",
        started.elapsed().as_secs_f64(),
        node.table.entries.len()
    );
    let admitted = vec![node.identity()];
    let items = [Item::Block {
        vk: &vk,
        block: &block,
    }];
    let started = Instant::now();
    let leaf = prove_leaf(&node, &admitted, &items, common::IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the reference leaf: {e}"));
    report("the reference leaf", &leaf, started.elapsed().as_secs_f64());
    holds_the_leaf(&node, &admitted, &vk, &block, &leaf);
}
