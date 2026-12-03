//! A node proved (`docs/spec/orchestration.md` §1.1, §2.1,
//! `docs/spec/recursion.md` §2.4): what the host hands a node's executor,
//! its input and its plan's payload padded to the class's `k` windows,
//! held to the executor's layout; and, `#[ignore]`d for the dev server, a
//! leaf proved and verified at layer 1 (`recursion::prove_leaf`), its
//! journal read back, over `guests/public-io`'s block.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::time::Instant;

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2};
use pcs_verify::SetupClaim;
use prover::BatchCut;
use recursion::class::{Class, Menu, WINDOW_HEIGHT};
use recursion::image::{finish_data, FRAME_BYTES, START_DATA};
use recursion::native::{Call, Item, Run};
use recursion::plan::{lay, PlanError};
use recursion::programs::frame::Record;
use recursion::table::{self, names};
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
/// it.
#[test]
#[ignore = "proves guests/public-io's block (a 2^20 statement), sets up N20's image and proves an N20 node, an N20 node is about 1.5 billion cells (orchestration.md §1.4): the dev server, --test-threads=1"]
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
