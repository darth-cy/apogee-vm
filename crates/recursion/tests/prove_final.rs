//! One sealed batch's final proof (`recursion::prove_final`,
//! `docs/spec/proof.md` §10.4): `#[ignore]`d for the dev server. A block of
//! `guests/addsub`, set up at the standard heights, proved step by step to one
//! final proof, which `prove_final` holds to `verify_final` under the leaf's
//! and the join's identities before it answers; its claim is the guest's.
//! And the same block's final proof at two counts of shards in flight, in
//! one process, the second over the setups the first built: the same bytes.
//! And a block of **more than `K` shards**, `guests/fib` at
//! `common::WIDE_FIB_STEPS` steps: two opening batches, so two leaves,
//! which one join merges and closes into one final proof. Then the same
//! statement proved again and taken step by step, as `prove_final` takes
//! it: a leaf proved from a boundary state moved at the cut is a valid
//! leaf, and the join's merge program refuses it as not linking, where the
//! honest leaves' join plans and closes the block.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::{family, K};
use emulator::GuestIo;
use field::Fp;
use prover::ProverSetup;
use recursion::classes::standard_pairs;
use recursion::fixed::{FixedTree, Proof};
use recursion::node::run::{Child, Closing, Item, LeafBatch, Refusal};
use recursion::node::take;
use recursion::table::{names, Leaf};
use recursion::{NodeProof, NodeSetup, Plan, PlanError};
use verifier_core::node::closing;
use verifier_core::{
    claims_chain, fam_digest, global_commit_bounded, runs_of, BlockClaim, ClosingInputs, NodeInput,
    NodeJournal, Segment, ZERO_DIGEST,
};

/// `guests/addsub` at the standard heights, and its empty input and advice.
fn addsub() -> (ProverSetup, GuestIo) {
    let setup = host::setup(&test_support::guest_elf("addsub"))
        .unwrap_or_else(|e| panic!("addsub at the standard heights: {e}"));
    let io = GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    (setup, io)
}

#[test]
#[ignore = "sets up N22's leaf and join and proves a block, its leaves and its joins: the dev server, --release --test-threads=1"]
fn one_block_proves_to_a_final_proof() {
    let (setup, io) = addsub();
    let proof = recursion::prove_final(&setup, &io, prover::DEFAULT_MAX_IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the final proof: {e}"));
    assert_eq!(proof.claim.identity, setup.vk.identity, "the guest's claim");
}

/// **The final proof does not depend on the shards in flight, nor on the
/// setups being kept** (`docs/spec/orchestration.md` §6): the block's final
/// proof at the default 8 shards in flight, then at 2, fewer than a node's
/// shards, so that the block, each leaf and each join are proved on another
/// schedule, over the leaf's and the join's setups the first call built and
/// the process kept. The two are the same bytes: the top's key and block and
/// the block's claim.
#[test]
#[ignore = "proves a block's final proof twice, the second at 2 shards in flight: the dev server, --release --test-threads=1"]
fn the_final_proof_does_not_depend_on_max_in_flight() {
    let (setup, io) = addsub();
    let [eight, two] = [prover::DEFAULT_MAX_IN_FLIGHT, 2].map(|in_flight| {
        recursion::prove_final(&setup, &io, in_flight)
            .unwrap_or_else(|e| panic!("the final proof at {in_flight} in flight: {e}"))
    });
    assert!(eight.vk == two.vk, "the top's key");
    assert!(
        eight.block.to_bytes() == two.block.to_bytes(),
        "the top's block at 2 shards in flight is not the one at 8"
    );
    assert_eq!(eight.claim, two.claim, "the block's claim");
}

/// **A block of more than `K` shards proves to one final proof**
/// (`docs/spec/proof.md` §10.4, `docs/spec/orchestration.md` §3.1).
/// `guests/fib` at `common::WIDE_FIB_STEPS` steps, set up at the standard
/// heights, is checked first by `host::check`: a statement of more than `K`
/// shards, so two opening batches. The fixed tree over that many leaves is
/// one join over both, closing the block; those assertions are on
/// `FixedTree` over the check's count, not on the tree `prove_final` builds,
/// which it does not expose. `prove_final` then proves the block, a leaf a
/// batch and the joins of that tree. That the final proof joins two leaves
/// follows from the count: a leaf verifies at most `K` shards, and the
/// join's closing must cover all `n` positions. The two leaves' segments
/// and the join's merge of them are observed directly in
/// `a_leaf_from_a_moved_boundary_state_is_refused_by_the_join` below.
///
/// What this test holds of the proof itself: the top admits the leaf and
/// the join, the list `recursion::prove::fam` names, and is a join at the
/// fixed tree's top layer; its journal holds one block claim and no open
/// segment. It verifies under `verify_final`, and its claim is the guest's:
/// the program's identity and the digest of its input and the journal the
/// check ran to, `f_n` modulo `2^32`.
#[test]
#[ignore = "checks and proves guests/fib's block at 500,000 steps, 45 shards in two batches, two leaves and their join: the dev server, est. 60-80 GiB and 12-20 min, --release --test-threads=1"]
fn a_block_of_more_than_k_shards_proves_to_a_final_proof() {
    let setup = host::setup(&common::fixture("fib"))
        .unwrap_or_else(|e| panic!("fib at the standard heights: {e}"));
    let io = common::fib_io(common::WIDE_FIB_STEPS);
    let check = host::check(&setup, &io, prover::DEFAULT_MAX_IN_FLIGHT, u64::MAX)
        .unwrap_or_else(|e| panic!("the execution checks: {e}"));
    assert_eq!(
        check.journal,
        common::fib_journal(common::WIDE_FIB_STEPS),
        "the journal is f_n modulo 2^32"
    );
    let n = u32::try_from(check.shards).expect("fewer than 2^32 shards");
    let leaves = runs_of(n, K).len() as u64;
    println!("{} cycles, {n} shards, {leaves} leaves", check.cycles);
    assert!(n > K, "a statement of more than K shards, not {n}");
    assert!(
        leaves >= 2,
        "more than one opening batch, so more than one leaf"
    );

    // The fixed tree over that many leaves, as `prove_final` forms it: its
    // top covers every leaf and closes the block, and here its children are
    // the leaves themselves.
    let tree = FixedTree::new(&[leaves]).expect("a tree over the block's leaves");
    let top = tree.joins().last().expect("a tree's top is its last join");
    assert_eq!(top.covers, [0, leaves], "the top covers every leaf");
    assert_eq!(top.closes, [0], "the top closes the block");
    assert_eq!(
        top.children,
        (0..leaves).map(Proof::Leaf).collect::<Vec<_>>(),
        "one join over the leaves"
    );

    let proof = recursion::prove_final(&setup, &io, prover::DEFAULT_MAX_IN_FLIGHT)
        .unwrap_or_else(|e| panic!("the final proof: {e}"));
    let claim = BlockClaim {
        identity: setup.vk.identity,
        io: transcript::io_digest(&io.input, &check.journal),
    };
    assert_eq!(proof.claim, claim, "the guest's claim");

    // The top: a join at the tree's top layer, admitting the code's leaf and
    // join, one block claim under it and no segment open.
    let public = proof.block.statement();
    let input = NodeInput::from_bytes(&public.input).expect("the top's public input");
    let journal = NodeJournal::from_bytes(&public.output).expect("the top's journal");
    assert_eq!(
        input.fam(),
        recursion::prove::fam().expect("the node setups"),
        "the leaf and the join, the list the code admits"
    );
    assert_eq!(
        input.admitted.last(),
        Some(&proof.vk.identity),
        "the top is a join"
    );
    assert_eq!(
        (input.layer, journal.layer, journal.nblocks, journal.nsegs),
        (top.layer, top.layer, 1, 0),
        "the top join's layer, one block claim, no open segment"
    );
    assert_eq!(
        verifier::verify_final(
            &input.admitted,
            &proof.vk,
            &proof.block,
            public,
            &proof.claim
        ),
        Ok(())
    );
}

/// The join's table over the standard pairs (`docs/spec/recursion.md` §6.4),
/// as `recursion::prove_final` builds it: the batch programs over the node
/// statement at its shard count, then the closing programs over the
/// standard pairs, with a header at every family count from the five window
/// families to every pair, and for the node config.
fn join_table(pairs: &[(u32, u32)]) -> recursion::Table {
    use recursion::class;
    use recursion::programs::frame::{BASE, NODE};
    let node_k = class::shape().expect("the node shape").len();
    let nodes =
        Leaf::new(&class::config(), node_k).unwrap_or_else(|e| panic!("the node leaf: {e}"));
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class::config().len()));
    recursion::table::join_table(&nodes, pairs, &configs)
        .unwrap_or_else(|e| panic!("the join's table: {e}"))
}

/// A leaf's proof as a join's child (`docs/spec/recursion.md` §4.4), as
/// `recursion::prove_final` hands it over: its block as one batch under the
/// leaf's key at layer 1, with its closing inputs, its input, its journal
/// and its open segments.
fn child<'a>(leaf: &'a NodeSetup, proof: &'a NodeProof) -> Item<'a> {
    let public = proof.public();
    Item::Child(Child {
        batch: LeafBatch::of_node(leaf.vk(), &proof.block, 1)
            .unwrap_or_else(|e| panic!("a leaf's batch: {e}")),
        closing: ClosingInputs::of(public),
        input: NodeInput::from_bytes(&public.input)
            .unwrap_or_else(|e| panic!("a leaf's input: {e}")),
        journal: proof.journal.clone(),
        segments: proof.lists.segments.clone(),
    })
}

/// A leaf's one segment: a leaf over one batch closes no block and lists
/// the batch's segment, open.
fn segment_of(proof: &NodeProof, what: &str) -> Segment {
    assert_eq!(
        (proof.journal.nblocks, proof.journal.nsegs),
        (0, 1),
        "{what}: no block claim and one open segment"
    );
    match proof.lists.segments.as_slice() {
        [segment] => segment.clone(),
        segments => panic!("{what}: {} segments listed, not one", segments.len()),
    }
}

/// A join's plan refused by its merge program as not linking: a call of
/// `TAKE_SEGMENTS(Next)`, the program that extends the held segment with
/// the next child's, refused with `closing::LINK`. A program's refusal is
/// `Refusal::Call`; a `Refusal::Plan` would be the native merge the run
/// checks after it, which no proof carries.
fn refused_at_the_link(planned: Result<Plan, PlanError>, what: &str) {
    match planned.map(|_| ()) {
        Err(PlanError::Refused(Refusal::Call(fail))) => {
            assert_eq!(fail.class, closing::LINK, "{what}: {fail}");
            assert_eq!(
                fail.program,
                names::take_segments(take::Into::Next),
                "{what}: {fail}"
            );
        }
        other => panic!("{what}: the join's merge program does not refuse it: {other:?}"),
    }
}

/// **A leaf proved from a boundary state moved at the cut is refused by the
/// join** (`docs/spec/proof.md` §10.1–§10.2, `docs/spec/recursion.md` §4.4).
/// The statement of `a_block_of_more_than_k_shards_proves_to_a_final_proof`,
/// `guests/fib` at `common::WIDE_FIB_STEPS` steps at the standard heights,
/// 45 shards in two batches, proved and taken step by step as `prove_final`
/// takes it: the leaf's and the join's setups, built as it builds them,
/// admit the list `recursion::prove::fam` names, and the fixed tree over the
/// leaves is one join over all of them, closing the block.
///
/// A leaf a batch, honest, from the batch as the prover handed it over:
/// each lists its batch's one segment, from the boundary state at the
/// batch's first position to the next batch's, or the statement's end. The
/// join over them plans: it merges the segments at the cut and closes the
/// block, its journal one block claim, the guest's, and no open segment.
///
/// Batch `j`, which holds the statement's first `ZERO_WINDOWS` position, is
/// then handed to a leaf with its boundary state moved, in either of two
/// ways: the cursor's last zero-window id one higher and resealed, which
/// the batch's own first zero window overwrites, or a lane of the global
/// sponge. Either way the leaf proves and verifies, and lists the honest
/// segment but for the start state it walked from. In the join, in place of
/// the honest leaf `j`, it is refused where the segments meet: the join's
/// merge program `TAKE_SEGMENTS(Next)` refuses it as `closing::LINK`. No
/// join is proved: the plan runs the join's programs natively and refuses
/// before any proof would be made.
#[test]
#[ignore = "proves guests/fib's block at 500,000 steps, 45 shards in two batches, and four leaves, two from a moved boundary state, then plans three joins without proving them: the dev server, est. 55-80 GiB and 12-25 min, --release --test-threads=1"]
fn a_leaf_from_a_moved_boundary_state_is_refused_by_the_join() {
    let setup = common::standard_fib_setup();
    let vk = &setup.vk;
    let (block, handed, _) =
        common::streamed_with_handoffs(&setup, &common::fib_io(common::WIDE_FIB_STEPS));
    let public = block.statement();
    let n = u32::try_from(block.shards.len()).expect("fewer than 2^32 shards");
    let runs = runs_of(n, K);
    println!("{n} shards, opening batches {runs:?}");
    assert!(n > K, "a statement of more than K shards, not {n}");
    assert!(runs.len() >= 2, "more than one opening batch: {runs:?}");
    assert_eq!(handed.len(), runs.len(), "one handover a batch");

    // The fixed tree over the leaves: one join over every leaf, which
    // closes the block.
    let leaves = runs.len() as u64;
    let tree = FixedTree::new(&[leaves]).expect("a tree over the block's leaves");
    let [top] = tree.joins() else {
        panic!("one join over {leaves} leaves, not {:?}", tree.joins());
    };
    assert_eq!(
        (top.children.clone(), top.closes.clone()),
        ((0..leaves).map(Proof::Leaf).collect::<Vec<_>>(), vec![0]),
        "one join over the leaves, closing the block"
    );

    // The leaf's and the join's setups, as `prove_final` builds them: they
    // admit the list it admits.
    let pairs = standard_pairs();
    let leaf_table = Leaf::new(&pairs, K as usize)
        .and_then(|leaf| recursion::table::table(&leaf))
        .unwrap_or_else(|e| panic!("the leaf's table: {e}"));
    let leaf = NodeSetup::new(leaf_table).unwrap_or_else(|e| panic!("the leaf's setup: {e}"));
    let join =
        NodeSetup::new(join_table(&pairs)).unwrap_or_else(|e| panic!("the join's setup: {e}"));
    let admitted = [leaf.identity(), join.identity()];
    assert_eq!(
        fam_digest(&admitted),
        recursion::prove::fam().expect("the node setups"),
        "the leaf and the join prove_final admits"
    );
    let prove = |batch: LeafBatch, what: &str| -> NodeProof {
        recursion::prove_leaf(&leaf, &admitted, &[Item::Batch(batch)], common::IN_FLIGHT)
            .unwrap_or_else(|e| panic!("{what}: {e}"))
    };
    let closings = [Closing {
        vk,
        inputs: ClosingInputs::of(public),
        h_before: ZERO_DIGEST,
    }];
    let input = NodeInput {
        layer: top.layer,
        admitted: admitted.to_vec(),
    };
    let plan = |items: &[Item]| recursion::plan::plan_join(&join.table, &input, items, &closings);

    // A leaf a batch, honest: each lists its batch's segment, from the
    // boundary state at its first position to the next one.
    let (_, bounds) = global_commit_bounded(vk, public, 0, K);
    let honest: Vec<NodeProof> = (handed.iter().enumerate())
        .map(|(j, ready)| prove(LeafBatch::of_handoff(vk, ready), &format!("leaf {j}")))
        .collect();
    let segments: Vec<Segment> = (honest.iter().enumerate())
        .map(|(j, proof)| segment_of(proof, &format!("leaf {j}")))
        .collect();
    for (j, seg) in segments.iter().enumerate() {
        let (a, b) = (
            &bounds.starts[j],
            bounds.starts.get(j + 1).unwrap_or(&bounds.end),
        );
        assert_eq!(
            (seg.a, seg.b),
            (runs[j][0], runs[j][1]),
            "leaf {j}'s segment is its batch's range"
        );
        assert_eq!(
            (seg.g_a, seg.w_a, seg.g_b, seg.w_b),
            (a.global, a.seal, b.global, b.seal),
            "leaf {j}'s segment runs from its batch's boundary state to the next"
        );
    }

    // The honest leaves' join plans: it merges their segments at the cut
    // and closes the block, the guest's claim, no segment left open.
    let items: Vec<Item> = honest.iter().map(|p| child(&leaf, p)).collect();
    let joined = plan(&items).unwrap_or_else(|e| panic!("the honest leaves' join: {e:?}"));
    let journal = joined
        .run
        .journal
        .as_ref()
        .expect("a join writes its journal");
    let claim = BlockClaim {
        identity: vk.identity,
        io: transcript::io_digest(&public.input, &public.output),
    };
    assert_eq!(
        (journal.layer, journal.fam, journal.nblocks, journal.nsegs),
        (top.layer, input.fam(), 1, 0),
        "the join closes the block and leaves no segment open"
    );
    assert_eq!(
        (journal.h_start, journal.h_end),
        (
            ZERO_DIGEST,
            claims_chain(ZERO_DIGEST, &[claim])
                .expect("one claim")
                .end()
        ),
        "the join's one claim is the guest's"
    );
    assert!(joined.run.lists.segments.is_empty(), "no segment open");
    drop(joined);

    // Batch j, which holds the first zero window, and its honest segment.
    let first_zero = (public.order.iter())
        .position(|&f| f == family::ZERO_WINDOWS)
        .expect("the guest's stack is a zero window");
    let j = first_zero / K as usize;
    assert!(
        j >= 1,
        "the first zero window, at position {first_zero}, is past the first batch"
    );
    let want = &segments[j];

    // The cursor's last zero-window id moved one higher and resealed, still
    // below the batch's first zero window: the leaf proves, and lists the
    // honest segment but for its start seal, which the join's merge refuses.
    let mut batch = LeafBatch::of_handoff(vk, &handed[j]);
    assert_eq!(
        batch.start.cursor.last_zero, 0,
        "no zero window before batch {j}"
    );
    batch.start.cursor.last_zero += 1;
    batch.start.seal = batch.start.cursor.seal();
    assert!(
        batch.start.cursor.last_zero < public.windows[0],
        "the moved id is below the first zero window, {}",
        public.windows[0]
    );
    let seal = batch.start.seal;
    assert_ne!(seal, want.w_a, "the zero-window id moved: another seal");
    let moved = prove(batch, "a leaf from a moved zero-window id");
    let seg = segment_of(&moved, "a leaf from a moved zero-window id");
    assert_eq!(seg.w_a, seal, "the leaf lists the seal it walked from");
    assert_eq!(
        Segment {
            w_a: want.w_a,
            ..seg.clone()
        },
        *want,
        "the zero-window id moved: the honest segment but for its start seal"
    );
    let mut items: Vec<Item> = honest.iter().map(|p| child(&leaf, p)).collect();
    items[j] = child(&leaf, &moved);
    refused_at_the_link(plan(&items), "the zero-window id moved");
    drop(items);
    drop(moved);

    // A lane of the global sponge moved: the leaf proves, and lists the
    // honest segment but for its global states, which the join's merge
    // refuses.
    let mut batch = LeafBatch::of_handoff(vk, &handed[j]);
    batch.start.global.lanes[0] += Fp::ONE;
    let global = batch.start.global;
    assert_ne!(global, want.g_a, "the global sponge moved");
    let moved = prove(batch, "a leaf from a moved global sponge");
    let seg = segment_of(&moved, "a leaf from a moved global sponge");
    assert_eq!(
        seg.g_a, global,
        "the leaf lists the global state it walked from"
    );
    assert_eq!(
        Segment {
            g_a: want.g_a,
            g_b: want.g_b,
            ..seg.clone()
        },
        *want,
        "the global sponge moved: the honest segment but for its global states"
    );
    let mut items: Vec<Item> = honest.iter().map(|p| child(&leaf, p)).collect();
    items[j] = child(&leaf, &moved);
    refused_at_the_link(plan(&items), "the global sponge moved");
}
