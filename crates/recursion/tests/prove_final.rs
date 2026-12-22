//! One sealed batch's final proof (`recursion::prove_final`,
//! `docs/spec/proof.md` §10.4): `#[ignore]`d for the dev server. A block of
//! `guests/addsub`, set up at the standard heights, proved step by step to one
//! final proof, which `prove_final` holds to `verify_final` under the leaf's
//! and the join's identities before it answers; its claim is the guest's.
//! And the same block's final proof at two counts of shards in flight, in
//! one process, the second over the setups the first built: the same bytes.

use emulator::GuestIo;
use prover::ProverSetup;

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
