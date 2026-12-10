//! One sealed batch's final proof (`recursion::prove_final`,
//! `docs/spec/proof.md` §10.4): `#[ignore]`d for the dev server. A block of
//! `guests/addsub`, set up at the standard heights, proved step by step to one
//! final proof, which `prove_final` holds to `verify_final` under the leaf's
//! and the join's identities before it answers; its claim is the guest's.

use emulator::GuestIo;

#[test]
#[ignore = "sets up N22's leaf and join and proves a block, its leaves and its joins: the dev server, --release --test-threads=1"]
fn one_block_proves_to_a_final_proof() {
    let setup = host::setup(&test_support::guest_elf("addsub"))
        .unwrap_or_else(|e| panic!("addsub at the standard heights: {e}"));
    let io = GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    let proof =
        recursion::prove_final(&setup, &io).unwrap_or_else(|e| panic!("the final proof: {e}"));
    assert_eq!(proof.claim.identity, setup.vk.identity, "the guest's claim");
}
