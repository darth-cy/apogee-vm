//! W's proof (`recursion::prove_wrap`, `docs/spec/proof.md` §10.5):
//! `#[ignore]`d for the dev server. A block of `guests/addsub` proved to its
//! final proof, then wrapped: W's block at layer 256, which
//! `verifier::verify_wrap` accepts under W's key, its record the claim's;
//! another statement, or the key without its prefix group, refused.

use emulator::GuestIo;

#[test]
#[ignore = "proves a final proof, sets up W and proves W: the dev server, --release --test-threads=1"]
fn a_final_proof_wraps() {
    let setup = host::setup(&test_support::guest_elf("addsub"))
        .unwrap_or_else(|e| panic!("addsub at the standard heights: {e}"));
    let io = GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    };
    let journal = emulator::run(&setup.program.image, &io)
        .expect("addsub runs")
        .io
        .output;
    let top =
        recursion::prove_final(&setup, &io).unwrap_or_else(|e| panic!("the final proof: {e}"));
    let w = recursion::wrap_setup().unwrap_or_else(|e| panic!("W's setup: {e}"));
    let in_flight = prover::DEFAULT_MAX_IN_FLIGHT;
    let (block, record) = recursion::prove_wrap(&w, &top, &io.input, &journal, in_flight)
        .unwrap_or_else(|e| panic!("W's proof: {e}"));
    let public = block.statement();
    assert_eq!(
        verifier::verify_wrap(w.vk(), &block, public),
        Ok(record.clone())
    );
    assert_eq!(record.identity, top.claim.identity, "the claim's identity");
    assert_eq!(record.journal, journal, "the app's journal");

    let mut other = block.clone();
    other.statement.input[4 + 8 * 72] ^= 1;
    assert!(verifier::verify_wrap(w.vk(), &other, &other.statement).is_err());
    let mut key = w.vk().clone();
    key.prefix = None;
    assert!(verifier::verify_wrap(&key, &block, public).is_err());
}
