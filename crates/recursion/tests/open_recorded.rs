//! `OPEN` (`docs/spec/recursion.md` §4.2) of a proved statement, held to
//! `verifier_core` (§6.6): `guests/public-io`'s block, proved by the one
//! proving path, opened natively under its key.
//!
//! `#[ignore]`d with the proving suites: the guest's execution families are
//! `2^20` rows. Run by name with `--include-ignored --test-threads=1`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::guest_memory::ADVICE_ORIGIN;
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use recursion::programs::frame;
use recursion::programs::open::run::{open, plan};
use recursion::programs::open::Frame;
use transcript::io_digest;
use verifier_core::node::legacy::record_chain;
use verifier_core::{derive_global_phase, memory_slots, string_digest, NodeInput, ProgramIdentity};

/// `guests/public-io`'s advice in its own suite: 64 bytes.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **A proved statement opens to what `verifier_core` derives of it**: `glob`
/// at layer 0, the key's identity, `h_n`, the strings' digests and the
/// factors; and a node admitting the guest's identity refuses it.
#[test]
#[ignore = "K-shard stage 3/4: a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_proved_statement_opens_to_its_derivation() {
    let setup = common::public_io_setup();
    let block = common::streamed(&setup, &common::public_io_io(&advice()));
    let (vk, public) = (&setup.vk, block.statement());
    let frame = Frame {
        ledger: frame::ledger(ADVICE_ORIGIN - 128, ADVICE_ORIGIN - 64),
        ctx: 0,
    };
    let input = NodeInput {
        layer: 1,
        admitted: vec![ProgramIdentity([Fp::from_u64(7); 8])],
    };
    let steps = plan(vk, public, &input.admitted).expect("the plan lays out a proved statement");
    assert!(steps.len() > 20, "a call a family and a shard at least");
    let ctx = open(frame, &input, vk, public).expect("OPEN accepts a proved statement");

    let digest = |d: &transcript::Digest| d.map(Fp2::from);
    let global = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let glob: Vec<Fp2> = global
        .memory
        .iter()
        .copied()
        .chain([global.digest])
        .collect();
    assert_eq!(ctx.glob.to_vec(), glob, "glob");
    assert_eq!(ctx.identity, digest(&vk.identity.0), "identity");
    assert_eq!(
        ctx.h_star,
        digest(
            record_chain(vk, public, &common::roots_of(&block))
                .last()
                .unwrap()
        ),
        "h_n"
    );
    assert_eq!(
        ctx.io,
        digest(&io_digest(&public.input, &public.output)),
        "io"
    );
    assert_eq!(
        ctx.d_in,
        digest(&string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
        "d_in"
    );
    assert_eq!(
        ctx.d_out,
        digest(&string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
        "d_out"
    );
    let (w_b, r_b) =
        gkr_verify::boundary_factors(&memory_slots(&global.memory), vk.entry_pc, &public.boundary);
    assert_eq!(ctx.factors, [w_b, r_b], "factors");

    let admitting = NodeInput {
        layer: 1,
        admitted: vec![vk.identity],
    };
    let refused = open(frame, &admitting, vk, public).expect_err("an admitted identity");
    assert_eq!(
        refused.class(),
        &verifier_core::VerifyError::Statement("the identity is an admitted one")
    );
}
