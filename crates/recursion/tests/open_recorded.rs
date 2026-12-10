//! `OPEN` (`docs/spec/recursion.md` §4.2) of a proved block's merged segment,
//! held to `verifier_core` (§6.6): `guests/public-io`'s block, proved by the
//! one proving path, its segment walked over its positions and its proofs'
//! roots, opened natively under its key from its closing inputs alone.
//!
//! `#[ignore]`d with the proving suites: the guest's execution families are
//! `2^20` rows. Run by name with `--include-ignored --test-threads=1`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;
mod drivers;

use constants::guest_memory::RAM_ORIGIN;
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use drivers::open::Runner;
use field::{Fp, Fp2};
use recursion::node::take::Seg;
use recursion::node::Layout;
use recursion::programs::frame::{initial_node, native_lanes, Context, Record, BASE};
use recursion::programs::open::run::{plan, Blobs};
use recursion::programs::open::Frame;
use transcript::io_digest;
use verifier_core::{
    close_segments, derive_global_phase, fam_digest, global_commit_bounded, key_root, memory_slots,
    seal as seal_of, string_digest, walk_positions, ClosingInputs, ProgramIdentity, Segment,
    ZERO_DIGEST,
};

/// `guests/public-io`'s advice in its own suite: 64 bytes.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **A proved block's merged segment opens to what `verifier_core` derives
/// of its statement**: `glob` at layer 0, the key's identity and root, `io`
/// and the factors, and closes to `close_segments`' claim; a node admitting
/// the guest's identity refuses it.
#[test]
#[ignore = "a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_proved_block_opens_to_its_derivation() {
    let setup = common::public_io_setup();
    let block = common::streamed(&setup, &common::public_io_io(&advice()));
    let (vk, public) = (&setup.vk, block.statement());
    let roots = common::roots_of(&block);
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let (_, bounds) = global_commit_bounded(vk, public, 0, 1);
    let start = bounds.starts[0];
    let n = public.order.len() as u32;
    let end = walk_positions(&vk.config, public, &start, n).expect("a walk");
    let seg = Segment {
        identity: vk.identity,
        kt: key_root(vk),
        glob,
        a: 0,
        b: n,
        g_a: start.global,
        g_b: end.global,
        w_a: start.seal,
        w_b: end.seal,
        read: roots.iter().fold(Fp2::ONE, |p, r| p * r[0]),
        write: roots.iter().fold(Fp2::ONE, |p, r| p * r[1]),
        input: Some(string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
        output: Some(string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
    };
    let inputs = ClosingInputs::of(public);
    let others = vec![ProgramIdentity([Fp::from_u64(7); 8])];
    close_segments(&others, vk, &inputs, std::slice::from_ref(&seg)).expect("the block closes");

    let open = |admitted: &[ProgramIdentity]| {
        let node = initial_node(2, &fam_digest(admitted));
        let ctx = native_lanes(
            &Context::holding(
                Fp2::from(Fp::from_u64(BASE)),
                Fp2::ZERO,
                Seg::of_segment(&seg),
            )
            .lanes(),
        );
        let record = Record {
            phase: Fp::from_u64(phase::IDLE),
            node: seal_of(seal::NODE, &node),
            ctx: [ZERO_DIGEST, seal_of(seal::CONTEXT, &ctx)],
            batch: ZERO_DIGEST,
        };
        let frame = Frame {
            ledger: Layout::after(RAM_ORIGIN, 64).ledger,
            ctx: 1,
        };
        let steps = plan(vk, &inputs, admitted, BASE, 0).expect("the header lays out");
        Runner::new(
            frame,
            record,
            Blobs {
                node,
                ctx,
                ..Blobs::default()
            },
        )
        .run(&steps)
    };
    let ctx = open(&others).expect("OPEN accepts a proved block");
    let d2 = |d: &transcript::Digest| d.map(Fp2::from);
    let want: Vec<Fp2> = glob.memory.iter().copied().chain([glob.digest]).collect();
    assert_eq!(ctx.glob.to_vec(), want, "glob");
    assert_eq!(ctx.identity, d2(&vk.identity.0), "identity");
    assert_eq!(ctx.kt, d2(&key_root(vk)), "kt");
    assert_eq!(ctx.io, d2(&io_digest(&public.input, &public.output)), "io");
    let (w_b, r_b) =
        gkr_verify::boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
    assert_eq!(ctx.factors, [w_b, r_b], "factors");

    let refused = open(&[vk.identity]).expect_err("an admitted identity");
    assert_eq!(
        refused.class,
        verifier_core::VerifyError::Statement("the identity is an admitted one")
    );
}
