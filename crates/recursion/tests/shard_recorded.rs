//! `SHARD` and `WORDS` (`docs/spec/recursion.md` §4.3) over a proved block,
//! held to `verifier_core` (§6.6): `guests/public-io`'s block, proved by the
//! one proving path, its batches' shards run natively.
//!
//! `#[ignore]`d with the proving suites: the guest's execution families are
//! `2^20` rows. Run by name with `--include-ignored --test-threads=1`.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::guest_memory::ADVICE_ORIGIN;
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use recursion::programs::frame;
use recursion::programs::shard::run::{claim_link, shards};
use recursion::programs::shard::{INPUT_STRING, OUTPUT_STRING};
use verifier_core::node::legacy::record_chain;
use verifier_core::{
    commitment_digest, derive_global_phase, statement_shards, string_digest, verify_shard_local,
    Kind, ZERO_DIGEST,
};

/// `guests/public-io`'s advice in its own suite: 64 bytes.
fn advice() -> Vec<u8> {
    (0..64u8)
        .map(|i| i.wrapping_mul(37).wrapping_add(11))
        .collect()
}

/// **Every batch of a proved block runs as `verify_shard_local` and the
/// statement say**: each shard accepted with the native digest, point and
/// values; each batch's chain from `h_a` to `h_b`, its products the
/// statement's roots', its claim chain the native claims' links; the input
/// and output strings' digests recorded by the batch that holds their
/// windows, and no walk left pending.
#[test]
#[ignore = "K-shard stage 3/4: a 2^20 statement; run with --include-ignored --test-threads=1"]
fn a_proved_blocks_shards_run_as_verify_shard_local() {
    let setup = common::public_io_setup();
    let block = common::streamed(&setup, &common::public_io_io(&advice()));
    let (vk, public) = (&setup.vk, block.statement());
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let roots = common::roots_of(&block);
    let chain = record_chain(vk, public, &roots);
    let order = statement_shards(&vk.config, public);
    let ledger = frame::ledger(ADVICE_ORIGIN - 128, ADVICE_ORIGIN - 64);
    let digest2 = |d: &transcript::Digest| d.map(Fp2::from);

    let mut seen = [false; 2];
    for batch in block.openings() {
        let (a, b) = (batch.start as usize, batch.end as usize);
        let proofs = &block.shard_proofs()[a..b];
        let (blob, computed) = shards(ledger, vk, public, &glob, proofs, batch.start, &chain[a])
            .expect("SHARD accepts a proved shard");
        assert_eq!(computed.len(), b - a);

        let mut claims = ZERO_DIGEST;
        let mut products = [Fp2::ONE; 2];
        for (i, (proof, s)) in proofs.iter().zip(&computed).enumerate() {
            let position = a + i;
            let native = verify_shard_local(vk, &glob, proof, public)
                .expect("the native verifier accepts a proved shard");
            assert_eq!(s.digest, digest2(&native.digest), "{position}: S5");
            assert_eq!(s.point, native.point, "{position}: u");
            assert_eq!(s.values, native.values, "{position}: the values");
            let j = vk
                .config
                .families
                .iter()
                .position(|(f, _)| *f == proof.family)
                .unwrap();
            let d_m = commitment_digest(
                tags::MEMORY_COMMITMENT,
                &public.memory_commitments[position],
            );
            let d_w = commitment_digest(tags::WITNESS_COMMITMENT, &proof.witness_commitment);
            let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j]);
            claims = claim_link(
                &claims,
                position as u32,
                &Kind::of(&vk.circuits[j].artifact),
                [&d_m, &d_w, &d_s],
                &native.point,
                &native.values,
            );
            for (p, r) in products.iter_mut().zip(roots[position]) {
                *p *= r;
            }
        }
        assert_eq!(blob.chain, digest2(&chain[b]), "[{a}, {b}): h_b");
        assert_eq!(blob.products, products, "[{a}, {b}): the products");
        assert_eq!(blob.claims, digest2(&claims), "[{a}, {b}): the claim chain");
        assert_eq!(blob.pending, [Fp2::ZERO; 8], "[{a}, {b}): no walk pending");

        for (string, family, tag, bytes) in [
            (
                INPUT_STRING,
                constants::family::PUBLIC_INPUT,
                tags::PUBLIC_INPUT_STREAM,
                &public.input,
            ),
            (
                OUTPUT_STRING,
                constants::family::PUBLIC_OUTPUT,
                tags::PUBLIC_OUTPUT_STREAM,
                &public.output,
            ),
        ] {
            let held = order[a..b].iter().any(|(f, _)| *f == family);
            let mut want = [Fp2::ZERO; 9];
            if held {
                want[0] = Fp2::from(Fp::ONE);
                want[1..].copy_from_slice(&digest2(&string_digest(tag, bytes)));
                seen[string as usize] = true;
            }
            assert_eq!(
                blob.strings[string as usize], want,
                "[{a}, {b}): string {string}"
            );
        }
    }
    assert_eq!(seen, [true; 2], "both public windows walked");
}
