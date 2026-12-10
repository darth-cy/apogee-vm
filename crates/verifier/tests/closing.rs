//! Closing a proved block (`docs/spec/proof.md` §10.2, §10.3): the add/sub
//! statement proved, its four shards one batch, each batch's shards through
//! steps 4–10c, its segment made natively with step 11, the
//! segments closed by `close_segments` and every batch's setup claim held.
//! The honest block closes to its claim, with `verify_block`'s setup claims;
//! it and its tampered copies close exactly when `verify_block` accepts
//! them, refused with the same class; and its segment dropped, from another
//! statement's block, under another `glob` or with a string's digest wrong
//! is refused by the check each breaks.
//!
//! `#[ignore]`d with the rest of the proving suites: it proves the add/sub
//! statement twice, 3.9 GB each.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::memory::{READ_ROOT, WRITE_ROOT};
use constants::{family, transcript_tags as tags, K};
use emulator::GuestIo;
use field::{Fp, Fp2};
use transcript::io_digest;
use verifier::{
    verify_block, BlockClaim, BlockProof, OpeningBatch, ProgramIdentity, PublicInputs, SetupClaim,
    ShardProof, VerifyError, VerifyingKey,
};
use verifier_core::node::closing;
use verifier_core::{
    check_setup_claim, close_segments, derive_global_phase, global_commit_bounded, key_root,
    string_digest, verify_opening_batch, verify_shard_local, walk_positions, BoundaryState,
    ClosingInputs, ColumnClaims, GlobalChallenges, Segment, Setup,
};

/// A closing's answer: the block's claim, its segments in batch order, and
/// its batches' setup claims.
type Closed = (BlockClaim, Vec<Segment>, Vec<SetupClaim>);

/// The segment of `batch`, natively (`docs/spec/proof.md` §10.2), as the
/// core's test-only `segment_of_batch` makes it: step 11 over the batch, its
/// setup claim kept unchecked; `start`, the batch's boundary state, at its
/// first position and sealed; the walk from it to the batch's end; the
/// products of the batch's proofs' read and write roots; and the digest of
/// each public string whose window shard the range holds.
fn segment_of_batch(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &PublicInputs,
    shards: &[ShardProof],
    claims: &[ColumnClaims],
    batch: &OpeningBatch,
    start: &BoundaryState,
) -> Result<(Segment, SetupClaim), VerifyError> {
    let claim = verify_opening_batch(vk, global, public, shards, claims, batch)?;
    let statement = VerifyError::Statement;
    if start.position != batch.start || start.seal != start.cursor.seal() {
        return Err(statement("the boundary state is not the batch's"));
    }
    let end = walk_positions(&vk.config, public, start, batch.end).ok_or(statement(
        "the boundary state's absorb position is past the rate",
    ))?;
    let (mut read, mut write) = (Fp2::ONE, Fp2::ONE);
    for proof in shards {
        let (Some(r), Some(w)) = (proof.outputs.get(READ_ROOT), proof.outputs.get(WRITE_ROOT))
        else {
            return Err(VerifyError::Malformed(
                "a shard proof has not its two root outputs",
            ));
        };
        read *= *r;
        write *= *w;
    }
    let range = &public.order[batch.start as usize..batch.end as usize];
    let digest = |f: u32, tag, bytes: &[u8]| range.contains(&f).then(|| string_digest(tag, bytes));
    let segment = Segment {
        identity: vk.identity,
        kt: key_root(vk),
        glob: *global,
        a: batch.start,
        b: batch.end,
        g_a: start.global,
        g_b: end.global,
        w_a: start.seal,
        w_b: end.seal,
        read,
        write,
        input: digest(
            family::PUBLIC_INPUT,
            tags::PUBLIC_INPUT_STREAM,
            &public.input,
        ),
        output: digest(
            family::PUBLIC_OUTPUT,
            tags::PUBLIC_OUTPUT_STREAM,
            &public.output,
        ),
    };
    Ok((segment, claim))
}

/// The native closing of `block` under `vk`, in a node admitting `admitted`:
/// the statement's challenges at layer 0; batch by batch, its shards through
/// steps 4–10c and its segment with step 11; the segments closed (C1–C5);
/// then every batch's setup claim held, step 12, as `verify_block`'s B7 holds
/// them. Nothing here reads the block's `VmConfig`: the key's is the one C1
/// derives under.
fn close_block(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
) -> Result<Closed, VerifyError> {
    let public = block.statement();
    let global = derive_global_phase(vk, public, 0)?;
    // Every batch's boundary state, in the prover's one pass.
    let (_, bounds) = global_commit_bounded(vk, public, 0, K);
    let mut segments = Vec::with_capacity(block.openings.len());
    let mut setup = Vec::with_capacity(block.openings.len());
    for batch in &block.openings {
        let shards = block
            .shards
            .get(batch.start as usize..batch.end as usize)
            .ok_or(VerifyError::Statement(
                "a batch is not a range of the shards",
            ))?;
        let claims = shards
            .iter()
            .map(|s| verify_shard_local(vk, &global, s, public))
            .collect::<Result<Vec<_>, _>>()?;
        let start = bounds
            .starts
            .iter()
            .find(|b| b.position == batch.start)
            .ok_or(VerifyError::Statement(
                "no boundary state at the batch's start",
            ))?;
        let (segment, claim) =
            segment_of_batch(vk, &global, public, shards, &claims, batch, start)?;
        segments.push(segment);
        setup.push(claim);
    }
    let (claim, record) = close_segments(admitted, vk, &ClosingInputs::of(public), &segments)?;
    assert_eq!(record, global.digest, "the record is the statement's");
    for c in &setup {
        check_setup_claim(vk, c)?;
    }
    Ok((claim, segments, setup))
}

/// `vk` with its setup's first coefficient moved: a key whose setup is not
/// the one the block was proved over, its identity kept.
fn moved_setup(vk: &VerifyingKey) -> VerifyingKey {
    let mut prefix = vk.pcs.0.to_vec();
    prefix[0] += Fp::ONE;
    VerifyingKey {
        pcs: Setup(prefix.into()),
        ..vk.clone()
    }
}

#[test]
#[ignore = "proves the add/sub statement twice, 3.9 GB each"]
fn a_block_cut_into_batches_closes_exactly_when_verify_block_accepts_it() {
    let setup = common::setup();
    let vk = &setup.vk;
    let block = common::streamed(&setup, &common::empty_io());
    let other = common::streamed(
        &setup,
        &GuestIo {
            input: vec![1, 2, 3],
            advice: Vec::new(),
        },
    );
    let public = block.statement();
    let n = block.openings.len();
    assert_eq!(n, 1, "the four shards one batch");

    // The honest block closes to its claim, one segment a batch, with the
    // setup claims `verify_block` answers; so does the other statement's,
    // to its own.
    let (claim, honest, claims) =
        close_block(&[], vk, &block).unwrap_or_else(|e| panic!("the block closes: {e}"));
    assert_eq!(
        claim,
        BlockClaim {
            identity: vk.identity,
            io: io_digest(&public.input, &public.output),
        }
    );
    assert_eq!(verify_block(vk, &block, public, 0), Ok(claims));
    let ranges: Vec<[u32; 2]> = block.openings.iter().map(|o| [o.start, o.end]).collect();
    let segment_ranges: Vec<[u32; 2]> = honest.iter().map(|s| [s.a, s.b]).collect();
    assert_eq!(segment_ranges, ranges);
    let (their_claim, theirs, _) =
        close_block(&[], vk, &other).unwrap_or_else(|e| panic!("the other block closes: {e}"));
    let theirs_public = other.statement();
    assert_eq!(
        their_claim.io,
        io_digest(&theirs_public.input, &theirs_public.output)
    );
    assert_ne!(their_claim, claim);
    assert_eq!(
        theirs.iter().map(|s| [s.a, s.b]).collect::<Vec<_>>(),
        ranges,
        "the other statement is cut alike"
    );
    // A node that admits the block's own program closes nothing of it.
    assert_eq!(
        close_block(&[vk.identity], vk, &block).map(|c| c.0),
        Err(closing::ADMITTED)
    );

    // Closed exactly when verified, refused with the same class.
    let mut cases: Vec<(&str, VerifyingKey, BlockProof)> = vec![
        ("the honest block", vk.clone(), block.clone()),
        ("the other statement's block", vk.clone(), other.clone()),
        (
            "under a key of another setup",
            moved_setup(vk),
            block.clone(),
        ),
    ];
    let mut b = block.clone();
    b.shards[1].gkr.layers[0].final_evals[0] += Fp2::ONE;
    cases.push(("a shard's GKR claim", vk.clone(), b));
    let mut b = block.clone();
    b.openings[0].opening.terminal.quotients[0][0] += Fp::ONE;
    cases.push(("batch 0's terminal quotient", vk.clone(), b));
    let mut b = block.clone();
    b.openings[n - 1].opening.terminal.merge.s += Fp2::ONE;
    cases.push(("the last batch's s*", vk.clone(), b));
    let mut b = block.clone();
    b.openings.pop();
    cases.push(("the last batch dropped", vk.clone(), b));
    let mut b = block.clone();
    b.statement.exit_status = 101;
    b.statement.boundary.reg_values[9] = 101;
    cases.push(("a failed run's statement", vk.clone(), b));
    for (name, key, b) in &cases {
        let closed = close_block(&[], key, b).map(|c| c.0);
        let verified = verify_block(key, b, b.statement(), 0);
        assert_eq!(
            closed.is_ok(),
            verified.is_ok(),
            "{name}: closed {closed:?}, verified {verified:?}"
        );
        if let (Err(c), Err(v)) = (&closed, &verified) {
            assert_eq!(
                core::mem::discriminant(c),
                core::mem::discriminant(v),
                "{name}: {c} against {v}"
            );
        }
    }

    // The honest segments, each check's fault: merging's first, then
    // closing's, from the block's closing inputs alone, through their bytes.
    let inputs = ClosingInputs::from_bytes(&ClosingInputs::of(public).to_bytes())
        .expect("the closing inputs read back");
    let global = derive_global_phase(vk, public, 0).expect("the statement");
    assert_eq!(
        close_segments(&[], vk, &inputs, &honest),
        Ok((claim, global.digest))
    );
    let close = |s: &[Segment]| close_segments(&[], vk, &inputs, s).map(|c| c.0);
    for j in 0..n {
        let mut s = honest.clone();
        s.remove(j);
        assert_eq!(close(&s), Err(closing::RANGE), "segment {j} dropped");

        let mut s = honest.clone();
        s[j] = theirs[j].clone();
        assert_eq!(
            close(&s),
            Err(closing::AGREE),
            "segment {j} from the other block"
        );
    }
    assert!(
        matches!(close(&theirs), Err(closing::START) | Err(closing::RANGE)),
        "the other block's: {:?}",
        close(&theirs)
    );
    let layer_1 = derive_global_phase(vk, public, 1).expect("the statement at layer 1");
    let mut s = honest.clone();
    for seg in &mut s {
        seg.glob = layer_1;
    }
    assert_eq!(close(&s), Err(closing::GLOB), "the layer-1 challenges");

    let input = honest
        .iter()
        .position(|s| s.input.is_some())
        .expect("a batch holds the input window");
    let output = honest
        .iter()
        .position(|s| s.output.is_some())
        .expect("a batch holds the output window");
    let mut s = honest.clone();
    s[input].input = theirs[input].input;
    assert_eq!(close(&s), Err(closing::IO), "the other statement's input");
    let mut s = honest.clone();
    s[output].output = Some(string_digest(
        constants::transcript_tags::PUBLIC_OUTPUT_STREAM,
        b"another journal",
    ));
    assert_eq!(close(&s), Err(closing::IO), "another output");
}
