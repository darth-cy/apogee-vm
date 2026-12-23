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
//! A statement of **more than `K` shards** is proved and closed too:
//! `guests/fib` at `common::WIDE_FIB_STEPS` steps at the standard heights,
//! 45 shards in two batches. It verifies, in memory and read back from its
//! bytes, and closes to its claim, its two segments meeting at position `K`
//! at the boundary state the prover handed batch 1 over with. Its copies
//! tampered in batch 1 are refused by `verify_block` and the closing alike,
//! with the same class. If batch 1's boundary state is moved, batch 1 still
//! makes a segment, but the closing refuses the two segments as not linking.
//! If the cut is moved, the block is refused as not the runs of `K`.
//!
//! `#[ignore]`d with the rest of the proving suites: the add/sub suite
//! proves its statement twice, 3.9 GB each, and the suite over more than
//! `K` shards proves fib's once, at a peak of 59-61 GiB on the dev server
//! (measured twice, 2026-12-23).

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
    merge_segments, runs_of, string_digest, verify_opening_batch, verify_shard_local,
    walk_positions, BoundaryState, ClosingInputs, ColumnClaims, GlobalChallenges, Segment, Setup,
};

/// A closing's answer: the block's claim, its segments in batch order, and
/// its batches' setup claims.
type Closed = (BlockClaim, Vec<Segment>, Vec<SetupClaim>);

/// A tamper: its name, and the change it makes to a copy of a block.
type Tamper = (&'static str, fn(&mut BlockProof));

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
) -> Result<(Segment, Option<SetupClaim>), VerifyError> {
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
        setup.extend(claim);
    }
    let (claim, record) = close_segments(admitted, vk, &ClosingInputs::of(public), &segments)?;
    assert_eq!(record, global.digest, "the record is the statement's");
    for c in &setup {
        check_setup_claim(vk, c)?;
    }
    Ok((claim, segments, setup))
}

/// `vk` with the setup stream's first 64 coefficients as its setup: a key
/// whose setup is not the one the block was proved over, its identity kept.
fn short_setup(vk: &VerifyingKey) -> VerifyingKey {
    VerifyingKey {
        pcs: Setup::expand(64),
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
            short_setup(vk),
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

        // The block is one batch, so the other statement's segment is the
        // whole merge and meets none of this block's to disagree with
        // (`merge_segments`' `AGREE`, which verifier-core's tests hold): it is
        // refused at its start, that statement's sponge after G6, not this
        // one's.
        let mut s = honest.clone();
        s[j] = theirs[j].clone();
        assert_eq!(
            close(&s),
            Err(closing::START),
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

/// **A block of more than `K` shards closes exactly when `verify_block`
/// accepts it, and a boundary state moved at the cut breaks the link**
/// (`docs/spec/proof.md` §5.1, §10.1–§10.3). `guests/fib` at
/// `common::WIDE_FIB_STEPS` steps at the standard heights is 45 shards in
/// two batches, the runs of `K`, with a family's shards on both sides of the
/// cut, so its shard indices carry across it. The journal is the guest's
/// answer, `f_n` modulo `2^32`.
///
/// The prover hands over each batch with the boundary state at its first
/// position `jK` that `global_commit_bounded` gives over the block's
/// statement, so the same one a leaf built from the block itself takes
/// (`recursion`'s `LeafBatch::of_block`): the global sponge there, and a
/// cursor whose counts are the positions before it by family, sealed. The
/// block verifies with one setup claim a batch, and so does the block read
/// back from its bytes. It closes to its claim with those setup claims, and
/// its segments meet at the cut: the first's end state is the second's
/// start state, the boundary state there.
///
/// Three copies tampered in batch 1 — a GKR final evaluation of its first
/// shard, a quotient of its opening's terminal, and its `s*` — are refused
/// by `verify_block` and by the closing alike, with the same class.
///
/// Batch `j`, which holds the statement's first `ZERO_WINDOWS` position, is
/// remade from a boundary state moved at its first position, in either of
/// two ways:
/// - the cursor's last zero-window id, one higher and resealed. It stays
///   below the batch's own first zero window, which overwrites it, so the
///   segment ends exactly where the honest one does and differs from it
///   only in its start seal. Merged without the link check, the two
///   segments would be the honest merge, so the link is the one check that
///   sees this;
/// - a lane of the global sponge.
///
/// Either way batch `j` still makes a segment, and the closing refuses it at
/// the cut: `merge_segments` and `close_segments` both answer
/// `closing::LINK`. This is the native closing; `crates/recursion`'s
/// `tests/prove_final.rs` proves a leaf from each moved state and holds the
/// join's merge program to the same refusal. Moving the cut one shard down,
/// so that batch 0 ends a shard early, is refused by `verify_block` and at
/// decode as not the runs of `K`.
#[test]
#[ignore = "proves guests/fib's block at 500,000 steps at the standard heights, 45 shards in two batches, then verifies it and its tampered copies: the dev server, 59-61 GiB and about 4 min measured"]
fn a_block_of_more_than_k_shards_closes_exactly_when_verify_block_accepts_it() {
    let setup = common::standard_fib_setup();
    let vk = &setup.vk;
    let (block, handed, report) =
        common::streamed_with_handoffs(&setup, &common::fib_io(common::WIDE_FIB_STEPS));
    let public = block.statement();
    let n = u32::try_from(block.shards.len()).expect("fewer than 2^32 shards");
    let runs = runs_of(n, K);
    let ranges: Vec<[u32; 2]> = block.openings.iter().map(|o| [o.start, o.end]).collect();
    println!(
        "{n} shards, {} cycles, opening batches {ranges:?}; at most {} shards in flight and {} proved shards held",
        report.cycles, report.peak_in_flight, report.held_shards
    );
    assert!(n > K, "a statement of more than K shards, not {n}");
    assert!(runs.len() >= 2, "more than one opening batch: {runs:?}");
    assert_eq!(ranges, runs, "the batches are the runs of K");
    assert_eq!(
        public.output,
        common::fib_journal(common::WIDE_FIB_STEPS),
        "the journal is f_n modulo 2^32"
    );

    // Families with shards on both sides of the cut.
    let cut = K as usize;
    let split: Vec<u32> = (setup.program.config.families.iter())
        .map(|(f, _)| *f)
        .filter(|f| family::CYCLE_OWNING[*f as usize])
        .filter(|f| public.order[..cut].contains(f) && public.order[cut..].contains(f))
        .collect();
    assert!(
        !split.is_empty(),
        "a family with shards in both batches: {:?}",
        public.order
    );

    // Each batch handed over in order, with the boundary state at its first
    // position that `global_commit_bounded` gives over the block's statement:
    // the global sponge there, and a cursor that counts every position before
    // it, sealed.
    let (_, bounds) = global_commit_bounded(vk, public, 0, K);
    assert_eq!(handed.len(), runs.len(), "one handover a batch");
    for (j, ready) in handed.iter().enumerate() {
        assert_eq!(
            (ready.batch, ready.batches),
            (j, runs.len()),
            "handed over in batch order"
        );
        assert_eq!(ready.start, bounds.starts[j], "batch {j}'s boundary state");
        assert_eq!(ready.start.position, K * j as u32, "batch {j} starts at jK");
        let mut counts = [0u32; family::COUNT as usize];
        for &f in &public.order[..ready.start.position as usize] {
            counts[f as usize] += 1;
        }
        assert_eq!(
            ready.start.cursor.counts, counts,
            "batch {j}'s cursor counts the positions before it"
        );
        assert_eq!(
            ready.start.seal,
            ready.start.cursor.seal(),
            "batch {j}'s cursor sealed"
        );
    }
    drop(handed);

    // The block verifies with one setup claim a batch. So does the block
    // read back from its bytes.
    let claims =
        verify_block(vk, &block, public, 0).unwrap_or_else(|e| panic!("the block verifies: {e}"));
    assert_eq!(claims.len(), runs.len(), "one setup claim a batch");
    let read = BlockProof::from_bytes(&block.to_bytes()).expect("the block round-trips");
    assert_eq!(
        verify_block(vk, &read, read.statement(), 0),
        Ok(claims.clone()),
        "the block read back"
    );
    drop(read);

    // The honest block closes to its claim, one segment a batch, with the
    // setup claims `verify_block` answers, and each segment ends at the
    // boundary state the next one starts at.
    let (claim, honest, closing_claims) =
        close_block(&[], vk, &block).unwrap_or_else(|e| panic!("the block closes: {e}"));
    assert_eq!(
        claim,
        BlockClaim {
            identity: vk.identity,
            io: io_digest(&public.input, &public.output),
        }
    );
    assert_eq!(
        closing_claims, claims,
        "the closing's setup claims are verify_block's"
    );
    let segment_ranges: Vec<[u32; 2]> = honest.iter().map(|s| [s.a, s.b]).collect();
    assert_eq!(segment_ranges, runs, "one segment a batch");
    for (i, pair) in honest.windows(2).enumerate() {
        let at = &bounds.starts[i + 1];
        let state = (at.position, at.global, at.seal);
        assert_eq!(
            (pair[0].b, pair[0].g_b, pair[0].w_b),
            state,
            "segment {i} ends at batch {}'s boundary state",
            i + 1
        );
        assert_eq!(
            (pair[1].a, pair[1].g_a, pair[1].w_a),
            state,
            "segment {} starts at its own boundary state",
            i + 1
        );
    }
    let inputs = ClosingInputs::of(public);
    let close = |s: &[Segment]| close_segments(&[], vk, &inputs, s).map(|c| c.0);
    assert_eq!(close(&honest), Ok(claim), "the honest segments");

    // Tampered in batch 1: closed exactly when verified, which it is not,
    // and refused with the same class. One copy at a time.
    let tampers: [Tamper; 3] = [
        ("a GKR final evaluation of batch 1's first shard", |b| {
            let gkr = &mut b.shards[K as usize].gkr;
            let k = (gkr.layers.iter())
                .position(|l| !l.final_evals.is_empty())
                .expect("a layer with a final evaluation");
            gkr.layers[k].final_evals[0] += Fp2::ONE;
        }),
        ("batch 1's terminal quotient", |b| {
            b.openings[1].opening.terminal.quotients[0][0] += Fp::ONE;
        }),
        ("batch 1's s*", |b| {
            b.openings[1].opening.terminal.merge.s += Fp2::ONE;
        }),
    ];
    for (name, tamper) in tampers {
        let mut b = block.clone();
        tamper(&mut b);
        let verified = verify_block(vk, &b, b.statement(), 0);
        let closed = close_block(&[], vk, &b).map(|c| c.0);
        match (&closed, &verified) {
            (Err(c), Err(v)) => assert_eq!(
                core::mem::discriminant(c),
                core::mem::discriminant(v),
                "{name}: {c} against {v}"
            ),
            _ => panic!("{name}: closed {closed:?}, verified {verified:?}"),
        }
    }

    // Batch j, which holds the first zero window: its segment remade from
    // its boundary state is the honest one.
    let first_zero = (public.order.iter())
        .position(|&f| f == family::ZERO_WINDOWS)
        .expect("the guest's stack is a zero window");
    let j = first_zero / K as usize;
    assert!(
        j >= 1,
        "the first zero window, at position {first_zero}, is past the first batch"
    );
    let global = derive_global_phase(vk, public, 0).expect("the statement");
    let batch = &block.openings[j];
    let shards = &block.shards[batch.start as usize..batch.end as usize];
    let local: Vec<ColumnClaims> = (shards.iter())
        .map(|s| verify_shard_local(vk, &global, s, public))
        .collect::<Result<_, _>>()
        .unwrap_or_else(|e| panic!("batch {j}'s shards: {e}"));
    let remade = |start: &BoundaryState| {
        segment_of_batch(vk, &global, public, shards, &local, batch, start).map(|(s, _)| s)
    };
    assert_eq!(
        remade(&bounds.starts[j]),
        Ok(honest[j].clone()),
        "batch {j}'s segment remade"
    );

    // The cursor's last zero-window id moved one higher and resealed, still
    // below the batch's first zero window. The segment is the honest one but
    // for its start seal, and the link at the cut refuses it.
    let mut start = bounds.starts[j];
    assert_eq!(start.cursor.last_zero, 0, "no zero window before batch {j}");
    start.cursor.last_zero += 1;
    start.seal = start.cursor.seal();
    assert!(
        start.cursor.last_zero < public.windows[0],
        "the moved id is below the first zero window, {}",
        public.windows[0]
    );
    let moved = remade(&start)
        .unwrap_or_else(|e| panic!("a moved zero-window id still makes a segment: {e}"));
    assert_ne!(
        moved.w_a, honest[j].w_a,
        "the zero-window id moved: another start seal"
    );
    assert_eq!(
        Segment {
            w_a: honest[j].w_a,
            ..moved.clone()
        },
        honest[j],
        "the zero-window id moved: the honest segment but for its start seal"
    );
    assert_eq!(
        merge_segments(&honest[j - 1], &moved),
        Err(closing::LINK),
        "the zero-window id moved: the merge"
    );
    let mut s = honest.clone();
    s[j] = moved;
    assert_eq!(
        close(&s),
        Err(closing::LINK),
        "the zero-window id moved: the closing"
    );

    // A lane of the global sponge moved: the segment walks from another
    // state, and the link at the cut refuses it.
    let mut start = bounds.starts[j];
    start.global.lanes[0] += Fp::ONE;
    let moved = remade(&start)
        .unwrap_or_else(|e| panic!("a moved global sponge still makes a segment: {e}"));
    assert_eq!(
        Segment {
            g_a: honest[j].g_a,
            g_b: honest[j].g_b,
            ..moved.clone()
        },
        honest[j],
        "the global sponge moved: the honest segment but for its global states"
    );
    assert_eq!(
        merge_segments(&honest[j - 1], &moved),
        Err(closing::LINK),
        "the global sponge moved: the merge"
    );
    let mut s = honest.clone();
    s[j] = moved;
    assert_eq!(
        close(&s),
        Err(closing::LINK),
        "the global sponge moved: the closing"
    );

    // The cut moved one shard down: batch 0 ends a shard early and batch 1
    // starts there. Refused by name, in memory and on the wire.
    let not_runs = "the opening batches are not the runs of K";
    let mut b = block.clone();
    b.openings[0].end -= 1;
    b.openings[1].start -= 1;
    assert_eq!(
        verify_block(vk, &b, b.statement(), 0),
        Err(VerifyError::Statement(not_runs)),
        "the cut moved"
    );
    assert_eq!(
        BlockProof::from_bytes(&b.to_bytes()).err(),
        Some(not_runs),
        "the cut moved, at decode"
    );
}
