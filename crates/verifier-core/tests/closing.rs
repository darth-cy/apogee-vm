//! Segments, merging and closing (`docs/spec/proof.md` §10.2, §10.3),
//! natively, over a synthetic statement whose execution order interleaves its
//! families and its zero windows, its roots set to reconcile. Each batch's
//! segment is walked as an honest leaf walks it, from the boundary state the
//! prover's one pass records ([`verifier_core::global_commit_bounded`]):
//! every run of `K` from 1 to 8 and other cuts close to the block's claim and
//! the statement's record digest, from the block's closing inputs alone,
//! through their bytes, every position discarded; merging refuses what does
//! not agree or link; each of C1 to C5 refuses what it alone stands for, in
//! order; a closing agrees with the statement's own checks — the global phase
//! and step 10b, `verify_block`'s B2 and B5 — on honest and tampered
//! statements; and `segment_of_batch` is step 11 and then the walked segment,
//! over a real opening of one batch. Light: no shard is proved. Closing a
//! proved block, against `verify_block` itself, is `crates/verifier/tests/
//! closing.rs`, on the dev box.

mod common;

use common::{memory_zeros, vk, ADD, INIT, PIN, POUT, PUB_VARS, ZERO};
use constants::{guest_memory, transcript_tags as tags};
use field::{Fp, Fp2};
use gkr_verify::boundary_factors;
use pcs::sample::setup_prefix;
use pcs::{commit, open, setup_need, Schedule, ShardOpener, Source, GROUPING};
use poly::{MultilinearPoly, PolyBacking};
use transcript::{io_digest, Digest};
use verifier_core::node::closing;
use verifier_core::{
    batch_transcript, check_setup_claim, close_segments, derive_global_phase,
    global_commit_bounded, key_root, memory_slots, merge_segments, opening_shape, runs_of,
    segment_of_batch, string_digest, verify_global_memory_roots, verify_opening_batch,
    walk_positions, BlockClaim, BoundaryState, ClosingInputs, ColumnClaims, Commitment, GkrProof,
    OpeningBatch, ProgramIdentity, PublicInputs, Segment, Setup, ShardProof, VerifyError,
    VerifyingKey, TRIVIAL_TS_WINDOW,
};

/// A statement and its positions' roots, each its shard proof's two outputs,
/// which the statement does not list.
#[derive(Clone, Debug)]
struct Block {
    public: PublicInputs,
    roots: Vec<[Fp2; 2]>,
}

/// The synthetic key's statement with three add/sub shards and two zero
/// windows, 5 and 9, interleaved with the window shards: execution order is
/// any order the occurrence rule admits (`docs/spec/proof.md` §1.2). Its
/// output is four bytes.
fn interleaved() -> PublicInputs {
    let mut s = common::statement();
    // Config order: ADD, INIT, ZERO, PIN, POUT, ADV.
    s.shard_counts = vec![3, 1, 2, 1, 1, 0];
    s.windows = vec![5, 9];
    s.order = vec![ADD, ZERO, ADD, INIT, ZERO, PIN, ADD, POUT];
    s.output = vec![7, 7, 7, 1];
    commitments(s)
}

/// `s` with one memory commitment a position, of its family's shape.
fn commitments(mut s: PublicInputs) -> PublicInputs {
    s.memory_commitments = s
        .order
        .iter()
        .map(|&f| match f {
            ADD => memory_zeros(ADD, 20),
            PIN | POUT => memory_zeros(f, PUB_VARS),
            _ => memory_zeros(f, 16),
        })
        .collect();
    s
}

/// `public` with roots `[2i + 1, 2i + 2]` at position `i`, the last
/// position's write root set so that they reconcile under `vk`
/// (`docs/spec/memory.md` §4.2). No challenge absorbs a root.
fn reconciled(vk: &VerifyingKey, public: PublicInputs) -> Block {
    let glob = derive_global_phase(vk, &public, 0).expect("the statement is the key's");
    let n = public.order.len();
    let mut roots: Vec<[Fp2; 2]> = (0..n as u64).map(common::root).collect();
    let (w_b, r_b) = boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
    let read = roots.iter().fold(r_b, |p, r| p * r[0]);
    let write = roots[..n - 1].iter().fold(w_b, |p, r| p * r[1]);
    roots[n - 1][1] = read * write.inverse().expect("a nonzero product");
    assert_eq!(
        verify_global_memory_roots(vk, &glob, &public, &roots),
        Ok(())
    );
    Block { public, roots }
}

/// The boundary states at every position and at the end: the prover's one
/// pass at `K` = 1.
fn states(vk: &VerifyingKey, public: &PublicInputs) -> Vec<BoundaryState> {
    let (_, b) = global_commit_bounded(vk, public, 0, 1);
    b.starts.into_iter().chain([b.end]).collect()
}

/// The segments of `ranges` of `block` under `vk`, as honest leaves list
/// them (`docs/spec/proof.md` §10.2): each walked from the boundary state at
/// its start, which must meet the one pass's at its end; the key's identity
/// and root; the statement's challenges at layer 0; the products of the
/// range's roots; and a string's digest where the range holds its window.
fn segments(vk: &VerifyingKey, block: &Block, ranges: &[[u32; 2]]) -> Vec<Segment> {
    let public = &block.public;
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let states = states(vk, public);
    ranges
        .iter()
        .map(|&[a, b]| {
            let start = &states[a as usize];
            let end = walk_positions(&vk.config, public, start, b).expect("a state in the rate");
            assert_eq!(end, states[b as usize], "the walk meets the pass at {b}");
            let (a_, b_) = (a as usize, b as usize);
            let roots = &block.roots[a_..b_];
            let holds = |f: u32| public.order[a_..b_].contains(&f);
            Segment {
                identity: vk.identity,
                kt: key_root(vk),
                glob,
                a,
                b,
                g_a: start.global,
                g_b: end.global,
                w_a: start.seal,
                w_b: end.seal,
                read: roots.iter().fold(Fp2::ONE, |p, r| p * r[0]),
                write: roots.iter().fold(Fp2::ONE, |p, r| p * r[1]),
                input: holds(PIN).then(|| string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
                output: holds(POUT)
                    .then(|| string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
            }
        })
        .collect()
}

/// The block's runs of `k`, `docs/spec/proof.md` §5.1.
fn runs(block: &Block, k: u32) -> Vec<[u32; 2]> {
    runs_of(block.public.order.len() as u32, k)
}

/// The block claim of `public` under `vk`.
fn claim(vk: &VerifyingKey, public: &PublicInputs) -> BlockClaim {
    BlockClaim {
        identity: vk.identity,
        io: io_digest(&public.input, &public.output),
    }
}

/// What an honest closing answers: the claim and the statement's record
/// digest, its global state digest.
fn closed(vk: &VerifyingKey, public: &PublicInputs) -> Result<(BlockClaim, Fp2), VerifyError> {
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    Ok((claim(vk, public), glob.digest))
}

/// `close_segments` from `block`'s closing inputs.
fn close(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &Block,
    s: &[Segment],
) -> Result<(BlockClaim, Fp2), VerifyError> {
    close_segments(admitted, vk, &ClosingInputs::of(&block.public), s)
}

/// Eight distinct nonzero lanes, apart for every seed.
fn identity(seed: u64) -> ProgramIdentity {
    ProgramIdentity(core::array::from_fn(|i| {
        Fp::from_u64(100 * seed + i as u64 + 1)
    }))
}

/// The block's segments at `K` = 2: `[0, 2)`, `[2, 4)`, `[4, 6)` with the
/// input window, `[6, 8)` with the output window.
fn four(vk: &VerifyingKey, block: &Block) -> Vec<Segment> {
    segments(vk, block, &runs(block, 2))
}

// ---------------------------------------------------------------------------
// Honest closings
// ---------------------------------------------------------------------------

/// **Every cut of an honest block closes to its claim and its record**:
/// runs of every `K` from 1 to 8 and cuts of uneven lengths, in a node
/// admitting nothing or other programs; and the segments merged in any
/// grouping are one segment.
#[test]
fn every_cut_of_an_honest_block_closes_to_its_claim() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let want = closed(&vk, &block.public);
    let others = [identity(1), identity(2)];
    for k in 1..=8 {
        let s = segments(&vk, &block, &runs(&block, k));
        for admitted in [&[][..], &others[..]] {
            assert_eq!(close(admitted, &vk, &block, &s), want, "K = {k}");
        }
    }
    for ranges in [
        &[[0, 1], [1, 6], [6, 8]][..],
        &[[0, 7], [7, 8]],
        &[[0, 3], [3, 5], [5, 6], [6, 8]],
    ] {
        let s = segments(&vk, &block, ranges);
        assert_eq!(close(&[], &vk, &block, &s), want, "{ranges:?}");
    }

    // Associative: left to right, and in pairs, the same segment.
    let s = four(&vk, &block);
    let left = s[1..]
        .iter()
        .try_fold(s[0].clone(), |m, t| merge_segments(&m, t))
        .unwrap();
    let pairs = merge_segments(
        &merge_segments(&s[0], &s[1]).unwrap(),
        &merge_segments(&s[2], &s[3]).unwrap(),
    )
    .unwrap();
    assert_eq!(left, pairs);
    assert_eq!(left, segments(&vk, &block, &[[0, 8]])[0]);
    assert_eq!(close(&[], &vk, &block, &[left]), want);
}

/// **A block closes from its closing inputs alone**
/// (`docs/spec/orchestration.md` §2): its header and `z_n`, the last zero
/// window, 9 here, through their bytes, after every position of its
/// statement is discarded. The decoder refuses a byte short or long and a
/// boundary out of its range.
#[test]
fn a_block_closes_from_its_closing_inputs_after_its_positions_are_discarded() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let want = closed(&vk, &block.public);
    let s = four(&vk, &block);
    let bytes = ClosingInputs::of(&block.public).to_bytes();
    drop(block);

    let inputs = ClosingInputs::from_bytes(&bytes).expect("the closing inputs read back");
    assert_eq!(inputs.last_zero_window, 9);
    assert_eq!(inputs.shard_counts, [3, 1, 2, 1, 1, 0]);
    assert_eq!(close_segments(&[], &vk, &inputs, &s), want);

    assert_eq!(
        ClosingInputs::from_bytes(&bytes[..bytes.len() - 1]),
        Err("truncated")
    );
    assert_eq!(
        ClosingInputs::from_bytes(&[&bytes[..], &[0]].concat()),
        Err("bytes follow the value")
    );
    let mut late = inputs.clone();
    late.boundary.pc_ts = 1 << 38;
    assert_eq!(
        ClosingInputs::from_bytes(&late.to_bytes()),
        Err("a boundary timestamp is not below 2^38")
    );
    let none = ClosingInputs::of(&common::statement());
    assert_eq!(none.last_zero_window, 0, "no zero window");
}

/// **The walk meets the one pass** (`docs/spec/proof.md` §10.1): from each
/// batch's boundary state at every `K`, the walk to the next batch's start,
/// or to the end, is that state; a state whose absorb position is past the
/// rate resumes nothing.
#[test]
fn the_walk_from_each_batch_s_start_meets_the_next() {
    let vk = vk();
    let public = interleaved();
    for k in 1..=8 {
        let (_, b) = global_commit_bounded(&vk, &public, 0, k);
        let states: Vec<&BoundaryState> = b.starts.iter().chain([&b.end]).collect();
        for pair in states.windows(2) {
            assert_eq!(
                walk_positions(&vk.config, &public, pair[0], pair[1].position).as_ref(),
                Some(pair[1]),
                "K = {k}, from {}",
                pair[0].position
            );
        }
    }
    let mut past = states(&vk, &public)[0];
    past.global.at = 9;
    assert_eq!(walk_positions(&vk.config, &public, &past, 1), None);
}

/// **The record's digest tells records apart** (`docs/spec/proof.md`
/// §10.3): two execution orders of one header both close to its claim, each
/// with its own statement's global state digest, and not the other's.
#[test]
fn the_record_digest_is_the_reconstructed_statement_s() {
    let vk = vk();
    let one = reconciled(&vk, interleaved());
    let mut other = interleaved();
    other.order = vec![INIT, ADD, ADD, ZERO, ZERO, PIN, POUT, ADD];
    let other = reconciled(&vk, commitments(other));
    let (claim_1, digest_1) = close(&[], &vk, &one, &four(&vk, &one)).unwrap();
    let (claim_2, digest_2) = close(&[], &vk, &other, &four(&vk, &other)).unwrap();
    assert_eq!(claim_1, claim_2, "one header, one claim");
    assert_eq!(
        digest_1,
        derive_global_phase(&vk, &one.public, 0).unwrap().digest
    );
    assert_eq!(
        digest_2,
        derive_global_phase(&vk, &other.public, 0).unwrap().digest
    );
    assert_ne!(digest_1, digest_2);
}

// ---------------------------------------------------------------------------
// Merging
// ---------------------------------------------------------------------------

/// **Merging holds segments to agree and to link** (`docs/spec/proof.md`
/// §10.3): another identity, key root or challenges is `AGREE`; a gap, an
/// overlap, a moved state or a moved cursor is `LINK`; a string's digest
/// carried by both is `TWICE`, a `MemoryArgument`; and a segment of no
/// position is `EMPTY`.
#[test]
fn merging_holds_two_segments_to_agree_and_to_link() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let s = four(&vk, &block);
    assert!(merge_segments(&s[0], &s[1]).is_ok());

    let mut t = s[1].clone();
    t.identity = identity(3);
    assert_eq!(merge_segments(&s[0], &t), Err(closing::AGREE), "identity");
    let mut t = s[1].clone();
    t.kt[0] += Fp::ONE;
    assert_eq!(merge_segments(&s[0], &t), Err(closing::AGREE), "kt");
    let mut t = s[1].clone();
    t.glob = derive_global_phase(&vk, &block.public, 1).unwrap();
    assert_eq!(merge_segments(&s[0], &t), Err(closing::AGREE), "glob");

    assert_eq!(merge_segments(&s[0], &s[2]), Err(closing::LINK), "a gap");
    assert_eq!(merge_segments(&s[1], &s[0]), Err(closing::LINK), "reversed");
    let wide = segments(&vk, &block, &[[0, 3]]);
    assert_eq!(
        merge_segments(&wide[0], &s[1]),
        Err(closing::LINK),
        "overlap"
    );
    let mut t = s[1].clone();
    t.g_a.lanes[3] += Fp::ONE;
    assert_eq!(merge_segments(&s[0], &t), Err(closing::LINK), "a state");
    let mut t = s[1].clone();
    t.g_a.at = (t.g_a.at + 1) % 9;
    assert_eq!(merge_segments(&s[0], &t), Err(closing::LINK), "a position");
    let mut t = s[1].clone();
    t.w_a[0] += Fp::ONE;
    assert_eq!(merge_segments(&s[0], &t), Err(closing::LINK), "a cursor");

    let mut t = s[3].clone();
    t.input = s[2].input;
    assert_eq!(
        merge_segments(&s[2], &t),
        Err(closing::TWICE),
        "the input twice"
    );
    let mut t = s[3].clone();
    let mut u = s[2].clone();
    u.output = t.output;
    t.input = None;
    assert_eq!(
        merge_segments(&u, &t),
        Err(closing::TWICE),
        "the output twice"
    );

    let mut empty = s[1].clone();
    empty.b = empty.a;
    assert_eq!(merge_segments(&s[0], &empty), Err(closing::EMPTY));
    assert_eq!(close(&[], &vk, &block, &[empty]), Err(closing::EMPTY));
    assert_eq!(close(&[], &vk, &block, &[]), Err(closing::RANGE), "none");

    // Merging comes before C1: honest segments in the wrong order are
    // refused as unlinked, whatever the header says.
    let mut failed = block.clone();
    failed.public.exit_status = 3;
    let mut swapped = s.clone();
    swapped.swap(1, 2);
    assert_eq!(close(&[], &vk, &failed, &swapped), Err(closing::LINK));
}

// ---------------------------------------------------------------------------
// C1 to C5
// ---------------------------------------------------------------------------

/// **C1 is B2's checks over the header at layer 0, the identity recomputed
/// and admission** (`docs/spec/proof.md` §10.3), with honest segments: a
/// failed run first, whatever else is wrong; then the counts' shape, their
/// window rules, a string past its window, a total of `2^32` positions and
/// more than `2^32` rows; a key whose identity is not its contents' digest;
/// and the block's identity admitted.
#[test]
fn c1_is_the_header_s_checks_the_identity_recomputed_and_not_admitted() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let s = four(&vk, &block);
    let inputs = ClosingInputs::of(&block.public);
    let statement = VerifyError::Statement;
    let with = |f: &dyn Fn(&mut ClosingInputs)| {
        let mut i = inputs.clone();
        f(&mut i);
        close_segments(&[], &vk, &i, &s)
    };

    assert_eq!(
        with(&|i| {
            i.exit_status = 7;
            i.shard_counts.pop();
        }),
        Err(VerifyError::NonzeroExit { status: 7 }),
        "a failed run, first"
    );
    assert_eq!(
        with(&|i| {
            i.shard_counts.pop();
        }),
        Err(statement(
            "the statement has not one shard count per config family"
        ))
    );
    assert_eq!(
        with(&|i| i.shard_counts[1] = 2),
        Err(statement("INIT_TEARDOWN proves exactly one shard"))
    );
    assert_eq!(
        with(&|i| i.shard_counts[2] = 1 << 13),
        Err(statement(
            "the ZERO_WINDOWS shards are more than the ids in [1, 2^29 / h - 1]"
        ))
    );
    assert_eq!(
        with(&|i| i.shard_counts[4] = 0),
        Err(statement("PUBLIC_OUTPUT proves exactly one shard"))
    );
    assert_eq!(
        with(&|i| i.input = vec![0; guest_memory::PUBLIC_PAYLOAD_BYTES as usize + 1]),
        Err(statement("the public input is longer than its window"))
    );
    assert_eq!(
        with(&|i| i.shard_counts[0] = u32::MAX),
        Err(statement("the statement has 2^32 positions or more"))
    );
    assert_eq!(
        with(&|i| i.shard_counts[0] = 4096),
        Err(statement("the statement has more than 2^32 rows"))
    );

    let mut forged = vk.clone();
    forged.identity = identity(4);
    let mut t = s.clone();
    for seg in &mut t {
        seg.identity = forged.identity;
    }
    assert_eq!(
        close_segments(&[], &forged, &inputs, &t),
        Err(closing::KEY_IDENTITY)
    );
    for admitted in [vec![vk.identity], vec![identity(1), vk.identity]] {
        assert_eq!(
            close_segments(&admitted, &vk, &inputs, &s),
            Err(closing::ADMITTED)
        );
    }
}

/// **C2 holds the merge to the key**: segments of another program, or under
/// another key root, all alike so they merge.
#[test]
fn c2_holds_the_merge_to_the_key_s_identity_and_root() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let mut s = four(&vk, &block);
    for seg in &mut s {
        seg.identity = identity(6);
    }
    assert_eq!(close(&[], &vk, &block, &s), Err(closing::IDENTITY));
    let mut s = four(&vk, &block);
    for seg in &mut s {
        seg.kt[7] += Fp::ONE;
    }
    assert_eq!(close(&[], &vk, &block, &s), Err(closing::KT));
}

/// **C3 holds the merge to both ends of the statement**: a first or last
/// batch missing is `RANGE`; a start state not G6's, of another statement's
/// strings among them, is `START`; a start cursor not zero is `ZERO_CURSOR`;
/// an end cursor not the counts with `z_n`, its last id moved either way,
/// is `END_CURSOR`; and challenges G7–G9 do not draw from the end state —
/// another boundary, the layer-1 challenges, a position past the rate — are
/// `GLOB`.
#[test]
fn c3_holds_the_merge_to_both_ends_of_the_statement() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let s = four(&vk, &block);
    let c = |t: &[Segment]| close(&[], &vk, &block, t);

    assert_eq!(c(&s[1..]), Err(closing::RANGE), "the first batch missing");
    assert_eq!(c(&s[..3]), Err(closing::RANGE), "the last batch missing");

    let mut t = s.clone();
    t[0].g_a.lanes[0] += Fp::ONE;
    assert_eq!(c(&t), Err(closing::START), "a start state");
    let mut strings = block.clone();
    strings.public.input = vec![9, 9];
    let strings = reconciled(&vk, strings.public);
    assert_eq!(
        close(&[], &vk, &block, &four(&vk, &strings)),
        Err(closing::START),
        "another statement's strings: G6 moved"
    );
    let mut t = s.clone();
    t[0].w_a[2] += Fp::ONE;
    assert_eq!(c(&t), Err(closing::ZERO_CURSOR), "a start cursor");

    let mut t = s.clone();
    t[3].w_b[0] += Fp::ONE;
    assert_eq!(c(&t), Err(closing::END_CURSOR), "an end cursor");
    for z in [5, 10, 0] {
        let mut inputs = ClosingInputs::of(&block.public);
        inputs.last_zero_window = z;
        assert_eq!(
            close_segments(&[], &vk, &inputs, &s),
            Err(closing::END_CURSOR),
            "z_n = {z}"
        );
    }

    let mut inputs = ClosingInputs::of(&block.public);
    inputs.boundary.pc_ts += 4;
    assert_eq!(
        close_segments(&[], &vk, &inputs, &s),
        Err(closing::GLOB),
        "another boundary"
    );
    let layer_1 = derive_global_phase(&vk, &block.public, 1).unwrap();
    let mut t = s.clone();
    for seg in &mut t {
        seg.glob = layer_1;
    }
    assert_eq!(c(&t), Err(closing::GLOB), "the layer-1 challenges");
    let mut t = s.clone();
    t[3].g_b.at = 9;
    assert_eq!(c(&t), Err(closing::GLOB), "a position past the rate");
}

/// **C4 holds the strings**: the merge carries both digests, and `io` is
/// theirs.
#[test]
fn c4_holds_both_strings_digests_to_the_block_s_io() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let s = four(&vk, &block);
    let c = |t: &[Segment]| close(&[], &vk, &block, t);
    let mut t = s.clone();
    t[2].input = None;
    assert_eq!(c(&t), Err(closing::INPUT));
    let mut t = s.clone();
    t[3].output = None;
    assert_eq!(c(&t), Err(closing::OUTPUT));
    let mut t = s.clone();
    t[2].input = Some(string_digest(tags::PUBLIC_INPUT_STREAM, b"another input"));
    assert_eq!(c(&t), Err(closing::IO), "another input");
    let mut t = s.clone();
    t[3].output = Some(string_digest(
        tags::PUBLIC_INPUT_STREAM,
        &block.public.output,
    ));
    assert_eq!(c(&t), Err(closing::IO), "the output under the input's tag");
}

/// **C5 is step 10b over the merge's products**: a boundary timestamp at
/// `2^38`, `x10` not the exit status and a root moved, each in a statement
/// whose segments are otherwise honest; and products moved, zeroed or
/// exchanged across batches, which only their product reads.
#[test]
fn c5_is_step_10b_over_the_merge_s_products() {
    let vk = vk();
    let block = reconciled(&vk, interleaved());
    let memory = VerifyError::MemoryArgument;

    let mut late = block.clone();
    late.public.boundary.reg_ts[3] = 1 << 38;
    let mut x10 = block.clone();
    x10.public.boundary.reg_values[9] = 1;
    let mut rooted = block.clone();
    rooted.roots[1][1] += Fp2::ONE;
    for (name, b, want) in [
        (
            "a register's timestamp",
            late,
            memory("a boundary timestamp is not below 2^38"),
        ),
        (
            "x10",
            x10,
            memory("x10's final low word is not the exit status"),
        ),
        ("a root", rooted, closing::UNRECONCILED),
    ] {
        let s = four(&vk, &b);
        assert_eq!(close(&[], &vk, &b, &s), Err(want), "{name}");
    }

    let s = four(&vk, &block);
    let c = |t: &[Segment]| close(&[], &vk, &block, t);
    let mut t = s.clone();
    t[1].read += Fp2::ONE;
    assert_eq!(c(&t), Err(closing::UNRECONCILED), "a read product");
    let mut t = s.clone();
    t[0].read = Fp2::ZERO;
    t[0].write = Fp2::ZERO;
    assert_eq!(c(&t), Err(closing::UNRECONCILED), "zero products");
    let mut t = s.clone();
    let read = t[0].read;
    t[0].read = t[3].read;
    t[3].read = read;
    assert_eq!(c(&t), closed(&vk, &block.public), "two reads exchanged");
}

/// **A closing agrees with the statement's own checks**, `verify_block`'s
/// B2 and B5: on the honest statement and tampered ones — a failed run, two
/// init shards, an input past its window, a root moved, a boundary
/// timestamp out of range, `x10` not the exit status, and honest variants
/// of another output and another interleaving — the honest prover's
/// segments at `K` = 3 close exactly when the global phase and step 10b
/// accept, refused with the same class. A statement the global phase
/// refuses has no walk: its closing inputs close the honest statement's
/// segments.
#[test]
fn a_closing_agrees_with_the_statement_s_own_checks() {
    let vk = vk();
    let honest = reconciled(&vk, interleaved());
    let mut cases: Vec<(&str, Block)> = vec![("honest", honest.clone())];
    let mut b = honest.clone();
    b.public.exit_status = 101;
    b.public.boundary.reg_values[9] = 101;
    cases.push(("a failed run", b));
    let mut b = honest.clone();
    b.public.shard_counts[1] = 2;
    cases.push(("two init shards", b));
    let mut b = honest.clone();
    b.public.input = vec![0; guest_memory::PUBLIC_PAYLOAD_BYTES as usize + 1];
    cases.push(("an input past its window", b));
    let mut b = honest.clone();
    b.roots[4][0] += Fp2::ONE;
    cases.push(("a root moved", b));
    let mut b = honest.clone();
    b.public.boundary.pc_ts = 1 << 38;
    cases.push(("the pc's timestamp", b));
    let mut b = honest.clone();
    b.public.boundary.reg_values[9] = 5;
    cases.push(("x10", b));
    let mut p = honest.public.clone();
    p.output = vec![1; 40];
    cases.push(("another output", reconciled(&vk, p)));
    let mut p = interleaved();
    p.order = vec![ZERO, ADD, INIT, PIN, ADD, ZERO, POUT, ADD];
    cases.push(("another interleaving", reconciled(&vk, commitments(p))));

    for (name, b) in &cases {
        let checked = derive_global_phase(&vk, &b.public, 0)
            .and_then(|glob| verify_global_memory_roots(&vk, &glob, &b.public, &b.roots));
        let walked = match derive_global_phase(&vk, &b.public, 0) {
            Ok(_) => b.clone(),
            Err(_) => honest.clone(),
        };
        let s = segments(&vk, &walked, &runs(&walked, 3));
        let closing = close_segments(&[], &vk, &ClosingInputs::of(&b.public), &s);
        assert_eq!(
            closing.is_ok(),
            checked.is_ok(),
            "{name}: closed {closing:?}, checked {checked:?}"
        );
        if let (Err(c), Err(v)) = (&closing, &checked) {
            assert_eq!(
                core::mem::discriminant(c),
                core::mem::discriminant(v),
                "{name}: {c} against {v}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// segment_of_batch
// ---------------------------------------------------------------------------

/// The synthetic key with `prefix` as its setup: the same identity, which
/// digests no setup coefficient.
fn keyed(prefix: &[Fp]) -> VerifyingKey {
    VerifyingKey {
        pcs: Setup(prefix.into()),
        ..vk()
    }
}

fn fp2(rng: &mut test_support::Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// **`segment_of_batch` is step 11 and then the batch's walked segment**
/// (`docs/spec/proof.md` §10.2). The synthetic statement's input window,
/// position 2, gets three `M` columns of `2^12` random entries, committed
/// over the setup prefix its batch reads, and the statement is reconciled;
/// the batch `[2, 3)` is opened by `pcs` in the batch transcript. From the
/// one pass's boundary state at 2, its segment is the walked one, its
/// products its proof's roots, the input's digest and no output's, and its
/// claim the one `verify_opening_batch` returns, which step 12 holds. With
/// the segments of `[0, 2)` and `[3, 4)` it closes the block.
///
/// Its refusals: step 11's — the merge's `s*` moved, the batch moved to
/// `[3, 4)` — then a boundary state at another position, a cursor not its
/// seal's, and a proof short of its roots, `Malformed`.
#[test]
fn segment_of_batch_is_step_11_then_the_batch_s_walked_segment() {
    let mut rng = test_support::Rng::new(0xc105e);
    let position = 2;
    let (start, end) = (position as u32, position as u32 + 1);
    let artifact = vk()
        .circuit(PIN)
        .expect("the public input circuit")
        .artifact
        .clone();
    let shape = opening_shape(&artifact);
    let root = shape.root().expect("a root level");
    let schedule =
        Schedule::new(core::slice::from_ref(&shape), GROUPING).expect("a batch of one plans");
    let prefix = setup_prefix(setup_need(&schedule));
    let vk = keyed(&prefix);

    let n = shape.num_vars;
    let columns: Vec<MultilinearPoly> = (0..shape.columns[0])
        .map(|_| {
            let entries = (0..1usize << n)
                .map(|_| Fp::from_u64(rng.next_u64()))
                .collect();
            MultilinearPoly::new(PolyBacking::Fp(entries))
        })
        .collect();
    let refs: Vec<&MultilinearPoly> = columns.iter().collect();
    let opener = commit(&prefix, &root, &Source::Columns(&refs));
    let mut public = common::statement();
    public.output = vec![7, 7, 7, 1];
    public.memory_commitments[position] = opener.commitment.clone();
    let block = reconciled(&vk, public);
    let public = &block.public;
    let global = derive_global_phase(&vk, public, 0).expect("the statement is the key's");
    let state = states(&vk, public)[position];

    let point: Vec<Fp2> = (0..n).map(|_| fp2(&mut rng)).collect();
    let values: Vec<Fp2> = columns.iter().map(|c| c.evaluate(&point)).collect();
    let digest: Digest = core::array::from_fn(|i| Fp::from_u64(0xc105e + i as u64));
    let claims = ColumnClaims {
        position,
        digest,
        point: point.clone(),
        values: values.clone(),
    };
    let proof = ShardProof {
        family: PIN,
        shard_index: 0,
        ts_window: TRIVIAL_TS_WINDOW,
        global_digest: global.digest,
        witness_commitment: Commitment(vec![]),
        outputs: block.roots[position].to_vec(),
        gkr: GkrProof { layers: vec![] },
    };
    let mut t = batch_transcript(global.digest, start, end, &[digest]);
    let opening = open(
        &mut t,
        &prefix,
        &[ShardOpener {
            commitments: vec![(&opener, Source::Columns(&refs))],
            point: &point,
            values: &values,
        }],
    );
    let batch = OpeningBatch {
        start,
        end,
        opening,
    };
    let shards = core::slice::from_ref(&proof);
    let local = core::slice::from_ref(&claims);

    let (segment, setup) = segment_of_batch(&vk, &global, public, shards, local, &batch, &state)
        .unwrap_or_else(|e| panic!("the batch's segment: {e}"));
    assert_eq!(
        verify_opening_batch(&vk, &global, public, shards, local, &batch),
        Ok(setup),
        "the claim is step 11's"
    );
    assert_eq!(check_setup_claim(&vk, &setup), Ok(()));
    assert_eq!(segment, segments(&vk, &block, &[[start, end]])[0]);
    assert_eq!([segment.read, segment.write], block.roots[position]);
    assert_eq!(
        (segment.input, segment.output),
        (
            Some(string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
            None
        )
    );
    assert_eq!(
        (segment.identity, segment.kt, segment.glob),
        (vk.identity, key_root(&vk), global)
    );

    let mut all = segments(&vk, &block, &[[0, 2]]);
    all.push(segment);
    all.extend(segments(&vk, &block, &[[3, 4]]));
    assert_eq!(close(&[], &vk, &block, &all), closed(&vk, public));

    let mut late = batch.clone();
    late.opening.terminal.merge.s += Fp2::ONE;
    assert_eq!(
        segment_of_batch(&vk, &global, public, shards, local, &late, &state),
        Err(VerifyError::Opening("the merge does not close"))
    );
    let moved = OpeningBatch {
        start: end,
        end: end + 1,
        opening: batch.opening.clone(),
    };
    assert_eq!(
        segment_of_batch(&vk, &global, public, shards, local, &moved, &state),
        Err(VerifyError::Statement(
            "an opening batch's claims are not its shards', in statement order"
        ))
    );
    let elsewhere = states(&vk, public)[position + 1];
    assert_eq!(
        segment_of_batch(&vk, &global, public, shards, local, &batch, &elsewhere),
        Err(VerifyError::Statement(
            "the boundary state is not at the batch's first position"
        ))
    );
    let mut unsealed = state;
    unsealed.cursor.counts[INIT as usize] += 1;
    assert_eq!(
        segment_of_batch(&vk, &global, public, shards, local, &batch, &unsealed),
        Err(VerifyError::Statement(
            "the boundary state's cursor is not its seal's"
        ))
    );
    let rootless = ShardProof {
        outputs: vec![],
        ..proof.clone()
    };
    assert!(matches!(
        segment_of_batch(
            &vk,
            &global,
            public,
            core::slice::from_ref(&rootless),
            local,
            &batch,
            &state
        ),
        Err(VerifyError::Malformed(_))
    ));
}
