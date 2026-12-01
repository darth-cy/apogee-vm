//! Opening batches end to end (`docs/spec/proof.md` §5.1, §5.2, §6): one
//! execution proved as a block of several batches, `verify_block` over it,
//! and every field a batch adds tampered with, each refused with the class
//! §6 names — `Statement` for a cut that is not a partition (B3), `Opening`
//! for an opening moved to another range, order or statement, or changed.
//!
//! `#[ignore]`d with the rest of the proving suites: it proves the add/sub
//! statement twice, which peaks at 3.9 GB each. It needs a block of at least
//! two batches, and the default cut opens the add/sub statement's four shards
//! as one, so it proves them at two shards a batch: `[0, 1)`, `INIT_TEARDOWN`'s
//! shard alone, for the leading window shards end batch 0
//! (`docs/spec/streaming.md` §2), then `[1, 3)` and `[3, 4)`, the output
//! window alone.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::family;
use emulator::GuestIo;
use field::{Fp, Fp2};
use prover::BatchCut;
use verifier::{verify_block, verify_shard, BlockProof, SetupClaim, VerifyError, VerifyingKey};
use verifier_core::wire::Writer;

/// Two shards a batch.
const TWO: BatchCut = BatchCut {
    per: 2,
    ..BatchCut::DEFAULT
};

/// The add/sub statement's block, and the same program's run over an input
/// it never reads: another statement under the same key, with the same shards.
fn proved() -> (VerifyingKey, BlockProof, BlockProof) {
    let setup = common::setup();
    let block = common::streamed_cut(&setup, &common::empty_io(), TWO);
    let other = common::streamed_cut(
        &setup,
        &GuestIo {
            input: vec![1, 2, 3],
            advice: Vec::new(),
        },
        TWO,
    );
    (setup.vk.clone(), block, other)
}

fn ranges(b: &BlockProof) -> Vec<[u32; 2]> {
    b.openings.iter().map(|o| [o.start, o.end]).collect()
}

/// Where batch `i`'s opening starts in `b.to_bytes()`, and its length.
fn opening_at(b: &BlockProof, i: usize) -> (usize, usize) {
    let opening_len = |j: usize| {
        let mut w = Writer::new();
        verifier_core::write_opening(&mut w, &b.openings[j].opening);
        w.bytes.len()
    };
    let mut head = Writer::new();
    head.bytes(&b.config.to_bytes());
    head.bytes(&b.statement.to_bytes());
    head.count(b.shards.len());
    for p in &b.shards {
        head.bytes(&p.to_bytes());
    }
    let before: usize = (0..i).map(|j| 12 + opening_len(j)).sum();
    (head.bytes.len() + 4 + before + 12, opening_len(i))
}

/// The batch holding statement position `p`.
fn batch_of(b: &BlockProof, p: u32) -> usize {
    b.openings
        .iter()
        .position(|o| o.start <= p && p < o.end)
        .expect("a partition covers every shard")
}

#[test]
#[ignore = "proves the add/sub statement twice, 3.9 GB each"]
fn a_block_of_several_batches_verifies_and_binds_every_batch_field() {
    let (vk, block, other) = proved();
    let public = block.statement();
    let n = block.openings.len();
    assert!(
        n >= 2,
        "this suite needs a block of at least two batches: {:?}",
        ranges(&block)
    );
    let verify = |b: &BlockProof| verify_block(&vk, b, public, 0);
    type Answer = Result<Vec<SetupClaim>, VerifyError>;
    let is_statement = |r: Answer| matches!(r, Err(VerifyError::Statement(_)));
    let is_opening = |r: Answer| matches!(r, Err(VerifyError::Opening(_)));

    // The honest blocks verify, through their bytes too, and the other
    // statement's is cut alike: one setup claim a batch, each held.
    let claims = verify(&block).unwrap_or_else(|e| panic!("the block verifies: {e}"));
    assert_eq!(claims.len(), n, "one setup claim a batch");
    let bytes = block.to_bytes();
    assert_eq!(BlockProof::from_bytes(&bytes).as_ref(), Ok(&block));
    assert_eq!(
        verify_block(&vk, &other, other.statement(), 0).map(|c| c.len()),
        Ok(n)
    );
    assert_eq!(ranges(&other), ranges(&block));
    // A batch of one shard is what `verify_shard` opens, and its answer is
    // that batch's setup claim.
    for (i, o) in block.openings.iter().enumerate() {
        if o.end - o.start == 1 {
            let shard = &block.shards[o.start as usize];
            assert_eq!(
                verify_shard(&vk, shard, &o.opening, public, 0),
                Ok(claims[i])
            );
        }
    }

    // A batch's `start` or `end` moved alone: no partition, refused at B3
    // and at decode.
    for i in 0..n {
        for delta in [-1i64, 1] {
            for end in [false, true] {
                let mut b = block.clone();
                let o = &mut b.openings[i];
                let bound = if end { &mut o.end } else { &mut o.start };
                let Ok(moved) = u32::try_from(*bound as i64 + delta) else {
                    continue;
                };
                *bound = moved;
                assert!(is_statement(verify(&b)), "batch {i}, end {end}, {delta}");
                assert!(BlockProof::from_bytes(&b.to_bytes()).is_err());
            }
        }
    }
    // A batch dropped, duplicated, or two reordered; two shards swapped.
    let mut b = block.clone();
    b.openings.remove(n - 1);
    assert!(is_statement(verify(&b)), "a batch dropped");
    let mut b = block.clone();
    b.openings.insert(1, b.openings[0].clone());
    assert!(is_statement(verify(&b)), "a batch duplicated");
    let mut b = block.clone();
    b.openings.swap(0, 1);
    assert!(is_statement(verify(&b)), "two batches reordered");
    let mut b = block.clone();
    b.shards.swap(0, 1);
    assert!(is_statement(verify(&b)), "two shards swapped");

    // The boundary between batches 0 and 1 moved, every opening kept where it
    // was — or, for two batches of one shard, the two made one under the
    // first's opening: still a partition, and O1 absorbs `a` and `b`.
    let mut b = block.clone();
    let [first, second] = [0, 1].map(|i| b.openings[i].end - b.openings[i].start);
    if second > 1 {
        b.openings[0].end += 1;
        b.openings[1].start += 1;
    } else if first > 1 {
        b.openings[0].end -= 1;
        b.openings[1].start -= 1;
    } else {
        b.openings[0].end = b.openings[1].end;
        b.openings.remove(1);
    }
    assert_eq!(b.shape(), Ok(()));
    assert!(is_opening(verify(&b)), "a boundary moved: {:?}", ranges(&b));

    // Two batches of one length, their openings swapped.
    let len = |i: usize| block.openings[i].end - block.openings[i].start;
    let (i, j) = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .find(|&(i, j)| len(i) == len(j))
        .expect("two batches of one length");
    let mut b = block.clone();
    let opening = b.openings[i].opening.clone();
    b.openings[i].opening = b.openings[j].opening.clone();
    b.openings[j].opening = opening;
    assert!(
        is_opening(verify(&b)),
        "batches {i} and {j} swapped openings"
    );

    // Each batch's opening replaced by the same range's from the other
    // statement's block: O1 absorbs the global digest. But a batch of the
    // output window alone, `[3, 4)` here, may be the same opening in both
    // blocks: neither run writes an output, so the window's committed columns
    // are zero in both, and an opening of zero columns may be the same bytes
    // whatever its transcript — a proof of this block's claims, zero at any
    // point, as of the other's. Every other batch's opening is the other
    // statement's own.
    for (i, o) in block.openings.iter().enumerate() {
        let shards = &block.shards[o.start as usize..o.end as usize];
        let zero = shards.iter().all(|s| s.family == family::PUBLIC_OUTPUT);
        let same = other.openings[i].opening == o.opening;
        assert!(
            zero || !same,
            "batch {i}: only the output window's may be the same in both"
        );
        if !same {
            let mut b = block.clone();
            b.openings[i].opening = other.openings[i].opening.clone();
            assert!(is_opening(verify(&b)), "batch {i} from another statement");
        }
    }

    // A lane of an opening changed in memory, and a byte of it on the wire.
    for i in 0..n {
        let mut b = block.clone();
        b.openings[i].opening.terminal.quotients[0][0] += Fp::ONE;
        assert!(is_opening(verify(&b)), "batch {i}'s terminal quotient");
        let mut b = block.clone();
        b.openings[i].opening.folds[0].value += Fp2::ONE;
        assert!(is_opening(verify(&b)), "batch {i}'s first fold's value");

        let (at, size) = opening_at(&block, i);
        for k in (0..size).step_by(size.div_ceil(16)) {
            let mut flipped = bytes.clone();
            flipped[at + k] ^= 0x10;
            if let Ok(b) = BlockProof::from_bytes(&flipped) {
                assert!(is_opening(verify(&b)), "batch {i}'s byte {k} flipped");
            }
        }
    }

    // The add/sub shard (position 1) broken in its GKR proof and its batch's
    // opening broken too: the shard's `Constraint`, for B6 checks a batch's
    // shards before its opening. And the first batch's opening broken with
    // the last shard: `Opening`, for B6 checks the batches in order.
    let mut b = block.clone();
    b.shards[1].gkr.layers[0].final_evals[0] += Fp2::ONE;
    b.openings[batch_of(&block, 1)].opening.terminal.quotients[0][0] += Fp::ONE;
    assert!(
        matches!(verify(&b), Err(VerifyError::Constraint { .. })),
        "{:?}",
        verify(&b)
    );
    let last = block.shards.len() - 1;
    assert_ne!(batch_of(&block, 0), batch_of(&block, last as u32));
    let mut b = block.clone();
    b.openings[0].opening.terminal.quotients[0][0] += Fp::ONE;
    b.shards[last].gkr.layers[0].final_evals[0] += Fp2::ONE;
    assert!(is_opening(verify(&b)), "{:?}", verify(&b));
}
