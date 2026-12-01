//! Opening batches end to end (`docs/spec/proof.md` §5.1, §5.2, §6): one
//! execution proved as a block of several batches, `verify_block` over it,
//! and every field a batch adds tampered with, each refused with the class
//! §6 names — `Statement` for a cut that is not a partition (B3), `Opening`
//! for an opening moved to another range, order or statement, or changed.
//! And each batch's setup claim (steps 11 and 12, B6 and B7): returned by
//! its opening unchecked, the same under any key, and refused at step 12
//! alone under a key whose setup the block was not proved over. And the
//! reference proof's seven bit-flipped copies, one bit of each message stage
//! B adds to an opening, each refused as `Opening`.
//!
//! `#[ignore]`d with the rest of the proving suites: the first test proves
//! the add/sub statement twice, which peaks at 3.9 GB each. It needs a block
//! of at least two batches, and the default cut opens the add/sub statement's
//! four shards as one, so it proves them at two shards a batch: `[0, 1)`,
//! `INIT_TEARDOWN`'s shard alone, for the leading window shards end batch 0
//! (`docs/spec/streaming.md` §2), then `[1, 3)` and `[3, 4)`, the output
//! window alone. The second proves it once, at one shard a batch. The third
//! reads the dev server's reference proof from the archive
//! `APOGEE_REFERENCE_PROOF` names, or else proves the add/sub statement once
//! at the default cut.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;

use constants::family;
use emulator::GuestIo;
use field::{Fp, Fp2};
use pcs_verify::proof::Profile;
use pcs_verify::verify::recode;
use pcs_verify::{Schedule, Shape, GROUPING};
use prover::BatchCut;
use verifier::{verify_block, verify_shard, BlockProof, SetupClaim, VerifyError, VerifyingKey};
use verifier_core::wire::Writer;
use verifier_core::{
    check_setup_claim, derive_global_phase, opening_shape, verify_global_memory,
    verify_opening_batch, verify_shard_local, BatchShape, ColumnClaims, Kind, Response, Setup,
};

/// Step 12's refusal.
const FALSE: VerifyError = VerifyError::Opening("the setup claim does not hold");

/// The merge's refusal of an `s*` it does not close on, at step 11.
const UNCLOSED: VerifyError = VerifyError::Opening("the merge does not close");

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
        // The merged claim's `s*`: refused at the merge, step 11, not at B7.
        let mut b = block.clone();
        b.openings[i].opening.terminal.merge.s += Fp2::ONE;
        assert_eq!(verify(&b), Err(UNCLOSED), "batch {i}'s s*");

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

/// `vk` with its setup's first coefficient moved: a key whose setup is not the
/// one the block was proved over, the identity and everything else kept.
/// Nothing but step 12 reads the setup.
fn moved_setup(vk: &VerifyingKey) -> VerifyingKey {
    let mut prefix = vk.pcs.0.to_vec();
    prefix[0] += Fp::ONE;
    VerifyingKey {
        pcs: Setup(prefix.into()),
        ..vk.clone()
    }
}

/// **A false setup claim is refused at step 12, and nowhere before**
/// (`docs/spec/proof.md` §6, steps 11 and 12, B6 and B7). The add/sub
/// statement, proved at one shard a batch, is checked under a key whose setup
/// has one coefficient moved. Nothing but step 12 reads the setup, so under
/// that key the global phase is the same, every shard passes steps 4–10c,
/// step 10b passes, and every opening passes step 11 with the claim it has
/// under the block's own key: a claim true over the setup the block was
/// proved over and false over the moved one. `verify_block` refuses the
/// block at B7 and `verify_shard` each shard at step 12, both `Opening`;
/// under the block's own key both accept, answering with the claims
/// `verify_opening_batch` returned, in batch order.
///
/// And step 12 comes last. The last batch's merge with its `s*` moved is
/// refused at that batch's opening under either key: B7 runs once every batch
/// has opened, so batch 0's false claim is never what refuses the block, and
/// `verify_shard` answers at step 11. A statement whose last shard's read root
/// moved — a root no challenge absorbs and no other shard's step 10a reads —
/// fails step 10b, and `verify_shard` of the first shard answers
/// `MemoryArgument` under either key: 10b before 12.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn a_false_setup_claim_is_refused_at_step_12_and_nowhere_before() {
    let setup = common::setup();
    let block = common::streamed_cut(&setup, &common::empty_io(), common::ALONE);
    let (vk, public) = (&setup.vk, block.statement());
    let moved = moved_setup(vk);
    let n = block.openings.len();
    assert_eq!(n, block.shards.len(), "one shard a batch");

    // Steps 0–11 batch by batch, under either key: one claim a batch, true
    // over the block's setup and false over the moved one.
    let global = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    assert_eq!(derive_global_phase(&moved, public, 0), Ok(global));
    let mut claims: Vec<SetupClaim> = Vec::with_capacity(n);
    for o in &block.openings {
        let shards = &block.shards[o.start as usize..o.end as usize];
        let local = shards
            .iter()
            .map(|s| verify_shard_local(&moved, &global, s, public))
            .collect::<Result<Vec<ColumnClaims>, _>>()
            .unwrap_or_else(|e| panic!("steps 4–10c read no setup: {e}"));
        let claim = verify_opening_batch(vk, &global, public, shards, &local, o)
            .unwrap_or_else(|e| panic!("step 11 of [{}, {}): {e}", o.start, o.end));
        assert_eq!(
            verify_opening_batch(&moved, &global, public, shards, &local, o),
            Ok(claim),
            "step 11 of [{}, {}) reads no setup",
            o.start,
            o.end
        );
        assert_eq!(check_setup_claim(vk, &claim), Ok(()));
        assert_eq!(check_setup_claim(&moved, &claim), Err(FALSE));
        claims.push(claim);
    }
    assert_eq!(verify_global_memory(&moved, &global, public), Ok(()));

    // The entry points: accepted under the block's key, with those claims;
    // refused at step 12 under the moved one.
    assert_eq!(verify_block(vk, &block, public, 0), Ok(claims.clone()));
    assert_eq!(verify_block(&moved, &block, public, 0), Err(FALSE));
    for (o, claim) in block.openings.iter().zip(&claims) {
        let shard = &block.shards[o.start as usize];
        assert_eq!(verify_shard(vk, shard, &o.opening, public, 0), Ok(*claim));
        assert_eq!(
            verify_shard(&moved, shard, &o.opening, public, 0),
            Err(FALSE)
        );
    }

    // B7 after every batch's B6, step 12 after 11: the last batch's `s*`
    // moved is refused at its opening under either key.
    let mut late = block.clone();
    late.openings[n - 1].opening.terminal.merge.s += Fp2::ONE;
    let o = &late.openings[n - 1];
    let last = &late.shards[o.start as usize];
    for key in [vk, &moved] {
        assert_eq!(verify_block(key, &late, public, 0), Err(UNCLOSED));
        assert_eq!(
            verify_shard(key, last, &o.opening, public, 0),
            Err(UNCLOSED)
        );
    }

    // Step 12 after 10b: the last shard's read root moved, which moves no
    // challenge and which the first shard's step 10a does not read.
    let mut rooted = public.clone();
    rooted.memory_roots[n - 1][0] += Fp2::ONE;
    let unreconciled = VerifyError::MemoryArgument("the statement's roots do not reconcile");
    for key in [vk, &moved] {
        assert_eq!(
            verify_shard(
                key,
                &block.shards[0],
                &block.openings[0].opening,
                &rooted,
                0
            ),
            Err(unreconciled)
        );
    }
}

/// The block the seven copies are made from, and its key: the dev server's
/// reference proof when `APOGEE_REFERENCE_PROOF` names its archive as
/// `<directory>/<stem>` (`verifier::proof_archive`, which every proving run
/// writes), and otherwise the add/sub statement's, proved here at the
/// default cut.
fn reference() -> (VerifyingKey, BlockProof) {
    let Ok(path) = std::env::var("APOGEE_REFERENCE_PROOF") else {
        let setup = common::setup();
        let block = common::streamed(&setup, &common::empty_io());
        return (setup.vk.clone(), block);
    };
    let path = Path::new(&path);
    let dir = path
        .parent()
        .expect("APOGEE_REFERENCE_PROOF is <directory>/<stem>");
    let stem = path
        .file_name()
        .and_then(|s| s.to_str())
        .expect("APOGEE_REFERENCE_PROOF is <directory>/<stem>");
    let (vk, _, public, block) =
        verifier::proof_archive::read_proof(dir, stem).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(&public, block.statement(), "the archive's statement");
    (vk, block)
}

/// **The reference proof's seven bit-flipped copies are each refused**
/// (`docs/spec/proof.md` §6, §9; `docs/spec/pcs.md` §4.1, §7.2, §7.3): one
/// bit flipped on the wire in each of the seven messages stage B adds to an
/// opening — batch 0's first fold's `σ_S`, the first value of its scan's first
/// round, and its `s`; the response's first lane; the terminal's first
/// quotient coefficient; the first value of the merge's first round; and
/// `s*`. Batch 0's response is carried in lanes, the node profile, which
/// verifies as the native one does, to the same claims (R7). The bit is the
/// low one of the message's first byte, so each copy decodes, to another
/// opening, and `verify_block` refuses it as `Opening`, never by a panic.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB, unless APOGEE_REFERENCE_PROOF names a proof archive"]
fn the_reference_proofs_seven_bit_flipped_copies_are_refused() {
    let (vk, block) = reference();
    let public = block.statement();
    let verify = |b: &BlockProof| verify_block(&vk, b, public, 0);
    let claims = verify(&block).unwrap_or_else(|e| panic!("the reference proof verifies: {e}"));

    // Batch 0's response in lanes, under the batch's schedule.
    let mut node = block.clone();
    let o = &node.openings[0];
    let shapes: Vec<Shape> = node.shards[o.start as usize..o.end as usize]
        .iter()
        .map(|p| {
            let circuit = vk.circuit(p.family).expect("a family of the key");
            opening_shape(&circuit.artifact)
        })
        .collect();
    let s = Schedule::new(&shapes, GROUPING).expect("a table plans the batch");
    let terminal = &mut node.openings[0].opening.terminal;
    terminal.response =
        recode(&s.terminal, &terminal.response, Profile::Node).expect("an honest response");
    assert_eq!(verify(&node), Ok(claims), "the node profile");

    // Each message's first byte: its value's, first met in batch 0's
    // opening, the seven in wire order.
    let bytes = node.to_bytes();
    let (start, len) = opening_at(&node, 0);
    let opening = &node.openings[0].opening;
    let (fold, t) = (&opening.folds[0], &opening.terminal);
    let Response::Lanes(lanes) = &t.response else {
        unreachable!("recoded to lanes")
    };
    let at = |value: &[u8]| {
        let within = bytes[start..start + len]
            .windows(value.len())
            .position(|w| w == value)
            .expect("a message of the opening");
        start + within
    };
    let seven = [
        ("σ_S", at(&fold.setup.sigma.to_bytes())),
        (
            "a scan round's value",
            at(&fold.setup.rounds[0][0].to_bytes()),
        ),
        ("s", at(&fold.setup.s.to_bytes())),
        ("a lane", at(&lanes[0].to_bytes())),
        (
            "a quotient's coefficient",
            at(&t.quotients[0][0].to_bytes()),
        ),
        (
            "a merge round's value",
            at(&t.merge.rounds[0][0].to_bytes()),
        ),
        ("s*", at(&t.merge.s.to_bytes())),
    ];
    for pair in seven.windows(2) {
        assert!(pair[0].1 < pair[1].1, "{} before {}", pair[0].0, pair[1].0);
    }
    for (name, byte) in seven {
        let mut flipped = bytes.clone();
        flipped[byte] ^= 1;
        let copy = BlockProof::from_bytes(&flipped)
            .unwrap_or_else(|e| panic!("{name}: the copy decodes: {e}"));
        assert_ne!(copy.openings[0], node.openings[0], "{name}");
        let got = catch_unwind(AssertUnwindSafe(|| verify(&copy)));
        assert!(
            matches!(got, Ok(Err(VerifyError::Opening(_)))),
            "{name}: {got:?}"
        );
    }
}

/// The add/sub statement's kinds, and its block proved under a menu of one
/// shape, those kinds and a second of its last kind after them, so its one
/// batch is opened with the shape's last position padded
/// (`docs/spec/proof.md` §5.3, `docs/spec/streaming.md` §2).
fn padded() -> (VerifyingKey, BlockProof, Vec<Kind>) {
    let setup = common::setup();
    let archive = common::archive(&setup.program);
    let counts = prover::statement_inputs(&setup, &archive)
        .expect("the statement")
        .shard_counts;
    let mut shape = setup.statement_kinds(&counts);
    shape.push(*shape.last().expect("a shard"));
    let cut = BatchCut::for_leaf(vec![shape.clone()], BatchCut::DEFAULT);
    let block = common::streamed_cut(&setup, &common::empty_io(), cut);
    (setup.vk.clone(), block, shape)
}

/// **A padded batch verifies** (`docs/spec/proof.md` §5.3): the add/sub
/// statement cut by a menu whose one shape has a position more than its
/// shards is one batch, its last position a padding shard, and the block
/// verifies with one setup claim and reads back from its bytes.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn a_padded_batch_verifies() {
    let (vk, block, shape) = padded();
    assert_eq!(block.openings.len(), 1);
    let opened = block.openings[0]
        .shape
        .as_ref()
        .expect("opened under the menu's shape");
    assert_eq!(opened.kinds, shape);
    let mut mask = vec![true; shape.len()];
    mask[shape.len() - 1] = false;
    assert_eq!(opened.mask, mask, "the last position padded");
    assert_eq!(
        verify_block(&vk, &block, block.statement(), 0).map(|c| c.len()),
        Ok(1)
    );
    assert_eq!(BlockProof::from_bytes(&block.to_bytes()), Ok(block));
}

/// **Every position, mask bit and shape field is bound** (`docs/spec/proof.md`
/// §5.2, §5.3): the padded block with its padding moved to the other position
/// of its kind, its padding kind's `v`, `|M|`, `|W|` or `|S|` moved, a
/// padding position added, its shape dropped, or its shape replaced by its
/// shards' alone — each still embedding its batch — is refused at its opening,
/// O2a having moved; a mask bit flipped or a marked kind moved no longer
/// embeds it and is refused at B3.
#[test]
#[ignore = "proves the add/sub statement, 3.9 GB"]
fn every_position_mask_bit_and_shape_field_is_bound() {
    let (vk, block, shape) = padded();
    let g = shape.len();
    let with = |change: &dyn Fn(&mut Option<BatchShape>)| {
        let mut b = block.clone();
        change(&mut b.openings[0].shape);
        verify_block(&vk, &b, b.statement(), 0)
    };
    let opening =
        |r: Result<Vec<SetupClaim>, VerifyError>| matches!(r, Err(VerifyError::Opening(_)));
    let statement =
        |r: Result<Vec<SetupClaim>, VerifyError>| matches!(r, Err(VerifyError::Statement(_)));

    // The padding at the other position of its kind: the shards' kinds are
    // the marked ones still.
    assert!(opening(with(&|s| {
        let s = s.as_mut().unwrap();
        s.mask[g - 2] = false;
        s.mask[g - 1] = true;
    })));
    for field in 0..4 {
        assert!(
            opening(with(&|s| {
                let k = &mut s.as_mut().unwrap().kinds[g - 1];
                match field {
                    0 => k.num_vars += 1,
                    f => k.columns[f - 1] += 1,
                }
            })),
            "padding kind field {field}"
        );
    }
    assert!(opening(with(&|s| {
        let s = s.as_mut().unwrap();
        s.kinds.push(shape[0]);
        s.mask.push(false);
    })));
    assert!(opening(with(&|s| *s = None)));
    assert!(opening(with(&|s| {
        *s = Some(BatchShape::whole(shape[..g - 1].to_vec()));
    })));

    // No longer embedding the batch: B3.
    for at in [0, g - 2, g - 1] {
        assert!(
            statement(with(&|s| {
                let s = s.as_mut().unwrap();
                s.mask[at] = !s.mask[at];
            })),
            "mask bit {at}"
        );
    }
    for field in 0..4 {
        assert!(
            statement(with(&|s| {
                let k = &mut s.as_mut().unwrap().kinds[0];
                match field {
                    0 => k.num_vars += 1,
                    f => k.columns[f - 1] += 1,
                }
            })),
            "marked kind field {field}"
        );
    }
}

/// **A block no shape of the menu fits is refused after pass 1**
/// (`docs/spec/streaming.md` §2): under a menu of no shape, and under one
/// whose one shape lacks the statement's first kind, the prover answers
/// `ProverError::Menu` at position 0, naming its kind, before any shard is
/// proved.
#[test]
#[ignore = "runs the add/sub statement's pass 1"]
fn a_block_no_shape_fits_is_refused() {
    let setup = common::setup();
    let archive = common::archive(&setup.program);
    let counts = prover::statement_inputs(&setup, &archive)
        .expect("the statement")
        .shard_counts;
    let kinds = setup.statement_kinds(&counts);
    let without_first: Vec<Kind> = kinds.iter().copied().filter(|k| *k != kinds[0]).collect();
    for menu in [Vec::new(), vec![without_first]] {
        let cut = BatchCut::for_leaf(menu, BatchCut::DEFAULT);
        let refused = prover::prove_block_streaming_batched(
            &setup,
            &common::empty_io(),
            common::IN_FLIGHT,
            cut,
            0,
        )
        .map(|_| ());
        assert_eq!(
            refused,
            Err(prover::ProverError::Menu {
                position: 0,
                kind: kinds[0]
            })
        );
    }
}
