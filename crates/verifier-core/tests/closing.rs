//! Segments and closing (`docs/spec/proof.md` §10.2, §10.3), natively. The
//! synthetic statement, its roots set to reconcile, is cut into batches and
//! each batch's segment made by hand, as an honest leaf lists it: every cut
//! closes to the block's claim, and each of C1 to C5 refuses what it alone
//! stands for, in order. `segment_of_batch` is held to the same hand-made
//! segment over a real opening of one batch, the public input window's, and
//! refuses what step 11 refuses. Light: no shard is proved.
//!
//! These are the fixed statement order's segments and closing, which the
//! K-shard stage 4 replaces with segments carrying the global sponge, the
//! cursor and the key root (`docs/spec/proof.md` §10). The statement lists no
//! roots now: each position's are its proof's, which [`Rooted`] carries
//! beside the statement for the old record chain and closing to read.

mod common;

use common::{vk, wide_block, PIN, POUT};
use constants::{guest_memory, transcript_tags as tags};
use field::{Fp, Fp2};
use gkr_verify::boundary_factors;
use pcs::sample::setup_prefix;
use pcs::{commit, open, setup_need, Schedule, ShardOpener, Source, GROUPING};
use poly::{MultilinearPoly, PolyBacking};
use transcript::{io_digest, Digest};
use verifier_core::node::closing;
use verifier_core::{
    batch_transcript, check_setup_claim, derive_global_phase, memory_slots, opening_shape,
    statement_shards, string_digest, verify_opening_batch, BlockClaim, ColumnClaims, Commitment,
    GkrProof, GlobalChallenges, OpeningBatch, ProgramIdentity, PublicInputs, Segment, Setup,
    SetupClaim, ShardProof, VerifyError, VerifyingKey, TRIVIAL_TS_WINDOW, ZERO_DIGEST,
};

/// A statement and its positions' roots, each its shard proof's first two
/// outputs, which the statement no longer lists: what the old record chain
/// and closing read beside it. It reads as the statement it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rooted {
    public: PublicInputs,
    memory_roots: Vec<[Fp2; 2]>,
}

impl std::ops::Deref for Rooted {
    type Target = PublicInputs;
    fn deref(&self) -> &PublicInputs {
        &self.public
    }
}

impl std::ops::DerefMut for Rooted {
    fn deref_mut(&mut self) -> &mut PublicInputs {
        &mut self.public
    }
}

/// A block's statement, its roots its proofs'.
fn rooted(block: &verifier_core::BlockProof) -> Rooted {
    Rooted {
        public: block.statement.clone(),
        memory_roots: block
            .shards
            .iter()
            .map(|p| [p.outputs[0], p.outputs[1]])
            .collect(),
    }
}

/// The synthetic statement, its roots the synthetic block's.
fn statement() -> Rooted {
    rooted(&common::block(&[[0, 4]]))
}

/// `verifier_core::close_segments` over a statement and its roots.
fn close_segments(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    public: &Rooted,
    segments: &[Segment],
) -> Result<BlockClaim, VerifyError> {
    verifier_core::close_segments(admitted, vk, &public.public, &public.memory_roots, segments)
}

/// `verifier_core::record_chain` over a statement and its roots.
fn record_chain(vk: &VerifyingKey, public: &Rooted) -> Vec<Digest> {
    verifier_core::record_chain(vk, &public.public, &public.memory_roots)
}

/// `verifier_core::segment_of_batch` over a statement and its roots.
fn segment_of_batch(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &Rooted,
    shards: &[ShardProof],
    claims: &[ColumnClaims],
    batch: &OpeningBatch,
) -> Result<(Segment, SetupClaim), VerifyError> {
    verifier_core::segment_of_batch(
        vk,
        global,
        &public.public,
        &public.memory_roots,
        shards,
        claims,
        batch,
    )
}

/// Step 10b over a statement's roots, as `verify_block` runs it over its
/// proofs' (B5): stand-in proofs carrying the roots and nothing else.
fn verify_global_memory(
    vk: &VerifyingKey,
    global: &GlobalChallenges,
    public: &Rooted,
) -> Result<(), VerifyError> {
    let proofs: Vec<ShardProof> = public
        .memory_roots
        .iter()
        .map(|r| ShardProof {
            family: 0,
            shard_index: 0,
            ts_window: TRIVIAL_TS_WINDOW,
            global_digest: global.digest,
            witness_commitment: Commitment(vec![]),
            outputs: r.to_vec(),
            gkr: GkrProof { layers: vec![] },
        })
        .collect();
    verifier_core::verify_global_memory(vk, global, &public.public, &proofs)
}

/// Eight distinct nonzero lanes, apart for every seed.
fn identity(seed: u64) -> ProgramIdentity {
    ProgramIdentity(core::array::from_fn(|i| {
        Fp::from_u64(100 * seed + i as u64 + 1)
    }))
}

/// `public` with its last position's write root set so that its roots
/// reconcile under `vk` (`docs/spec/memory.md` §4.2). No challenge absorbs a
/// root, so the factors do not move with it.
fn reconciled(vk: &VerifyingKey, mut public: Rooted) -> Rooted {
    let glob = derive_global_phase(vk, &public, 0).expect("the statement is the key's");
    let (w_b, r_b) = boundary_factors(&memory_slots(&glob.memory), vk.entry_pc, &public.boundary);
    let n = public.memory_roots.len();
    let read = public.memory_roots.iter().fold(r_b, |p, r| p * r[0]);
    let write = public.memory_roots[..n - 1]
        .iter()
        .fold(w_b, |p, r| p * r[1]);
    public.memory_roots[n - 1][1] = read * write.inverse().expect("a nonzero product");
    assert_eq!(verify_global_memory(vk, &glob, &public), Ok(()));
    public
}

/// The segments of `ranges` of `public` under `vk`, made by hand as honest
/// leaves list them (`docs/spec/proof.md` §10.2): the key's identity, the
/// statement's challenges at layer 0, the record chain at each end, the
/// products of the range's roots, and a string's digest where the range holds
/// its window.
fn segments(vk: &VerifyingKey, public: &Rooted, ranges: &[[u32; 2]]) -> Vec<Segment> {
    let glob = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let chain = record_chain(vk, public);
    let shards = statement_shards(&vk.config, public);
    ranges
        .iter()
        .map(|&[a, b]| {
            let (a_, b_) = (a as usize, b as usize);
            let roots = &public.memory_roots[a_..b_];
            let holds = |f: u32| shards[a_..b_].iter().any(|(g, _)| *g == f);
            Segment {
                identity: vk.identity,
                glob,
                a,
                b,
                chain_a: chain[a_],
                chain_b: chain[b_],
                read: roots.iter().fold(Fp2::ONE, |p, r| p * r[0]),
                write: roots.iter().fold(Fp2::ONE, |p, r| p * r[1]),
                input: holds(PIN).then(|| string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
                output: holds(POUT)
                    .then(|| string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
            }
        })
        .collect()
}

/// The block claim of `public` under `vk`.
fn claim(vk: &VerifyingKey, public: &PublicInputs) -> BlockClaim {
    BlockClaim {
        identity: vk.identity,
        io: io_digest(&public.input, &public.output),
    }
}

/// The synthetic statement with an output, reconciled: four positions,
/// `INIT_TEARDOWN`, add/sub, the input window and the output window.
fn small(vk: &VerifyingKey) -> Rooted {
    let mut public = statement();
    public.output = vec![7, 7, 7, 1];
    reconciled(vk, public)
}

/// Its three batches: the init window alone, add/sub and the input window,
/// the output window alone.
const THREE: [[u32; 2]; 3] = [[0, 1], [1, 3], [3, 4]];

/// A change to a list of segments.
type Tamper = Box<dyn Fn(&mut Vec<Segment>)>;

// ---------------------------------------------------------------------------
// Honest closings
// ---------------------------------------------------------------------------

/// **Every cut of an honest block closes to its claim**, `(identity,
/// io_digest(input, output))`, in a node admitting nothing or other programs:
/// the synthetic statement in one batch, in four of one shard and in
/// others, and a statement of nine add/sub shards — twelve positions — cut
/// so that one batch holds both public windows, so that each window is alone,
/// and into twelve batches.
#[test]
fn every_cut_of_an_honest_block_closes_to_its_claim() {
    let vk = vk();
    let others = [identity(1), identity(2), identity(3)];
    let public = small(&vk);
    let cuts: [&[[u32; 2]]; 5] = [
        &[[0, 4]],
        &THREE,
        &[[0, 1], [1, 2], [2, 3], [3, 4]],
        &[[0, 2], [2, 4]],
        &[[0, 3], [3, 4]],
    ];
    for ranges in cuts {
        let s = segments(&vk, &public, ranges);
        let lists: [&[ProgramIdentity]; 2] = [&[], &others];
        for admitted in lists {
            assert_eq!(
                close_segments(admitted, &vk, &public, &s),
                Ok(claim(&vk, &public)),
                "{ranges:?}"
            );
        }
    }

    let mut wide = rooted(&wide_block(9, &[]));
    wide.output = vec![3; 100];
    let wide = reconciled(&vk, wide);
    let twelve: Vec<[u32; 2]> = (0..12).map(|i| [i, i + 1]).collect();
    let cuts: [&[[u32; 2]]; 4] = [
        &[[0, 5], [5, 10], [10, 12]],
        &[[0, 1], [1, 10], [10, 11], [11, 12]],
        &[[0, 12]],
        &twelve,
    ];
    for ranges in cuts {
        let s = segments(&vk, &wide, ranges);
        assert_eq!(
            close_segments(&others, &vk, &wide, &s),
            Ok(claim(&vk, &wide)),
            "{ranges:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// C1
// ---------------------------------------------------------------------------

/// **C1 is B2's checks at layer 0, the identity recomputed, and admission**
/// (`docs/spec/proof.md` §10.3). With honest segments: a failed run's
/// statement is `NonzeroExit` before anything else; a second init shard, an
/// input past its window and a root pair short are `derive_global_phase`'s
/// refusals; a key whose identity is not its contents' digest is refused,
/// for G5 absorbed it; and the block's identity admitted by the closing node,
/// in any slot, is refused: no recursion program is accepted at layer 0.
#[test]
fn c1_is_the_global_phase_at_layer_0_the_identity_recomputed_and_not_admitted() {
    let vk = vk();
    let public = small(&vk);
    let s = segments(&vk, &public, &THREE);

    let mut failed = public.clone();
    failed.exit_status = 101;
    failed.boundary.reg_values[9] = 101;
    assert_eq!(
        close_segments(&[vk.identity], &vk, &failed, &s),
        Err(VerifyError::NonzeroExit { status: 101 }),
        "step 0 first, even for an admitted identity"
    );

    let statement = VerifyError::Statement;
    let mut two = public.clone();
    // Config order: ADD, INIT, ZERO, PIN, POUT, ADV.
    two.shard_counts[1] = 2;
    let mut long = public.clone();
    long.input = vec![0; guest_memory::PUBLIC_PAYLOAD_BYTES as usize + 1];
    let mut short = public.clone();
    short.memory_roots.pop();
    for (name, p, want) in [
        (
            "two init shards",
            two,
            statement("INIT_TEARDOWN proves exactly one shard"),
        ),
        (
            "a long input",
            long,
            statement("the public input is longer than its window"),
        ),
        (
            "a root pair short",
            short,
            statement("the statement has not one root pair per position"),
        ),
    ] {
        assert_eq!(close_segments(&[], &vk, &p, &s), Err(want), "{name}");
    }

    let mut renamed = vk.clone();
    renamed.identity.0[0] += Fp::ONE;
    assert_eq!(
        close_segments(&[], &renamed, &public, &s),
        Err(closing::KEY_IDENTITY)
    );

    let mut sixteen: Vec<ProgramIdentity> = (1..=15).map(identity).collect();
    sixteen.push(vk.identity);
    for admitted in [
        vec![vk.identity],
        vec![identity(1), vk.identity, identity(2)],
        sixteen,
    ] {
        assert_eq!(
            close_segments(&admitted, &vk, &public, &s),
            Err(closing::ADMITTED),
            "{} admitted",
            admitted.len()
        );
    }
}

// ---------------------------------------------------------------------------
// C2
// ---------------------------------------------------------------------------

/// **C2 holds every segment to the key and to C1's challenges.** Any one of
/// three segments of another identity, under the layer-1 challenges, or with
/// one lane of one challenge moved, is refused; so is a segment of another
/// block of the same program, its input another, which moves G6, though that
/// block's own segments close it; and the honest segments of a statement
/// whose memory commitment moved, which G6a absorbs.
#[test]
fn c2_holds_each_segment_to_the_key_and_the_statement_s_challenges() {
    let vk = vk();
    let public = small(&vk);
    let honest = segments(&vk, &public, &THREE);
    let close = |s: &[Segment]| close_segments(&[], &vk, &public, s);
    assert!(close(&honest).is_ok());

    let layer_1 = derive_global_phase(&vk, &public, 1).expect("the statement at layer 1");
    let mut other = statement();
    other.input = vec![4, 5, 6, 7];
    other.output = public.output.clone();
    let other = reconciled(&vk, other);
    let theirs = segments(&vk, &other, &THREE);
    assert_eq!(
        close_segments(&[], &vk, &other, &theirs),
        Ok(claim(&vk, &other))
    );

    for j in 0..3 {
        let mut s = honest.clone();
        s[j].identity = identity(9);
        assert_eq!(close(&s), Err(closing::IDENTITY), "segment {j}");

        let mut s = honest.clone();
        s[j].glob = layer_1;
        assert_eq!(close(&s), Err(closing::GLOB), "segment {j} at layer 1");

        let mut s = honest.clone();
        s[j].glob.memory[4].c1 += Fp::ONE;
        assert_eq!(close(&s), Err(closing::GLOB), "segment {j}, a lane");

        let mut s = honest.clone();
        s[j] = theirs[j].clone();
        assert_eq!(
            close(&s),
            Err(closing::GLOB),
            "segment {j} from another block"
        );
    }

    let mut committed = public.clone();
    committed.memory_commitments[1].0[0][0] += Fp::ONE;
    assert_eq!(
        close_segments(&[], &vk, &committed, &honest),
        Err(closing::GLOB)
    );
}

// ---------------------------------------------------------------------------
// C3
// ---------------------------------------------------------------------------

/// **C3 is shard-set exactness**: the ranges run from 0 to `n`, each from
/// the last one's end, and the chains from `h_0` to `h_n`. Two segments
/// swapped, the first, a middle or the last dropped, one repeated, none at
/// all, or one's end moved alone are refused as ranges; a chain's start or
/// end moved, or a lane of it, as chains; and the honest segments of a
/// statement one of whose roots moved — which no challenge absorbs, so C2
/// passes — end at another `h_n`.
#[test]
fn c3_holds_the_segments_to_a_cover_of_the_statement_once_in_order() {
    let vk = vk();
    let public = small(&vk);
    let honest = segments(&vk, &public, &THREE);
    let chain = record_chain(&vk, &public);
    let close = |s: &[Segment]| close_segments(&[], &vk, &public, s);

    type Cut = fn(&mut Vec<Segment>);
    let ranges: [(&str, Cut); 9] = [
        ("0 and 1 swapped", |s: &mut Vec<Segment>| s.swap(0, 1)),
        ("1 and 2 swapped", |s: &mut Vec<Segment>| s.swap(1, 2)),
        ("the first dropped", |s: &mut Vec<Segment>| {
            s.remove(0);
        }),
        ("the middle dropped", |s: &mut Vec<Segment>| {
            s.remove(1);
        }),
        ("the last dropped", |s: &mut Vec<Segment>| {
            s.pop();
        }),
        ("the first repeated", |s: &mut Vec<Segment>| {
            let first = s[0].clone();
            s.insert(1, first);
        }),
        ("none", |s: &mut Vec<Segment>| s.clear()),
        ("the first's end moved", |s: &mut Vec<Segment>| s[0].b = 2),
        ("the last's end moved", |s: &mut Vec<Segment>| s[2].b = 5),
    ];
    for (name, cut) in ranges {
        let mut s = honest.clone();
        cut(&mut s);
        assert_eq!(close(&s), Err(closing::RANGE), "{name}");
    }

    let [h_1, h_2, h_3] = [chain[1], chain[2], chain[3]];
    let chains: [(&str, Tamper); 4] = [
        (
            "the first's start",
            Box::new(move |s: &mut Vec<Segment>| s[0].chain_a = h_1),
        ),
        (
            "the first's end",
            Box::new(move |s: &mut Vec<Segment>| s[0].chain_b = h_2),
        ),
        (
            "a lane of the middle's start",
            Box::new(|s: &mut Vec<Segment>| s[1].chain_a[3] += Fp::ONE),
        ),
        (
            "the last's end",
            Box::new(move |s: &mut Vec<Segment>| s[2].chain_b = h_3),
        ),
    ];
    for (name, moved) in chains {
        let mut s = honest.clone();
        moved(&mut s);
        assert_eq!(close(&s), Err(closing::CHAIN), "{name}");
    }

    let mut rooted = public.clone();
    rooted.memory_roots[2][0] += Fp2::ONE;
    assert_eq!(
        derive_global_phase(&vk, &rooted, 0),
        derive_global_phase(&vk, &public, 0)
    );
    assert_eq!(
        close_segments(&[], &vk, &rooted, &honest),
        Err(closing::CHAIN)
    );
}

// ---------------------------------------------------------------------------
// C4
// ---------------------------------------------------------------------------

/// **C4 is step 10c's strings**: exactly one segment carries each string's
/// digest, and it is the statement's. The input's dropped or carried twice,
/// or another string's digest, or the input's bytes under the output's
/// stream, are refused; the output's alike; and with both wrong, the input's
/// refusal is the answer.
#[test]
fn c4_holds_each_public_string_carried_once_with_the_statement_s_digest() {
    let vk = vk();
    let public = small(&vk);
    let honest = segments(&vk, &public, &THREE);
    let close = |s: &[Segment]| close_segments(&[], &vk, &public, s);
    // The input window is position 2, in the middle batch; the output
    // window, 3, is the last batch.
    let input = honest[1].input.expect("the middle batch holds the input");
    let output = honest[2].output.expect("the last batch holds the output");
    assert_eq!(
        (
            honest[0].input,
            honest[0].output,
            honest[1].output,
            honest[2].input
        ),
        (None, None, None, None)
    );

    let other_input = string_digest(tags::PUBLIC_INPUT_STREAM, b"another");
    let crossed_input = string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.input);
    let other_output = string_digest(tags::PUBLIC_OUTPUT_STREAM, b"another");
    let cases: [(&str, Tamper, VerifyError); 9] = [
        (
            "the input dropped",
            Box::new(|s: &mut Vec<Segment>| s[1].input = None),
            closing::INPUT_ONCE,
        ),
        (
            "the input twice",
            Box::new(move |s: &mut Vec<Segment>| s[0].input = Some(input)),
            closing::INPUT_ONCE,
        ),
        (
            "another input",
            Box::new(move |s: &mut Vec<Segment>| s[1].input = Some(other_input)),
            closing::INPUT,
        ),
        (
            "the input under the output's stream",
            Box::new(move |s: &mut Vec<Segment>| s[1].input = Some(crossed_input)),
            closing::INPUT,
        ),
        (
            "the output dropped",
            Box::new(|s: &mut Vec<Segment>| s[2].output = None),
            closing::OUTPUT_ONCE,
        ),
        (
            "the output twice",
            Box::new(move |s: &mut Vec<Segment>| s[1].output = Some(output)),
            closing::OUTPUT_ONCE,
        ),
        (
            "another output",
            Box::new(move |s: &mut Vec<Segment>| s[2].output = Some(other_output)),
            closing::OUTPUT,
        ),
        (
            "the zero digest as the output",
            Box::new(|s: &mut Vec<Segment>| s[2].output = Some(ZERO_DIGEST)),
            closing::OUTPUT,
        ),
        (
            "both wrong",
            Box::new(move |s: &mut Vec<Segment>| {
                s[1].input = Some(other_input);
                s[2].output = None;
            }),
            closing::INPUT,
        ),
    ];
    for (name, tamper, want) in cases {
        let mut s = honest.clone();
        tamper(&mut s);
        assert_eq!(close(&s), Err(want), "{name}");
    }
}

// ---------------------------------------------------------------------------
// C5
// ---------------------------------------------------------------------------

/// **C5 is step 10b over the segments' products.** Statements whose
/// boundary has a register's or the pc's timestamp out of the clock, or whose
/// `x10` is not the exit status, each with its own honest segments — the
/// boundary is absorbed at G7, so the challenges move with it — are refused
/// as `verify_global_memory` refuses them; one whose root moved, with its
/// segments, does not reconcile; and the honest segments with one product
/// moved, or zero, do not either. Closing reads only the product of the
/// products: two segments' read products exchanged close.
#[test]
fn c5_is_step_10b_over_the_segments_products() {
    let vk = vk();
    let public = small(&vk);
    let memory = VerifyError::MemoryArgument;

    let mut late = public.clone();
    late.boundary.reg_ts[3] = 1 << 38;
    let mut pc = public.clone();
    pc.boundary.pc_ts = u64::MAX;
    let mut x10 = public.clone();
    x10.boundary.reg_values[9] = 1;
    let mut rooted = public.clone();
    rooted.memory_roots[1][1] += Fp2::ONE;
    for (name, p, want) in [
        (
            "a register's timestamp",
            late,
            memory("a boundary timestamp is not below 2^38"),
        ),
        (
            "the pc's timestamp",
            pc,
            memory("a boundary timestamp is not below 2^38"),
        ),
        (
            "x10",
            x10,
            memory("x10's final low word is not the exit status"),
        ),
        ("a root", rooted, closing::UNRECONCILED),
    ] {
        let s = segments(&vk, &p, &THREE);
        assert_eq!(close_segments(&[], &vk, &p, &s), Err(want), "{name}");
    }

    let honest = segments(&vk, &public, &THREE);
    let close = |s: &[Segment]| close_segments(&[], &vk, &public, s);
    let mut s = honest.clone();
    s[1].read += Fp2::ONE;
    assert_eq!(close(&s), Err(closing::UNRECONCILED), "a read product");
    let mut s = honest.clone();
    s[2].write = s[2].write + s[2].write;
    assert_eq!(close(&s), Err(closing::UNRECONCILED), "a write product");
    let mut s = honest.clone();
    s[0].read = Fp2::ZERO;
    s[0].write = Fp2::ZERO;
    assert_eq!(close(&s), Err(closing::UNRECONCILED), "zero products");

    let mut s = honest.clone();
    let read = s[0].read;
    s[0].read = s[2].read;
    s[2].read = read;
    assert_eq!(close(&s), Ok(claim(&vk, &public)), "two reads exchanged");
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

/// **`segment_of_batch` is step 11 and then the batch's segment**
/// (`docs/spec/proof.md` §10.2). The synthetic statement's input window,
/// position 2, gets three `M` columns of `2^12` random entries, committed
/// over the setup prefix its batch reads, and the statement is reconciled;
/// the batch `[2, 3)` is opened by `pcs` in the batch transcript. Its segment
/// is the hand-made one — the record chain at 2 and 3, the position's roots,
/// the input's digest and no output's — and its claim the one
/// `verify_opening_batch` returns, which step 12 holds. With the hand-made
/// segments of `[0, 2)` and `[3, 4)` it closes the block.
///
/// Its refusals are step 11's: the merge's `s*` moved, and the batch's
/// opening and claims moved to `[3, 4)`.
#[test]
fn segment_of_batch_is_step_11_then_the_batch_s_segment() {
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

    // The window's columns, committed into the statement, which moves the
    // global phase with them; then the roots reconciled, which moves nothing.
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
    let mut public = statement();
    public.memory_commitments[position] = opener.commitment.clone();
    let public = reconciled(&vk, public);
    let global = derive_global_phase(&vk, &public, 0).expect("the statement is the key's");

    // The shard's claims under a stand-in digest, and its proof, of which
    // step 11 reads the family and the empty `W` commitment.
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
        outputs: vec![],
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

    let (segment, setup) = segment_of_batch(&vk, &global, &public, shards, local, &batch)
        .unwrap_or_else(|e| panic!("the batch's segment: {e}"));
    assert_eq!(
        verify_opening_batch(&vk, &global, &public, shards, local, &batch),
        Ok(setup),
        "the claim is step 11's"
    );
    assert_eq!(check_setup_claim(&vk, &setup), Ok(()));

    let chain = record_chain(&vk, &public);
    assert_eq!(segment, segments(&vk, &public, &[[start, end]])[0]);
    assert_eq!((segment.a, segment.b), (start, end));
    assert_eq!((segment.chain_a, segment.chain_b), (chain[2], chain[3]));
    assert_eq!([segment.read, segment.write], public.memory_roots[position]);
    assert_eq!(
        (segment.input, segment.output),
        (
            Some(string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
            None
        )
    );
    assert_eq!((segment.identity, segment.glob), (vk.identity, global));

    let mut all = segments(&vk, &public, &[[0, 2]]);
    all.push(segment);
    all.extend(segments(&vk, &public, &[[3, 4]]));
    assert_eq!(
        close_segments(&[], &vk, &public, &all),
        Ok(claim(&vk, &public))
    );

    let mut late = batch.clone();
    late.opening.terminal.merge.s += Fp2::ONE;
    assert_eq!(
        segment_of_batch(&vk, &global, &public, shards, local, &late),
        Err(VerifyError::Opening("the merge does not close"))
    );
    let moved = OpeningBatch {
        start: end,
        end: end + 1,
        opening: batch.opening.clone(),
    };
    assert_eq!(
        segment_of_batch(&vk, &global, &public, shards, local, &moved),
        Err(VerifyError::Statement(
            "an opening batch's claims are not its shards', in statement order"
        ))
    );
}
