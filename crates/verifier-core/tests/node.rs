//! A recursion node's formats and digests (`docs/spec/recursion.md` §1, §3.2;
//! `docs/spec/proof.md` §10.1, §10.2, §10.4, §10.5): every form round-trips at
//! its size and every refusal is an `Err` naming what it refused; every digest
//! is rebuilt by hand from one typed message and `digest()`; the claims chain
//! is streamed, linked and counted, F6 refusing in its order, over a large
//! count held as one value and one count; and the key root is its 64 slots'
//! tree, each config family's entry held to it by its path. Light: no proof.

mod common;

use common::{memory_zeros, vk, ADD, ADV, INIT, PIN, POUT, ZERO};
use constants::recursion::{
    seal as kind, FAM_MAX, MAX_WORKLOAD_BLOCKS, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES,
};
use constants::{family, transcript_tags as tags};
use field::{Fp, Fp2, A64_C5};
use transcript::{Digest, Transcript};
use verifier_core::node::claims;
use verifier_core::wire::{Reader, Writer};
use verifier_core::{
    check_claims, claim_link, claims_chain, commitment_digest, fam_digest, key_entry, key_leaves,
    key_path, key_root, key_root_of_path, read_claims, seal, segment_link, segments_chain,
    string_digest, write_claims, BlockClaim, ClaimsChain, Commitment, GlobalChallenges,
    GlobalSponge, NodeInput, NodeJournal, NodeLists, ProgramIdentity, Segment, SetupClaim,
    VerifyError, VerifyingKey, CLAIM_BYTES, KEY_DEPTH, KEY_SLOTS, ZERO_DIGEST,
};

/// Eight distinct nonzero lanes, apart for every seed.
fn digest(seed: u64) -> Digest {
    core::array::from_fn(|i| Fp::from_u64(100 * seed + i as u64 + 1))
}

fn identity(seed: u64) -> ProgramIdentity {
    ProgramIdentity(digest(seed))
}

fn x(v: u64) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(v),
        c1: Fp::from_u64(v + 1),
    }
}

/// A node input admitting `count` distinct identities, at layer 3.
fn input(count: usize) -> NodeInput {
    NodeInput {
        layer: 3,
        admitted: (1..=count as u64).map(identity).collect(),
    }
}

/// A journal with every field distinct.
fn journal() -> NodeJournal {
    NodeJournal {
        layer: 3,
        fam: input(3).fam(),
        setup: SetupClaim {
            rho: core::array::from_fn(|i| x(10 + 2 * i as u64)),
            s: x(99),
        },
        nblocks: 7,
        nsegs: 2,
        h_start: digest(5),
        h_end: digest(6),
        segs: digest(7),
    }
}

fn glob() -> GlobalChallenges {
    GlobalChallenges {
        memory: core::array::from_fn(|i| x(40 + 2 * i as u64)),
        digest: x(60),
    }
}

/// A global state with distinct lanes, at absorb position `at`.
fn sponge(seed: u64, at: u32) -> GlobalSponge {
    GlobalSponge {
        lanes: core::array::from_fn(|i| Fp::from_u64(1_000 * seed + i as u64)),
        at,
    }
}

/// A segment with every field distinct and the strings given.
fn segment(input: Option<Digest>, output: Option<Digest>) -> Segment {
    Segment {
        identity: identity(8),
        kt: digest(9),
        glob: glob(),
        a: 4,
        b: 9,
        g_a: sponge(1, 3),
        g_b: sponge(2, 8),
        w_a: digest(10),
        w_b: digest(11),
        read: x(70),
        write: x(72),
        input,
        output,
    }
}

fn claim(seed: u64) -> BlockClaim {
    BlockClaim {
        identity: identity(20 + seed),
        io: digest(40 + seed),
    }
}

/// Two open segments, one carrying the input's digest.
fn lists() -> NodeLists {
    NodeLists {
        segments: vec![segment(Some(digest(13)), None), segment(None, None)],
    }
}

/// `bytes` with one more byte.
fn long(bytes: &[u8]) -> Vec<u8> {
    [bytes, &[0]].concat()
}

/// `p`, the first value no lane holds, as a lane's bytes.
const P: [u8; 8] = A64_C5.to_le_bytes();

const LAYER: &str = "a node's layer is not from 1 to 255";
const NOT_CANONICAL: &str = "a field element is not canonical";
const TRUNCATED: &str = "truncated";
const TRAILING: &str = "bytes follow the value";

// A segment's byte offsets: `glob`'s digest, `at_a`, `at_b`, the input's
// presence byte.
const GLOB_DIGEST_AT: usize = 128 + 5 * 16;
const AT_A: usize = 360;
const AT_B: usize = 492;
const INPUT_FLAG: usize = 656;

// ---------------------------------------------------------------------------
// Round trips
// ---------------------------------------------------------------------------

/// `docs/spec/proof.md` §10.5: the input is 1,032 bytes whatever its count
/// and layer, `layer`, the identities and zero ones, then `count`, and
/// decodes to itself.
#[test]
fn a_node_input_round_trips_in_1032_bytes() {
    for count in [1, 3, FAM_MAX] {
        for layer in [1, 128, 255] {
            let i = NodeInput {
                layer,
                ..input(count)
            };
            let bytes = i.to_bytes();
            assert_eq!(bytes.len(), NODE_INPUT_BYTES);
            assert_eq!(NodeInput::from_bytes(&bytes), Ok(i));
        }
    }

    let bytes = input(3).to_bytes();
    assert_eq!(bytes[..4], 3u32.to_le_bytes());
    assert_eq!(bytes[4..68], identity(1).to_bytes());
    assert_eq!(bytes[132..196], identity(3).to_bytes());
    assert!(bytes[196..1028].iter().all(|b| *b == 0));
    assert_eq!(bytes[1028..], 3u32.to_le_bytes());
}

/// A list longer than the fixed form has no form: a caller error.
#[test]
#[should_panic(expected = "at most FAM_MAX identities")]
fn a_node_input_of_17_identities_has_no_form() {
    input(FAM_MAX + 1).to_bytes();
}

/// `docs/spec/recursion.md` §1.2: the journal is 636 bytes, its fields in
/// order — `layer`, `fam`, `ρ` and `s`, `nblocks` and `nsegs`, `h_start`,
/// `h_end`, `segs` — and with the window's length word 80 lanes.
#[test]
fn a_journal_round_trips_in_636_bytes() {
    let j = journal();
    let bytes = j.to_bytes();
    assert_eq!(bytes.len(), NODE_JOURNAL_BYTES);
    assert_eq!(NODE_JOURNAL_BYTES, 636);
    assert_eq!((4 + NODE_JOURNAL_BYTES) % 8, 0);
    assert_eq!(NodeJournal::from_bytes(&bytes), Ok(j.clone()));

    let lanes = |d: &Digest| -> Vec<u8> { d.iter().flat_map(|l| l.to_bytes()).collect() };
    assert_eq!(bytes[..4], 3u32.to_le_bytes());
    assert_eq!(bytes[4..68], lanes(&j.fam));
    assert_eq!(bytes[436..440], 7u32.to_le_bytes());
    assert_eq!(bytes[440..444], 2u32.to_le_bytes());
    assert_eq!(bytes[444..508], lanes(&j.h_start));
    assert_eq!(bytes[508..572], lanes(&j.h_end));
    assert_eq!(bytes[572..], lanes(&j.segs));
}

/// `docs/spec/proof.md` §10.5: a segment is 658 bytes with no string, 722
/// with one and 786 with both, and decodes to itself; its global states'
/// positions at 0 and at 8, the rate, are both states a segment has.
#[test]
fn a_segment_round_trips_with_and_without_its_strings() {
    for (s, len) in [
        (segment(None, None), 658),
        (segment(Some(digest(13)), None), 722),
        (segment(None, Some(digest(14))), 722),
        (segment(Some(digest(13)), Some(digest(14))), 786),
    ] {
        let bytes = s.to_bytes();
        assert_eq!(bytes.len(), len);
        assert_eq!(Segment::from_bytes(&bytes), Ok(s));
    }
    let mut s = segment(None, None);
    s.g_a.at = 0;
    s.g_b.at = 8;
    assert_eq!(Segment::from_bytes(&s.to_bytes()), Ok(s));
}

/// `docs/spec/proof.md` §10.5: the lists are their open segments alone, none
/// to two, and decode to themselves.
#[test]
fn node_lists_round_trip() {
    for l in [
        NodeLists::default(),
        NodeLists {
            segments: vec![segment(None, Some(digest(14)))],
        },
        lists(),
    ] {
        let bytes = l.to_bytes();
        assert_eq!(bytes[..4], (l.segments.len() as u32).to_le_bytes());
        assert_eq!(NodeLists::from_bytes(&bytes), Ok(l));
    }
}

/// A claim is its identity's lanes then `io`'s, 128 bytes; a list of them is
/// a count and then the claims, what a claims file holds.
#[test]
fn a_claim_and_a_list_of_claims_round_trip() {
    let c = claim(1);
    let bytes = c.to_bytes();
    assert_eq!(bytes.len(), CLAIM_BYTES);
    assert_eq!(bytes[..64], c.identity.to_bytes());
    assert_eq!(BlockClaim::from_bytes(&bytes), Ok(c));

    let list = [claim(1), claim(2), claim(3)];
    let mut w = Writer::new();
    write_claims(&mut w, &list);
    assert_eq!(w.bytes.len(), 4 + 3 * CLAIM_BYTES);
    assert_eq!(w.bytes[4..4 + CLAIM_BYTES], claim(1).to_bytes()[..]);
    let mut r = Reader::new(&w.bytes);
    assert_eq!(read_claims(&mut r), Ok(list.to_vec()));
    assert_eq!(r.finish(), Ok(()));
}

// ---------------------------------------------------------------------------
// Refusals
// ---------------------------------------------------------------------------

/// `docs/spec/proof.md` §10.5: a count outside `[1, 16]` is refused.
#[test]
fn a_node_input_refuses_a_count_outside_1_to_16() {
    for count in [0u32, 17, u32::MAX] {
        let mut bytes = input(3).to_bytes();
        bytes[1028..].copy_from_slice(&count.to_le_bytes());
        assert_eq!(
            NodeInput::from_bytes(&bytes),
            Err("a node's count is not from 1 to 16"),
            "count {count}"
        );
    }
    let full = input(FAM_MAX);
    assert_eq!(NodeInput::from_bytes(&full.to_bytes()), Ok(full));
}

/// §10.5: the slots past `count` are zero identities, one lane of any of
/// them refused; at `count` 16 there is none past it.
#[test]
fn a_node_input_refuses_a_nonzero_identity_past_its_count() {
    for at in [4 + 3 * 64, NODE_INPUT_BYTES - 12] {
        let mut bytes = input(3).to_bytes();
        bytes[at] = 1;
        assert_eq!(
            NodeInput::from_bytes(&bytes),
            Err("an identity past a node's count is not zero"),
            "byte {at}"
        );
    }
    let mut i = input(3);
    i.admitted[1] = ProgramIdentity(ZERO_DIGEST);
    assert_eq!(NodeInput::from_bytes(&i.to_bytes()), Ok(i));
}

/// §10.5: a layer of 0, an app's, or 256, the wrap's, is refused by the
/// input and the journal alike.
#[test]
fn the_input_and_the_journal_refuse_a_layer_outside_1_to_255() {
    for layer in [0u32, 256, u32::MAX] {
        let mut bytes = input(3).to_bytes();
        bytes[..4].copy_from_slice(&layer.to_le_bytes());
        assert_eq!(NodeInput::from_bytes(&bytes), Err(LAYER), "layer {layer}");

        let mut bytes = journal().to_bytes();
        bytes[..4].copy_from_slice(&layer.to_le_bytes());
        assert_eq!(NodeJournal::from_bytes(&bytes), Err(LAYER), "layer {layer}");
    }
}

/// §10.3, §10.5: a node passes up at most two open segments, so a journal
/// of three or more and lists of three are refused; and the lists are held
/// to a journal's count and chain.
#[test]
fn a_journal_and_the_lists_refuse_more_than_two_open_segments() {
    for nsegs in [3u32, u32::MAX] {
        let mut bytes = journal().to_bytes();
        bytes[440..444].copy_from_slice(&nsegs.to_le_bytes());
        assert_eq!(
            NodeJournal::from_bytes(&bytes),
            Err("a journal lists more than two open segments")
        );
    }
    let three = NodeLists {
        segments: vec![segment(None, None); 3],
    };
    assert_eq!(
        NodeLists::from_bytes(&three.to_bytes()),
        Err("a node lists more than two open segments")
    );

    let l = lists();
    let held = NodeJournal {
        nsegs: 2,
        segs: segments_chain(&l.segments),
        ..journal()
    };
    assert_eq!(l.held_to(&held), Ok(()));
    let fewer = NodeJournal {
        nsegs: 1,
        ..held.clone()
    };
    assert!(matches!(l.held_to(&fewer), Err(VerifyError::Statement(_))));
    let other = NodeJournal {
        segs: digest(1),
        ..held
    };
    assert!(matches!(l.held_to(&other), Err(VerifyError::Statement(_))));
}

/// §10.5: a global state's absorb position above 8, the rate, is refused at
/// either end of a segment.
#[test]
fn a_segment_refuses_an_absorb_position_above_8() {
    for at in [AT_A, AT_B] {
        for v in [9u32, u32::MAX] {
            let mut bytes = segment(None, None).to_bytes();
            bytes[at..at + 4].copy_from_slice(&v.to_le_bytes());
            assert_eq!(
                Segment::from_bytes(&bytes),
                Err("a segment's absorb position is above 8"),
                "byte {at}, {v}"
            );
        }
    }
}

/// §9: a byte short is truncated, a byte long has bytes after the value, in
/// every form.
#[test]
fn every_form_refuses_a_byte_short_or_long() {
    let bytes = input(3).to_bytes();
    assert_eq!(
        NodeInput::from_bytes(&bytes[..bytes.len() - 1]),
        Err(TRUNCATED)
    );
    assert_eq!(NodeInput::from_bytes(&long(&bytes)), Err(TRAILING));

    let bytes = journal().to_bytes();
    assert_eq!(
        NodeJournal::from_bytes(&bytes[..bytes.len() - 1]),
        Err(TRUNCATED)
    );
    assert_eq!(NodeJournal::from_bytes(&long(&bytes)), Err(TRAILING));

    // With an output, the last byte is a lane's; without, a presence byte.
    for s in [segment(None, Some(digest(14))), segment(None, None)] {
        let bytes = s.to_bytes();
        assert_eq!(
            Segment::from_bytes(&bytes[..bytes.len() - 1]),
            Err(TRUNCATED)
        );
        assert_eq!(Segment::from_bytes(&long(&bytes)), Err(TRAILING));
    }

    let bytes = lists().to_bytes();
    assert_eq!(
        NodeLists::from_bytes(&bytes[..bytes.len() - 1]),
        Err(TRUNCATED)
    );
    assert_eq!(NodeLists::from_bytes(&long(&bytes)), Err(TRAILING));

    let bytes = claim(1).to_bytes();
    assert_eq!(
        BlockClaim::from_bytes(&bytes[..bytes.len() - 1]),
        Err(TRUNCATED)
    );
    assert_eq!(BlockClaim::from_bytes(&long(&bytes)), Err(TRAILING));
}

/// §9: a lane at or above `p` is refused, never reduced, wherever it lies.
#[test]
fn every_form_refuses_a_lane_at_or_above_p() {
    for lane in [P, u64::MAX.to_le_bytes()] {
        for at in [4, 4 + 5 * 64] {
            let mut bytes = input(3).to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                NodeInput::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "input byte {at}"
            );
        }
        // The journal: `fam`'s first lane, the last coordinate of `ρ`,
        // `h_start`'s first lane and `segs`' last.
        for at in [4, 412, 444, NODE_JOURNAL_BYTES - 8] {
            let mut bytes = journal().to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                NodeJournal::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "journal byte {at}"
            );
        }
        // A segment: `kt`'s first lane, `glob`'s digest, `g_b`'s last lane
        // and the input string's first.
        for at in [64, GLOB_DIGEST_AT, AT_B - 8, INPUT_FLAG + 1] {
            let mut bytes = segment(Some(digest(13)), None).to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                Segment::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "segment byte {at}"
            );
        }
        // A claim: `io`'s last lane.
        let mut bytes = claim(1).to_bytes();
        bytes[CLAIM_BYTES - 8..].copy_from_slice(&lane);
        assert_eq!(BlockClaim::from_bytes(&bytes), Err(NOT_CANONICAL));
    }
}

/// §9: a presence byte is 0 or 1, and a list's count is refused when the
/// bytes left cannot hold it, before anything is reserved for it.
#[test]
fn a_presence_byte_and_a_list_count_are_held_to_their_bytes() {
    for flag in [2u8, 255] {
        let mut bytes = segment(None, None).to_bytes();
        bytes[INPUT_FLAG] = flag;
        assert_eq!(
            Segment::from_bytes(&bytes),
            Err("a presence byte is not 0 or 1")
        );
    }
    let longer = "a count is longer than the bytes left";
    let mut bytes = lists().to_bytes();
    bytes[..4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(NodeLists::from_bytes(&bytes), Err(longer));

    let mut w = Writer::new();
    write_claims(&mut w, &[claim(1), claim(2)]);
    w.bytes[..4].copy_from_slice(&3u32.to_le_bytes());
    assert_eq!(read_claims(&mut Reader::new(&w.bytes)), Err(longer));
}

// ---------------------------------------------------------------------------
// Digests, each one message and `digest()`
// ---------------------------------------------------------------------------

/// `digest()` of a fresh sponge after `append_scalars(tag, lanes)`.
fn by_hand(tag: u64, lanes: &[Fp]) -> Digest {
    let mut t = Transcript::new();
    t.append_scalars(tag, lanes);
    t.digest()
}

/// `docs/spec/recursion.md` §1.1: `fam` is one `ADMITTED` message, the count
/// then 16 identity slots, zero past the count.
#[test]
fn fam_is_one_admitted_message_of_129_lanes() {
    let i = input(3);
    let mut lanes = vec![Fp::from_u64(3)];
    for slot in 0..FAM_MAX as u64 {
        lanes.extend(if slot < 3 {
            identity(slot + 1).0
        } else {
            ZERO_DIGEST
        });
    }
    assert_eq!(lanes.len(), 129);
    assert_eq!(i.fam(), by_hand(tags::ADMITTED, &lanes));
    assert_eq!(fam_digest(&i.admitted), i.fam());

    let mut padded = i.admitted.clone();
    padded.push(ProgramIdentity(ZERO_DIGEST));
    assert_ne!(fam_digest(&padded), i.fam());
    let mut swapped = i.admitted.clone();
    swapped.swap(0, 2);
    assert_ne!(fam_digest(&swapped), i.fam());
}

/// §3.2: a seal is one `NODE_SEAL` message, its kind then its lanes, and the
/// kinds keep seals of one record apart, the cursor's among them.
#[test]
fn a_seal_is_one_node_seal_message_led_by_its_kind() {
    let lanes: Vec<Fp> = (1..=34).map(Fp::from_u64).collect();
    let mut message = vec![Fp::from_u64(kind::CURSOR)];
    message.extend(&lanes);
    assert_eq!(
        seal(kind::CURSOR, &lanes),
        by_hand(tags::NODE_SEAL, &message)
    );
    let kinds = [
        kind::LEDGER,
        kind::NODE,
        kind::CONTEXT,
        kind::BATCH,
        kind::CLAIM,
        kind::LINK,
        kind::KEY,
        kind::LIST,
        kind::CURSOR,
    ];
    let seals: Vec<Digest> = kinds.iter().map(|k| seal(*k, &lanes)).collect();
    for (i, a) in seals.iter().enumerate() {
        assert_ne!(*a, ZERO_DIGEST);
        for b in &seals[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

/// `docs/spec/proof.md` §10.4: `h_{j+1}` is one `BLOCK_CLAIM` message
/// `[h_j, identity, io]`, 24 lanes, from `h_0 = 0`; the chain is its claims'
/// in their order, from any value of it.
#[test]
fn the_claims_chain_is_one_block_claim_message_a_link() {
    let list = [claim(1), claim(2), claim(3)];
    let mut h = ZERO_DIGEST;
    for c in &list {
        let mut lanes = h.to_vec();
        lanes.extend(c.identity.0);
        lanes.extend(c.io);
        assert_eq!(lanes.len(), 24);
        let next = by_hand(tags::BLOCK_CLAIM, &lanes);
        assert_eq!(claim_link(&h, c), next);
        h = next;
    }
    let chain = claims_chain(ZERO_DIGEST, &list).unwrap();
    assert_eq!((chain.end(), chain.count()), (h, 3));

    // A piece from any value goes on as the whole chain does.
    let first = claims_chain(ZERO_DIGEST, &list[..1]).unwrap();
    let rest = claims_chain(first.end(), &list[1..]).unwrap();
    assert_eq!((rest.end(), rest.count()), (h, 2));

    let mut swapped = list;
    swapped.swap(0, 2);
    assert_ne!(claims_chain(ZERO_DIGEST, &swapped).unwrap().end(), h);
}

/// `docs/spec/recursion.md` §1.2: a join links each child's piece as one
/// link — its `h_start` held to the chain so far, its `h_end` the chain from
/// then on, its count added — so linking pieces is pushing their claims; a
/// child of no claim links nothing; a piece from elsewhere is refused; and
/// a count past `2^32 − 1` is refused, never wrapped.
#[test]
fn a_child_s_piece_links_as_its_claims_and_counts_are_checked() {
    let list = [claim(1), claim(2), claim(3), claim(4)];
    let whole = claims_chain(ZERO_DIGEST, &list).unwrap();
    let left = claims_chain(ZERO_DIGEST, &list[..1]).unwrap();
    let right = claims_chain(left.end(), &list[1..]).unwrap();

    let mut joined = ClaimsChain::starting_at(ZERO_DIGEST);
    joined
        .link(&ZERO_DIGEST, &left.end(), left.count())
        .unwrap();
    joined.link(&digest(1), &digest(2), 0).unwrap();
    joined
        .link(&left.end(), &right.end(), right.count())
        .unwrap();
    assert_eq!(joined, whole);

    let mut elsewhere = ClaimsChain::starting_at(ZERO_DIGEST);
    assert_eq!(
        elsewhere.link(&digest(1), &right.end(), 3),
        Err(claims::LINK)
    );

    let mut full = ClaimsChain::starting_at(ZERO_DIGEST);
    full.link(&ZERO_DIGEST, &digest(3), MAX_WORKLOAD_BLOCKS)
        .unwrap();
    assert_eq!(full.count(), u32::MAX);
    assert_eq!(full.clone().push(&claim(1)), Err(claims::TOO_MANY));
    let mut past = ClaimsChain::starting_at(ZERO_DIGEST);
    past.link(&ZERO_DIGEST, &digest(3), 2).unwrap();
    assert_eq!(
        past.link(&digest(3), &digest(4), u32::MAX - 1),
        Err(claims::TOO_MANY)
    );
}

/// A top journal of `n` claims, its chain from 0.
fn top_of(list: &[BlockClaim]) -> NodeJournal {
    let chain = claims_chain(ZERO_DIGEST, list).unwrap();
    NodeJournal {
        nblocks: chain.count(),
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: chain.end(),
        segs: ZERO_DIGEST,
        ..journal()
    }
}

fn stream(list: &[BlockClaim]) -> Vec<Result<BlockClaim, &'static str>> {
    list.iter().copied().map(Ok).collect()
}

/// **F6** (`docs/spec/proof.md` §10.4), in its order: a chain from anywhere
/// but 0, a journal of no claim, a claim that does not decode, one claim
/// past the count — refused as it arrives, the rest never read — a chain
/// ending elsewhere, and a count short with the chain to match.
#[test]
fn f6_refuses_in_its_order_a_claim_at_a_time() {
    let list = [claim(1), claim(2), claim(3)];
    let top = top_of(&list);
    assert_eq!(check_claims(&top, stream(&list)), Ok(3));

    let elsewhere = NodeJournal {
        h_start: digest(1),
        ..top.clone()
    };
    assert_eq!(check_claims(&elsewhere, stream(&list)), Err(claims::START));
    let empty = top_of(&[]);
    assert_eq!(check_claims(&empty, stream(&[])), Err(claims::EMPTY));

    let mut broken = stream(&list);
    broken[2] = Err(NOT_CANONICAL);
    assert_eq!(
        check_claims(&top, broken),
        Err(VerifyError::Statement(NOT_CANONICAL))
    );

    // One past the count: the stream is not read past it.
    let mut read = 0;
    let endless = std::iter::repeat_with(|| {
        read += 1;
        Ok(claim(1))
    });
    assert_eq!(check_claims(&top, endless), Err(claims::COUNT));
    assert_eq!(read, 4);

    assert_eq!(check_claims(&top, stream(&list[..2])), Err(claims::CHAIN));
    let mut swapped = list;
    swapped.swap(0, 1);
    assert_eq!(check_claims(&top, stream(&swapped)), Err(claims::CHAIN));
    let two = NodeJournal {
        nblocks: 2,
        ..top.clone()
    };
    assert_eq!(check_claims(&two, stream(&list[..2])), Err(claims::CHAIN));
}

/// **The final verifier streams the claims** (`docs/spec/proof.md` §10.4):
/// a top journal of half a million claims, generated one at a time, is checked
/// in one pass holding one value and one count — never the list — and the
/// same stream with one claim changed is refused.
#[test]
fn f6_streams_half_a_million_claims_without_the_list() {
    const N: u32 = 500_000;
    let claims = |changed: Option<u32>| {
        (0..N).map(move |i| {
            let mut c = BlockClaim {
                identity: ProgramIdentity([Fp::from_u64(u64::from(i)); 8]),
                io: [Fp::from_u64(u64::from(i) + 7); 8],
            };
            if Some(i) == changed {
                c.io[0] = Fp::from_u64(u64::MAX >> 1);
            }
            c
        })
    };
    let mut chain = ClaimsChain::starting_at(ZERO_DIGEST);
    for c in claims(None) {
        chain.push(&c).unwrap();
    }
    let top = NodeJournal {
        nblocks: chain.count(),
        nsegs: 0,
        h_start: ZERO_DIGEST,
        h_end: chain.end(),
        segs: ZERO_DIGEST,
        ..journal()
    };
    assert_eq!(check_claims(&top, claims(None).map(Ok)), Ok(N));
    assert_eq!(
        check_claims(&top, claims(Some(N / 2)).map(Ok)),
        Err(claims::CHAIN)
    );
}

/// `docs/spec/recursion.md` §1.2: `g_{j+1}` is one `SEGMENT` message
/// `[g_j, the segment's 102 lanes]` from `g_0 = 0`, the lanes in the order
/// `docs/spec/proof.md` §10.2 lists the fields.
#[test]
fn the_segments_chain_is_one_segment_message_a_link() {
    let s = segment(Some(digest(13)), None);
    let mut lanes = s.identity.0.to_vec();
    lanes.extend(s.kt);
    for v in s.glob.memory.iter().chain([&s.glob.digest]) {
        lanes.extend([v.c0, v.c1]);
    }
    lanes.extend([Fp::from_u64(4), Fp::from_u64(9)]);
    lanes.extend(s.g_a.lanes);
    lanes.push(Fp::from_u64(3));
    lanes.extend(s.g_b.lanes);
    lanes.push(Fp::from_u64(8));
    lanes.extend(s.w_a);
    lanes.extend(s.w_b);
    lanes.extend([s.read.c0, s.read.c1, s.write.c0, s.write.c1]);
    lanes.push(Fp::ONE);
    lanes.extend(digest(13));
    lanes.push(Fp::ZERO);
    lanes.extend(ZERO_DIGEST);
    assert_eq!(lanes.len(), Segment::LANES);
    assert_eq!(s.lanes().to_vec(), lanes);

    let mut message = ZERO_DIGEST.to_vec();
    message.extend(&lanes);
    let g_1 = by_hand(tags::SEGMENT, &message);
    assert_eq!(segment_link(&ZERO_DIGEST, &s), g_1);
    assert_eq!(segments_chain(std::slice::from_ref(&s)), g_1);
    let t = segment(None, None);
    assert_eq!(
        segments_chain(&[s.clone(), t.clone()]),
        segment_link(&g_1, &t)
    );
    assert_ne!(segments_chain(&[t, s]), segments_chain(&lists().segments));
}

/// proof.md §10.1: a commitment's digest is one message of its payloads,
/// concatenated, under its group's tag; the empty commitment an empty one.
#[test]
fn a_commitment_digest_is_one_message_of_its_payloads() {
    let c = Commitment(vec![
        vec![Fp::from_u64(1), Fp::from_u64(2)],
        vec![Fp::from_u64(3)],
    ]);
    let payloads = [1, 2, 3].map(Fp::from_u64);
    for tag in [
        tags::MEMORY_COMMITMENT,
        tags::WITNESS_COMMITMENT,
        tags::SETUP_COMMITMENT,
    ] {
        assert_eq!(commitment_digest(tag, &c), by_hand(tag, &payloads));
    }
    assert_eq!(
        commitment_digest(tags::SETUP_COMMITMENT, &Commitment(vec![])),
        by_hand(tags::SETUP_COMMITMENT, &[])
    );
}

/// proof.md §10.2: a string's digest is one bytes message under its
/// stream's tag; its byte length is in the message.
#[test]
fn a_string_digest_is_one_bytes_message() {
    let bytes = b"a public string of some bytes";
    let streams = [tags::PUBLIC_INPUT_STREAM, tags::PUBLIC_OUTPUT_STREAM];
    for tag in streams {
        let mut t = Transcript::new();
        t.append_bytes(tag, bytes);
        assert_eq!(string_digest(tag, bytes), t.digest());
    }
    assert_ne!(
        string_digest(streams[0], b"abc"),
        string_digest(streams[0], b"abc\0")
    );
}

// ---------------------------------------------------------------------------
// The key root, `docs/spec/proof.md` §10.1
// ---------------------------------------------------------------------------

/// `vk` with family `f`'s setup commitment one lane longer.
fn moved_setup(vk: &VerifyingKey, f: u32) -> VerifyingKey {
    let mut moved = vk.clone();
    let i = moved
        .config
        .families
        .iter()
        .position(|(g, _)| *g == f)
        .unwrap();
    moved.setup_commitments[i].0.push(vec![Fp::ONE]);
    moved
}

/// **The key root** is the depth-6 tree over 64 slots: a config family's
/// slot `seal(KEY, [f, h, ℓ_M, d_S])`, 12 lanes with the kind, `ℓ_M` its
/// memory commitments' lanes; every other slot 8 zero lanes; an inner node
/// `seal(KEY, [left, right])`, 17 lanes. Every family's entry is held to it
/// by its path, turning by its bits, and nowhere else; and the root moves
/// with a family's setup commitment.
#[test]
fn the_key_root_is_the_tree_of_the_config_families_entries() {
    let vk = vk();
    let leaves = key_leaves(&vk);
    let config: Vec<u32> = vk.config.families.iter().map(|(f, _)| *f).collect();
    assert_eq!(config, [ADD, INIT, ZERO, PIN, POUT, ADV]);
    for (i, (f, h)) in vk.config.families.iter().enumerate() {
        let entry = key_entry(&vk, *f).expect("a config family's entry");
        let m = memory_zeros(*f, h.trailing_zeros());
        let lanes = m.0.concat().len() as u64;
        let d_s = commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[i]);
        let mut message = vec![
            Fp::from_u64(kind::KEY),
            Fp::from_u64((*f).into()),
            Fp::from_u64((*h).into()),
            Fp::from_u64(lanes),
        ];
        message.extend(d_s);
        assert_eq!(message.len(), 12);
        assert_eq!(entry[..], message[1..]);
        assert_eq!(leaves[*f as usize], by_hand(tags::NODE_SEAL, &message));
    }
    for f in 0..KEY_SLOTS as u32 {
        if !config.contains(&f) {
            assert_eq!(leaves[f as usize], ZERO_DIGEST, "slot {f}");
            assert_eq!(key_entry(&vk, f), None);
        }
    }

    let mut level = leaves.to_vec();
    for _ in 0..KEY_DEPTH {
        level = level
            .chunks(2)
            .map(|p| {
                let mut message = vec![Fp::from_u64(kind::KEY)];
                message.extend(p[0]);
                message.extend(p[1]);
                assert_eq!(message.len(), 17);
                by_hand(tags::NODE_SEAL, &message)
            })
            .collect();
    }
    let kt = key_root(&vk);
    assert_eq!(level, [kt]);

    for f in [ADD, INIT, ZERO, PIN, POUT, ADV, 1, family::COUNT - 1, 63] {
        let path = key_path(&vk, f).expect("a slot's path");
        assert_eq!(
            key_root_of_path(&leaves[f as usize], f, &path),
            Some(kt),
            "slot {f}"
        );
        // Another slot's leaf on this path, and this leaf on another slot.
        let other = if f == ADD { INIT } else { ADD };
        assert_ne!(
            key_root_of_path(&leaves[other as usize], f, &path),
            Some(kt)
        );
        // Two empty slots side by side hold one leaf: a swap of them moves
        // nothing.
        if leaves[f as usize] != leaves[(f ^ 1) as usize] {
            assert_ne!(
                key_root_of_path(&leaves[f as usize], f ^ 1, &path),
                Some(kt)
            );
        }
    }
    assert_eq!(key_path(&vk, KEY_SLOTS as u32), None);
    assert_eq!(
        key_root_of_path(&leaves[0], 64, &[ZERO_DIGEST; KEY_DEPTH]),
        None
    );

    for f in [ADD, ZERO, POUT] {
        assert_ne!(
            key_root(&moved_setup(&vk, f)),
            kt,
            "family {f}'s setup moved"
        );
    }
}
