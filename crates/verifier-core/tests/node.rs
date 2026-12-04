//! A recursion node's formats and digests (`docs/spec/recursion.md` §1, §3.2;
//! `docs/spec/proof.md` §10.1, §10.2, §10.5): every form round-trips at its
//! size and every refusal is an `Err` naming what it refused; every digest is
//! rebuilt by hand from one typed message and `digest()`; and a statement's
//! records and their chain are its positions in statement order, the chain
//! moving with every field a record carries. Light: no proof.

mod common;

use common::{memory_zeros, vk, ADD, ADV, INIT, PIN, POUT, PUB_VARS, ZERO};
use constants::recursion::{seal as kind, FAM_MAX, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use constants::{family, transcript_tags as tags};
use field::{Fp, Fp2, A64_C5};
use transcript::{Digest, Transcript};
use verifier_core::{
    advice_first_window, blocks_chain, blocks_link, commitment_digest, fam_digest, record_link,
    seal, segment_link, segments_chain, string_digest, BlockClaim, Commitment, GlobalChallenges,
    NodeInput, NodeJournal, NodeLists, ProgramIdentity, PublicInputs, Record, Segment, SetupClaim,
    VerifyingKey, ZERO_DIGEST,
};

/// A statement and its positions' roots, each its shard proof's, which the
/// statement no longer lists: what the fixed order's record chain reads
/// beside it (K-shard stage 4 replaces the chain with the cursor). It reads
/// as the statement it holds.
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

/// The synthetic statement, its roots the synthetic block's.
fn statement() -> Rooted {
    let block = common::block(&[[0, 4]]);
    Rooted {
        public: block.statement.clone(),
        memory_roots: block
            .shards
            .iter()
            .map(|p| [p.outputs[0], p.outputs[1]])
            .collect(),
    }
}

fn statement_records(vk: &VerifyingKey, public: &Rooted) -> Vec<Record> {
    verifier_core::statement_records(vk, &public.public, &public.memory_roots)
}

fn record_chain(vk: &VerifyingKey, public: &Rooted) -> Vec<Digest> {
    verifier_core::record_chain(vk, &public.public, &public.memory_roots)
}

// ---------------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------------

/// Eight distinct nonzero lanes, apart for every seed.
fn digest(seed: u64) -> Digest {
    core::array::from_fn(|i| Fp::from_u64(100 * seed + i as u64 + 1))
}

fn identity(seed: u64) -> ProgramIdentity {
    ProgramIdentity(digest(seed))
}

/// An `Fp2` with both lanes nonzero and apart.
fn x(v: u64) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(v),
        c1: Fp::from_u64(v + 1_000),
    }
}

/// A node at layer 3 admitting the identities of seeds 1 to `count`.
fn input(count: usize) -> NodeInput {
    NodeInput {
        layer: 3,
        admitted: (1..=count as u64).map(identity).collect(),
    }
}

fn journal() -> NodeJournal {
    NodeJournal {
        fam: input(3).fam(),
        layer: 3,
        setup: SetupClaim {
            rho: core::array::from_fn(|i| x(10 + i as u64)),
            s: x(40),
        },
        nblocks: 2,
        blocks: digest(5),
        nsegs: 1,
        segs: digest(6),
    }
}

fn glob() -> GlobalChallenges {
    GlobalChallenges {
        memory: core::array::from_fn(|i| x(50 + i as u64)),
        digest: x(60),
    }
}

/// The batch `[4, 9)` of the block of identity 7, with the strings given.
fn segment(input: Option<Digest>, output: Option<Digest>) -> Segment {
    Segment {
        identity: identity(7),
        glob: glob(),
        a: 4,
        b: 9,
        chain_a: digest(8),
        chain_b: digest(9),
        read: x(70),
        write: x(71),
        input,
        output,
    }
}

fn claim(seed: u64) -> BlockClaim {
    BlockClaim {
        identity: identity(seed),
        io: digest(seed + 50),
    }
}

/// Two claims, then three segments: with the input's digest, with neither
/// string, with the output's.
fn lists() -> NodeLists {
    NodeLists {
        claims: vec![claim(11), claim(12)],
        segments: vec![
            segment(Some(digest(13)), None),
            segment(None, None),
            segment(None, Some(digest(14))),
        ],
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

/// A named change to a value: a row of the tables of fields a digest moves
/// with.
type Tamper<T> = (&'static str, fn(&mut T));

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

/// §1.2: the journal is 572 bytes, its fields in order.
#[test]
fn a_journal_round_trips_in_572_bytes() {
    for layer in [1, 3, 255] {
        let j = NodeJournal { layer, ..journal() };
        let bytes = j.to_bytes();
        assert_eq!(bytes.len(), NODE_JOURNAL_BYTES);
        assert_eq!(NodeJournal::from_bytes(&bytes), Ok(j));
    }

    let j = journal();
    let bytes = j.to_bytes();
    let lanes = |d: &Digest| d.iter().flat_map(|l| l.to_bytes()).collect::<Vec<u8>>();
    assert_eq!(bytes[..4], 3u32.to_le_bytes());
    assert_eq!(bytes[4..68], lanes(&j.fam));
    assert_eq!(bytes[68..84], x(10).to_bytes());
    assert_eq!(bytes[404..420], x(31).to_bytes());
    assert_eq!(bytes[420..436], x(40).to_bytes());
    assert_eq!(bytes[436..440], 2u32.to_le_bytes());
    assert_eq!(bytes[440..444], 1u32.to_le_bytes());
    assert_eq!(bytes[444..508], lanes(&digest(5)));
    assert_eq!(bytes[508..], lanes(&digest(6)));
}

/// §10.2: a segment is 330 bytes and 64 more a present string, a presence
/// byte before each.
#[test]
fn a_segment_round_trips_with_and_without_its_strings() {
    for (input, output) in [
        (None, None),
        (Some(digest(13)), None),
        (None, Some(digest(14))),
        (Some(digest(13)), Some(digest(14))),
    ] {
        let s = segment(input, output);
        let bytes = s.to_bytes();
        let present = input.is_some() as usize + output.is_some() as usize;
        assert_eq!(bytes.len(), 330 + 64 * present);
        assert_eq!(bytes[160..164], 4u32.to_le_bytes());
        assert_eq!(bytes[164..168], 9u32.to_le_bytes());
        assert_eq!(bytes[328], input.is_some() as u8);
        assert_eq!(Segment::from_bytes(&bytes), Ok(s));
    }
}

/// The lists beside a node proof: claims then segments, each a list, empty
/// ones included.
#[test]
fn node_lists_round_trip() {
    let l = lists();
    let bytes = l.to_bytes();
    assert_eq!(bytes.len(), 4 + 2 * 128 + 4 + (394 + 330 + 394));
    assert_eq!(NodeLists::from_bytes(&bytes), Ok(l));

    let empty = NodeLists::default();
    assert_eq!(empty.to_bytes(), [0u8; 8]);
    assert_eq!(NodeLists::from_bytes(&[0u8; 8]), Ok(empty));
}

// ---------------------------------------------------------------------------
// Refusals
// ---------------------------------------------------------------------------

/// §10.5: a `count` of 0 or 17 is refused; 16 is the most.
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
    // The first lane of slot 3, the first past the count, and the last lane
    // of the last slot.
    for at in [4 + 3 * 64, NODE_INPUT_BYTES - 12] {
        let mut bytes = input(3).to_bytes();
        bytes[at] = 1;
        assert_eq!(
            NodeInput::from_bytes(&bytes),
            Err("an identity past a node's count is not zero"),
            "byte {at}"
        );
    }
    // A zero identity inside the count is an identity like any other.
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
}

/// §9: a lane at or above `p` is refused, never reduced, wherever it lies.
#[test]
fn every_form_refuses_a_lane_at_or_above_p() {
    for lane in [P, u64::MAX.to_le_bytes()] {
        // The input: the first identity's first lane, and a lane past the
        // count, which is read before it is held to zero.
        for at in [4, 4 + 5 * 64] {
            let mut bytes = input(3).to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                NodeInput::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "input byte {at}"
            );
        }
        // The journal: `fam`'s first lane, the last coordinate of `ρ`, and
        // `segs`' last lane.
        for at in [4, 412, NODE_JOURNAL_BYTES - 8] {
            let mut bytes = journal().to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                NodeJournal::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "journal byte {at}"
            );
        }
        // A segment: `glob`'s digest and the input string's first lane.
        for at in [144, 329] {
            let mut bytes = segment(Some(digest(13)), None).to_bytes();
            bytes[at..at + 8].copy_from_slice(&lane);
            assert_eq!(
                Segment::from_bytes(&bytes),
                Err(NOT_CANONICAL),
                "segment byte {at}"
            );
        }
        // The lists: the second claim's `io`.
        let mut bytes = lists().to_bytes();
        bytes[196..204].copy_from_slice(&lane);
        assert_eq!(NodeLists::from_bytes(&bytes), Err(NOT_CANONICAL));
    }
}

/// §9: a presence byte is 0 or 1, and a list's count is refused when the
/// bytes left cannot hold it, before anything is reserved for it.
#[test]
fn a_presence_byte_and_a_list_count_are_held_to_their_bytes() {
    for flag in [2u8, 255] {
        let mut bytes = segment(None, None).to_bytes();
        bytes[328] = flag;
        assert_eq!(
            Segment::from_bytes(&bytes),
            Err("a presence byte is not 0 or 1")
        );
    }
    let longer = Err("a count is longer than the bytes left");
    let mut bytes = lists().to_bytes();
    bytes[..4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(NodeLists::from_bytes(&bytes), longer);
    // The segments' count, after the two claims: four where three are.
    let mut bytes = lists().to_bytes();
    bytes[260..264].copy_from_slice(&4u32.to_le_bytes());
    assert_eq!(NodeLists::from_bytes(&bytes), longer);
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
/// then 16 identity slots, zero past the count; the count is in the
/// message, so a list and the list with a zero identity more differ.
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
    // The order of the list is in the message too.
    let mut swapped = i.admitted.clone();
    swapped.swap(0, 2);
    assert_ne!(fam_digest(&swapped), i.fam());
}

/// §3.2: a seal is one `NODE_SEAL` message, its kind then its lanes, and the
/// eight kinds keep seals of one record apart.
#[test]
fn a_seal_is_one_node_seal_message_led_by_its_kind() {
    let lanes: Vec<Fp> = (1..=33).map(Fp::from_u64).collect();
    let mut message = vec![Fp::from_u64(kind::LEDGER)];
    message.extend(&lanes);
    assert_eq!(
        seal(kind::LEDGER, &lanes),
        by_hand(tags::NODE_SEAL, &message)
    );
    assert_eq!(
        seal(kind::CLAIM, &[]),
        by_hand(tags::NODE_SEAL, &[Fp::from_u64(kind::CLAIM)])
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
    ];
    let seals: Vec<Digest> = kinds.iter().map(|k| seal(*k, &lanes)).collect();
    for (i, a) in seals.iter().enumerate() {
        assert_ne!(*a, ZERO_DIGEST);
        for b in &seals[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

/// §1.2: `b_{j+1}` is one `BLOCK_CLAIM` message `[b_j, identity, io]` from
/// `b_0 = 0`, and the chain is its claims' in their order.
#[test]
fn the_claims_chain_is_one_block_claim_message_a_link() {
    let claims = [claim(1), claim(2), claim(3)];
    let mut b = ZERO_DIGEST;
    for c in &claims {
        let mut lanes = b.to_vec();
        lanes.extend(c.identity.0);
        lanes.extend(c.io);
        assert_eq!(lanes.len(), 24);
        assert_eq!(c.lanes()[..], lanes[8..]);
        let next = by_hand(tags::BLOCK_CLAIM, &lanes);
        assert_eq!(blocks_link(&b, c), next);
        b = next;
    }
    assert_eq!(blocks_chain(&claims), b);
    assert_eq!(blocks_chain(&[]), ZERO_DIGEST);
    assert_ne!(blocks_chain(&[claims[1], claims[0], claims[2]]), b);
    assert_ne!(blocks_chain(&claims[..2]), b);
}

/// §1.2 and proof.md §10.2: a segment's 60 lanes are its fields in order,
/// each string a presence lane and 8 lanes; `g_{j+1}` is one `SEGMENT`
/// message `[g_j, those lanes]`.
#[test]
fn the_segments_chain_is_one_segment_message_a_link() {
    let s = segment(Some(digest(13)), None);
    let mut lanes = identity(7).0.to_vec();
    for v in (50..55).map(x).chain([x(60)]) {
        lanes.extend([v.c0, v.c1]);
    }
    lanes.extend([Fp::from_u64(4), Fp::from_u64(9)]);
    lanes.extend(digest(8));
    lanes.extend(digest(9));
    lanes.extend([x(70).c0, x(70).c1, x(71).c0, x(71).c1]);
    lanes.push(Fp::ONE);
    lanes.extend(digest(13));
    lanes.push(Fp::ZERO);
    lanes.extend(ZERO_DIGEST);
    assert_eq!(lanes.len(), Segment::LANES);
    assert_eq!(s.lanes()[..], lanes[..]);

    let g = digest(20);
    let mut message = g.to_vec();
    message.extend(&lanes);
    assert_eq!(segment_link(&g, &s), by_hand(tags::SEGMENT, &message));

    let segs = [s.clone(), segment(None, None)];
    assert_eq!(
        segments_chain(&segs),
        segment_link(&segment_link(&ZERO_DIGEST, &segs[0]), &segs[1])
    );
    assert_eq!(segments_chain(&[]), ZERO_DIGEST);
    // An absent string and a present zero digest are apart by the presence
    // lane alone.
    assert_ne!(
        segment(None, None).lanes(),
        segment(Some(ZERO_DIGEST), None).lanes()
    );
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
    let groups = [
        tags::MEMORY_COMMITMENT,
        tags::WITNESS_COMMITMENT,
        tags::SETUP_COMMITMENT,
    ];
    for tag in groups {
        assert_eq!(commitment_digest(tag, &c), by_hand(tag, &payloads));
    }
    assert_ne!(
        commitment_digest(tags::MEMORY_COMMITMENT, &c),
        commitment_digest(tags::SETUP_COMMITMENT, &c)
    );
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
        string_digest(streams[0], bytes),
        string_digest(streams[1], bytes)
    );
    assert_ne!(
        string_digest(streams[0], b"abc"),
        string_digest(streams[0], b"abc\0")
    );
}

// ---------------------------------------------------------------------------
// Records and the record chain
// ---------------------------------------------------------------------------

fn record() -> Record {
    Record {
        position: 5,
        family: family::ZERO_WINDOWS,
        trace_vars: 16,
        index: 2,
        window: 40,
        d_m: digest(30),
        d_s: digest(31),
        roots: [x(32), x(33)],
    }
}

/// proof.md §10.1: a record is 25 lanes, `[i, family, trace_vars, index,
/// window, d_M, d_S, read_root, write_root]`, and `h_{i+1}` one
/// `SHARD_RECORD` message `[h_i, record_i]`.
#[test]
fn a_record_link_is_one_shard_record_message_of_33_lanes() {
    let h = digest(34);
    let mut lanes = h.to_vec();
    lanes.extend([5, family::ZERO_WINDOWS as u64, 16, 2, 40].map(Fp::from_u64));
    lanes.extend(digest(30));
    lanes.extend(digest(31));
    lanes.extend([x(32).c0, x(32).c1, x(33).c0, x(33).c1]);
    assert_eq!(lanes.len(), 8 + Record::LANES);
    assert_eq!(record().lanes()[..], lanes[8..]);
    assert_eq!(
        record_link(&h, &record()),
        by_hand(tags::SHARD_RECORD, &lanes)
    );
}

/// Every field of a record moves its link, and so does the chain before it.
#[test]
fn a_record_link_moves_with_every_field() {
    let h = digest(34);
    let base = record_link(&h, &record());
    let fields: [Tamper<Record>; 9] = [
        ("position", |r| r.position += 1),
        ("family", |r| r.family = family::ADVICE_WINDOWS),
        ("trace_vars", |r| r.trace_vars += 1),
        ("index", |r| r.index += 1),
        ("window", |r| r.window += 1),
        ("d_M", |r| r.d_m[7] += Fp::ONE),
        ("d_S", |r| r.d_s[0] += Fp::ONE),
        ("read_root", |r| r.roots[0].c1 += Fp::ONE),
        ("write_root", |r| r.roots[1].c0 += Fp::ONE),
    ];
    for (name, tamper) in fields {
        let mut r = record();
        tamper(&mut r);
        assert_ne!(record_link(&h, &r), base, "{name}");
    }
    assert_ne!(record_link(&digest(35), &record()), base);
}

/// [`vk`]'s statement with a shard of each of its families: an init shard,
/// a zero window at window 40, two add/sub shards, the public pair and an
/// advice window, in statement order. The window rules are not the record
/// chain's: nothing here asks whether 40 is a window they admit.
fn every_family() -> Rooted {
    let mut s = statement();
    // Config order: ADD, INIT, ZERO, PIN, POUT, ADV.
    s.shard_counts = vec![2, 1, 1, 1, 1, 1];
    s.order = vec![INIT, ZERO, ADD, ADD, PIN, POUT, ADV];
    s.windows = vec![40];
    s.memory_commitments = vec![
        memory_zeros(INIT, 16),
        memory_zeros(ZERO, 16),
        memory_zeros(ADD, 20),
        memory_zeros(ADD, 20),
        memory_zeros(PIN, PUB_VARS),
        memory_zeros(POUT, PUB_VARS),
        memory_zeros(ADV, 16),
    ];
    s.memory_roots = (0..7).map(|i| [x(2 * i + 1), x(2 * i + 2)]).collect();
    s
}

/// proof.md §1.2 and §10.1: one record a position in statement order, each
/// with its family, index, height, window, the statement's commitment and
/// roots and its family's setup commitment from the key.
#[test]
fn statement_records_are_its_positions_in_statement_order() {
    let (vk, public) = (vk(), every_family());
    let records = statement_records(&vk, &public);
    let expected = [
        (INIT, 16, 0, 0),
        (ZERO, 16, 0, 40),
        (ADD, 20, 0, 0),
        (ADD, 20, 1, 0),
        (PIN, PUB_VARS, 0, family::PUBLIC_INPUT_WINDOW),
        (POUT, PUB_VARS, 0, family::PUBLIC_OUTPUT_WINDOW),
        (ADV, 16, 0, advice_first_window(1 << 16)),
    ];
    assert_eq!(records.len(), expected.len());
    let setup = |f: u32| {
        let j = vk.config.families.iter().position(|(g, _)| *g == f);
        commitment_digest(tags::SETUP_COMMITMENT, &vk.setup_commitments[j.unwrap()])
    };
    for (i, (r, (family, trace_vars, index, window))) in records.iter().zip(expected).enumerate() {
        assert_eq!(
            (r.position, r.family, r.trace_vars, r.index, r.window),
            (i as u32, family, trace_vars, index, window),
            "position {i}"
        );
        assert_eq!(
            r.d_m,
            commitment_digest(tags::MEMORY_COMMITMENT, &public.memory_commitments[i])
        );
        assert_eq!(r.d_s, setup(family), "position {i}");
        assert_eq!(r.roots, public.memory_roots[i]);
    }
}

/// §10.1: the chain is `h_0 = 0`, then one link a record, `n + 1` digests.
#[test]
fn the_record_chain_links_every_record_from_zero() {
    let (vk, public) = (vk(), every_family());
    let records = statement_records(&vk, &public);
    let chain = record_chain(&vk, &public);
    assert_eq!(chain.len(), records.len() + 1);
    assert_eq!(chain[0], ZERO_DIGEST);
    for (i, r) in records.iter().enumerate() {
        assert_eq!(chain[i + 1], record_link(&chain[i], r), "position {i}");
    }
}

/// `h_n` moves with every field a record reads of the statement and the key:
/// a memory commitment, a setup commitment, a root, the window list, a
/// family's height, and the order, which moves families, indices and
/// positions. A setup commitment of a family with no shard is read by no
/// record.
#[test]
fn the_record_chain_moves_with_every_field_of_a_record() {
    let h_n = |vk: &VerifyingKey, public: &Rooted| *record_chain(vk, public).last().unwrap();
    let (vk, public) = (vk(), every_family());
    let base = h_n(&vk, &public);

    let one = || Commitment(vec![vec![Fp::ONE]]);
    let statements: [Tamper<Rooted>; 5] = [
        ("d_M", |s| {
            s.memory_commitments[3] = Commitment(vec![vec![Fp::ONE]])
        }),
        ("read_root", |s| s.memory_roots[6][0].c0 += Fp::ONE),
        ("write_root", |s| s.memory_roots[0][1].c1 += Fp::ONE),
        ("window", |s| s.windows[0] += 1),
        // One add/sub shard fewer and one advice window more: position 3
        // changes family, and position 6 index.
        ("order", |s| {
            s.shard_counts = vec![1, 1, 1, 1, 1, 2];
            s.order[3] = ADV;
        }),
    ];
    for (name, tamper) in statements {
        let mut s = public.clone();
        tamper(&mut s);
        assert_ne!(h_n(&vk, &s), base, "{name}");
    }

    // `d_S`: add/sub's setup commitment, config family 0.
    let mut k = vk.clone();
    k.setup_commitments[0] = one();
    assert_ne!(h_n(&k, &public), base, "d_S");
    // `trace_vars`: add/sub's height, which moves no window.
    let mut k = vk.clone();
    k.config.families[0].1 = 1 << 18;
    assert_ne!(h_n(&k, &public), base, "trace_vars");

    // `statement()` has no zero window: the zero family's setup commitment,
    // config family 2, is no record's.
    let plain = statement();
    let mut k = vk.clone();
    k.setup_commitments[2] = one();
    assert_eq!(h_n(&k, &plain), h_n(&vk, &plain));
}
