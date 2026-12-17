//! The core's wire forms, `docs/spec/proof.md` §9, and a key's load
//! rules, §7.2: every value round-trips byte for byte, and every refusal is an
//! `Err` naming what it refused — never a panic.

mod common;

use std::sync::Arc;

use common::{jbs_vk, shell, statement, vk, ADD, JBS};
use constants::{family, lookup_channel};
use field::{Fp, Fp2};
use gkr_verify::{GkrProof, SumcheckProof};
use pcs_verify::proof::{Fold, Merge, Scan};
use pcs_verify::SETUP_LEN;
use verifier_core::wire::{Reader, Writer};
use verifier_core::wrap::{Record, JOURNAL_MAX, OUT_LANES};
use verifier_core::{
    identity_digest, read_opening, write_opening, BlockProof, Commitment, Opening, ProgramIdentity,
    PublicInputs, Setup, SetupClaim, ShardProof, VerifyingKey, VmConfig, SETUP_VARS,
};

/// A commitment's bytes: its count, then each payload's count and lanes.
fn commitment_bytes(c: &Commitment) -> usize {
    4 + c.0.iter().map(|p| 4 + 8 * p.len()).sum::<usize>()
}

/// An integer, embedded in `Fp2`.
fn x(v: u64) -> Fp2 {
    Fp::from_u64(v).into()
}

/// The largest `Fp2` value: both halves `p − 1`.
const TOP: Fp2 = Fp2 {
    c0: Fp::MINUS_ONE,
    c1: Fp::MINUS_ONE,
};

fn round_trip_proof() -> ShardProof {
    let mut p = shell(&vk(), &statement());
    p.gkr = GkrProof {
        layers: vec![
            SumcheckProof {
                rounds: vec![[x(1), x(2), x(3), TOP]],
                final_evals: vec![x(5), x(6)],
            },
            SumcheckProof {
                rounds: vec![],
                final_evals: vec![x(7)],
            },
        ],
    };
    p.outputs = vec![x(8), TOP];
    p
}

/// An opening of one fold whose opening is two payloads and whose scan is one
/// round, and whose merge is one round, every other field empty or zero:
/// enough that its bytes are not the empty opening's, and that a fold's scan
/// and the terminal's merge round-trip.
fn one_fold_opening() -> Opening {
    let payload = |v: u64| vec![Fp::from_u64(v); 16];
    let mut proof = Opening::default();
    proof.folds.push(Fold {
        tensor: None,
        opening: vec![payload(1), payload(2)],
        nonce: 3,
        successor: vec![payload(4)],
        norm: None,
        range: Vec::new(),
        fused: Vec::new(),
        value: x(5),
        setup: Scan {
            sigma: x(6),
            rounds: vec![vec![x(7), x(8)]],
            s: x(9),
        },
    });
    proof.terminal.merge = Merge {
        rounds: vec![vec![x(10), x(11)]],
        s: x(12),
    };
    proof
}

/// An opening's own encoding, `write_opening`'s.
fn opening_bytes(o: &Opening) -> Vec<u8> {
    let mut w = Writer::new();
    write_opening(&mut w, o);
    w.bytes
}

/// A block's encoding up to its openings: everything `BlockProof::to_bytes`
/// writes before the batch count.
fn without_openings(b: &BlockProof) -> Vec<u8> {
    let mut w = Writer::new();
    w.bytes(&b.config.to_bytes());
    w.bytes(&b.statement.to_bytes());
    w.count(b.shards.len());
    for p in &b.shards {
        w.bytes(&p.to_bytes());
    }
    w.bytes
}

/// Every type round-trips byte for byte, and its encoding is its only one.
#[test]
fn every_value_round_trips_byte_for_byte() {
    let public = statement();
    let bytes = public.to_bytes();
    assert_eq!(PublicInputs::from_bytes(&bytes), Ok(public.clone()));
    assert_eq!(PublicInputs::from_bytes(&bytes).unwrap().to_bytes(), bytes);

    let proof = round_trip_proof();
    let bytes = proof.to_bytes();
    assert_eq!(ShardProof::from_bytes(&bytes), Ok(proof.clone()));
    assert_eq!(ShardProof::from_bytes(&bytes).unwrap().to_bytes(), bytes);

    // Blocks of no batch (and no shard), of one, and of two — `K + 1`
    // shards, the runs of `K` — one of whose openings is not empty.
    let k = constants::K;
    let mut two = common::wide_block(k - 2, &[[0, k], [k, k + 1]]);
    two.openings[1].opening = one_fold_opening();
    for block in [common::shardless_block(&[]), common::block(&[[0, 4]]), two] {
        let bytes = block.to_bytes();
        assert_eq!(BlockProof::from_bytes(&bytes), Ok(block.clone()));
        assert_eq!(BlockProof::from_bytes(&bytes).unwrap().to_bytes(), bytes);
    }

    let mut setups = Vec::new();
    for key in [vk(), jbs_vk()] {
        assert_eq!(key.check(), Ok(()));
        let bytes = key.to_bytes();
        // The setup is not on the wire: the loader attaches it, the setup's
        // first `SETUP_LEN` coefficients whatever the key.
        let back = VerifyingKey::from_bytes(&bytes).expect("the key loads");
        assert_eq!(back.pcs, Setup::expand(SETUP_LEN));
        assert_eq!(
            VerifyingKey {
                pcs: key.pcs.clone(),
                ..back.clone()
            },
            key
        );
        assert_eq!(back.to_bytes(), bytes);
        setups.push(back.pcs);
    }
    // Expanded once a process: every key holds the one expansion.
    assert!(Arc::ptr_eq(setups[0].prefix(), setups[1].prefix()));
}

/// W's key carries its prefix group's commitment after its circuits, and W's
/// record reads back from the one form its windows hold
/// (`docs/spec/proof.md` §10.5).
#[test]
fn w_key_and_record_round_trip() {
    let mut key = vk();
    let plain = key.to_bytes().len();
    key.prefix = Some(Commitment(vec![vec![Fp::from_u64(5); 3]]));
    let bytes = key.to_bytes();
    assert_eq!(
        bytes.len(),
        plain + commitment_bytes(key.prefix.as_ref().unwrap())
    );
    assert_eq!(VerifyingKey::from_bytes(&bytes).unwrap(), key);

    let record = Record {
        fam: [Fp::from_u64(3); 8],
        identity: ProgramIdentity([-Fp::ONE; 8]),
        claim: SetupClaim {
            rho: [x(7); SETUP_VARS],
            s: x(9),
        },
        input: (0..300).map(|i| i as u8).collect(),
        journal: vec![0xFF; JOURNAL_MAX],
    };
    let [input, output] = record.windows().unwrap();
    assert_eq!((input.len(), output.len()), (16_380, 4 + 8 * OUT_LANES));
    assert_eq!(Record::read(&input, &output), Some(record.clone()));
    // A lane's top byte, and a lane past the input, are zero in the one form.
    for at in [11, 4 + 8 * 115] {
        let mut bad = input.clone();
        bad[at] = 1;
        assert_eq!(Record::read(&bad, &output), None);
    }
    let long = Record {
        journal: vec![0; JOURNAL_MAX + 1],
        ..record
    };
    assert_eq!(long.windows(), None);
}

/// The layouts are §9's, read back field by field from the bytes.
#[test]
fn the_layouts_are_the_specs() {
    let proof = round_trip_proof();
    let b = proof.to_bytes();
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    assert_eq!(u32_at(0), ADD);
    assert_eq!(u32_at(4), 0);
    assert_eq!(&b[8..24], &proof.global_digest.to_bytes());
    // The witness commitment: its slice count, then each payload.
    let w = &proof.witness_commitment;
    assert_eq!(u32_at(24) as usize, w.0.len());
    assert_eq!(u32_at(28) as usize, w.0[0].len());
    let outputs = 24 + commitment_bytes(w);
    assert_eq!(u32_at(outputs), 2);
    let gkr = outputs + 4 + 2 * 16;
    assert_eq!(u32_at(gkr), 2, "two transitions");
    assert_eq!(u32_at(gkr + 4), 1, "transition 0's one round");
    // The proof ends with its GKR proof: it carries no opening.
    assert_eq!(b.len(), gkr + 4 + (4 + 4 * 16 + 4 + 2 * 16) + (4 + 4 + 16));

    // A status of its own, so that the bytes below are found by value: the
    // wire form carries any status, and step 0 is what refuses one but 0.
    let mut public = statement();
    public.exit_status = 42;
    public.boundary.reg_values[9] = 42;
    let b = public.to_bytes();
    // input (4 + 3), output (4), status, counts (4 + 24 — six families), the
    // order (4 + 16 — four positions), windows (4), then the 95 boundary
    // scalars of 8 bytes: x10's low word is scalar 33 + 9.
    let order = 7 + 4 + 4 + (4 + 4 * 6);
    let boundary = order + (4 + 4 * 4) + 4;
    assert_eq!(u32::from_le_bytes(b[11..15].try_into().unwrap()), 42);
    let u32_of = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    assert_eq!(u32_of(order), 4, "one order entry a position");
    assert_eq!(
        (0..4)
            .map(|i| u32_of(order + 4 + 4 * i))
            .collect::<Vec<_>>(),
        public.order,
        "each position's family, in statement order"
    );
    assert_eq!(
        &b[boundary + 8 * 42..boundary + 8 * 43],
        &Fp::from_u64(42).to_bytes()
    );
    // Four positions' memory commitments, and nothing after them: the roots
    // are each shard proof's, no field of the statement.
    let commitments = boundary + 95 * 8;
    assert_eq!(
        u32::from_le_bytes(b[commitments..commitments + 4].try_into().unwrap()),
        4
    );
    let end = commitments
        + 4
        + public
            .memory_commitments
            .iter()
            .map(commitment_bytes)
            .sum::<usize>();
    assert_eq!(b.len(), end);

    // The key: the header up to the setup commitments, one per family, then
    // the circuits.
    let key = jbs_vk();
    let b = key.to_bytes();
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    assert_eq!(u32_at(0), family::CODE_VERSION);
    let config = key.config.to_bytes();
    assert_eq!(u32_at(4) as usize, config.len());
    assert_eq!(&b[8..8 + config.len()], &config);
    let mut at = 8 + config.len();
    assert_eq!(u32_at(at), 0x1_0000, "the entry pc");
    assert_eq!(&b[at + 4..at + 68], &key.identity.to_bytes());
    at += 68;
    assert_eq!(
        u32_at(at),
        key.config.families.len() as u32,
        "one setup commitment per family"
    );
    at += 4 + key
        .setup_commitments
        .iter()
        .map(commitment_bytes)
        .sum::<usize>();
    assert_eq!(
        u32_at(at),
        key.config.families.len() as u32,
        "one circuit per family"
    );
    assert_eq!(u32_at(at + 4), family::ADD_SUB_LUI_AUIPC);
    let artifact = key.circuits[0].artifact.to_bytes();
    assert_eq!(u32_at(at + 8) as usize, artifact.len());
    assert_eq!(&b[at + 12..at + 12 + artifact.len()], &artifact);
}

/// A block's openings, `docs/spec/proof.md` §9, after its shards: the batch
/// count, then per batch `a`, `b` and its opening as a byte string,
/// `write_opening`'s bytes, 12 bytes and the opening's. No batch carries a
/// shape. The empty opening is a terminal and no fold.
#[test]
fn a_block_s_openings_are_the_specs_layout() {
    let mut block = common::block(&[[0, 1], [1, 4]]);
    block.openings[1].opening = one_fold_opening();
    let b = block.to_bytes();
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());

    // The config, the statement and the shards, as before.
    let config = block.config.to_bytes();
    assert_eq!(u32_at(0) as usize, config.len());
    assert_eq!(&b[4..4 + config.len()], &config);
    let mut at = 4 + config.len();
    let statement = block.statement.to_bytes();
    assert_eq!(u32_at(at) as usize, statement.len());
    at += 4 + statement.len();
    assert_eq!(u32_at(at), 4, "four shard proofs");
    at += 4;
    for p in &block.shards {
        let shard = p.to_bytes();
        assert_eq!(u32_at(at) as usize, shard.len());
        assert_eq!(&b[at + 4..at + 4 + shard.len()], &shard);
        at += 4 + shard.len();
    }
    assert_eq!(at, without_openings(&block).len());

    // Two batches, each `a` and `b`, then its opening's length and bytes.
    assert_eq!(u32_at(at), 2, "two batches");
    at += 4;
    for (batch, [a, end]) in block.openings.iter().zip([[0, 1], [1, 4]]) {
        assert_eq!((u32_at(at), u32_at(at + 4)), (a, end));
        at += 8;
        let opening = opening_bytes(&batch.opening);
        assert_eq!(u32_at(at) as usize, opening.len());
        assert_eq!(&b[at + 4..at + 4 + opening.len()], &opening);
        at += 4 + opening.len();
    }
    assert_eq!(b.len(), at);
    // The empty opening: no prefix value or fold, then the terminal — its
    // tensor's partials and rounds, its partials, nonce, response (a byte and
    // an empty Rice code), quotients and scan, and its merge's rounds and `s*`.
    assert_eq!(
        opening_bytes(&Opening::default()).len(),
        4 + 4 + (2 * 16 + 4) + 4 + 4 + (1 + 4) + 4 + (16 + 4 + 16) + (4 + 16)
    );
}

/// The block reader refuses, `docs/spec/proof.md` §9: a batch count past the
/// bytes left, a batch cut short, a batch with a shape's presence byte after
/// its range — the batch shapes' format — an opening with a byte after it,
/// and the encodings of the format before opening batches — a block with no
/// `openings`, and shard proofs with their opening inside — each by name.
#[test]
fn the_block_reader_refuses_what_is_not_a_batch() {
    let block = common::block(&[[0, 1], [1, 4]]);
    let bytes = block.to_bytes();
    let head = without_openings(&block).len();

    // The count: at `u32::MAX`, longer than the bytes left; at one batch
    // more than there are, the third batch's bytes missing.
    for (count, refusal) in [
        (u32::MAX, "a count is longer than the bytes left"),
        (3, "truncated"),
    ] {
        let mut b = bytes.clone();
        b[head..head + 4].copy_from_slice(&count.to_le_bytes());
        assert_eq!(BlockProof::from_bytes(&b), Err(refusal), "count {count}");
    }

    // A batch cut short: at every length from its `a` to its opening's last
    // byte.
    for cut in head + 4..bytes.len() {
        assert!(
            BlockProof::from_bytes(&bytes[..cut]).is_err(),
            "the batches cut at {cut}"
        );
    }

    // The batch shapes' format: a presence byte, 0, after each batch's `a`
    // and `b`. Read as this format, it shifts every opening's length, and the
    // block does not decode.
    let mut w = Writer::new();
    w.raw(&without_openings(&block));
    w.count(2);
    for batch in &block.openings {
        w.u32(batch.start);
        w.u32(batch.end);
        w.flag(false);
        w.bytes(&opening_bytes(&batch.opening));
    }
    assert!(BlockProof::from_bytes(&w.bytes).is_err());

    // An opening with a byte after it, inside its own length.
    let mut w = Writer::new();
    w.raw(&without_openings(&block));
    w.count(2);
    for batch in &block.openings {
        w.u32(batch.start);
        w.u32(batch.end);
        let mut opening = opening_bytes(&batch.opening);
        opening.push(0);
        w.bytes(&opening);
    }
    assert_eq!(
        BlockProof::from_bytes(&w.bytes),
        Err("bytes follow the value")
    );

    // The format before opening batches: a block that ends with its shards,
    // whose batch count is missing.
    assert_eq!(
        BlockProof::from_bytes(&without_openings(&block)),
        Err("truncated")
    );
    // And its shard proofs, each with an opening appended: refused alone and
    // inside a block, whose first shard is refused first.
    let old_shard = |p: &ShardProof| {
        let mut w = Writer::new();
        w.raw(&p.to_bytes());
        write_opening(&mut w, &Opening::default());
        w.bytes
    };
    assert_eq!(
        ShardProof::from_bytes(&old_shard(&block.shards[0])),
        Err("bytes follow the value")
    );
    let mut w = Writer::new();
    w.bytes(&block.config.to_bytes());
    w.bytes(&block.statement.to_bytes());
    w.count(block.shards.len());
    for p in &block.shards {
        w.bytes(&old_shard(p));
    }
    assert_eq!(
        BlockProof::from_bytes(&w.bytes),
        Err("bytes follow the value")
    );

    // A flipped byte inside an opening is refused or decodes to another
    // opening — which only its verification judges — and never panics. The
    // second batch starts after the count and the first batch's `a`, `b`,
    // length and opening; its opening after its own `a`, `b` and length.
    let second = head + 4 + 12 + opening_bytes(&block.openings[0].opening).len();
    let opening_at = second + 12;
    assert_eq!(
        &bytes[opening_at..],
        &opening_bytes(&block.openings[1].opening)[..]
    );
    for at in opening_at..bytes.len() {
        let mut b = bytes.clone();
        b[at] ^= 0x41;
        if let Ok(back) = BlockProof::from_bytes(&b) {
            assert_ne!(back.openings[1], block.openings[1], "byte {at}");
            assert_eq!(back.shards, block.shards, "byte {at}");
        }
    }
}

/// The terminal on the wire, `docs/spec/proof.md` §9 (`docs/spec/pcs.md`
/// §7.2, R7): after its nonce the response's encoding byte, 0, its one
/// encoding, then the Rice code's bytes; then the quotients, the scan and the
/// merge. It round-trips byte for byte. A response in another encoding is
/// refused by name, never read: the retired lanes form, `1` then the list of
/// its lanes, spliced in for the code, and the bytes 2 and 255.
#[test]
fn a_terminal_round_trips_and_a_response_in_another_encoding_is_refused() {
    let mut o = one_fold_opening();
    let t = &mut o.terminal;
    t.partials = vec![vec![Fp::from_u64(3); 64]; 2];
    t.nonce = 0x0b11_5eed;
    t.response = vec![0xa5, 0x01];
    t.quotients = vec![vec![Fp::from_u64(7); 63]; 3];
    t.setup = Scan {
        sigma: x(8),
        rounds: vec![vec![x(9), x(10)]],
        s: x(11),
    };
    let b = opening_bytes(&o);
    let mut r = Reader::new(&b);
    assert_eq!(read_opening(&mut r), Ok(o.clone()));
    assert_eq!(r.finish(), Ok(()));
    // After the nonce, the encoding byte and the code — its count, then its
    // bytes; then the quotients — their count, each its count and lanes.
    let at = 4 + b
        .windows(4)
        .position(|w| w == 0x0b11_5eedu32.to_le_bytes())
        .expect("the terminal's nonce");
    assert_eq!(b[at], 0);
    assert_eq!(&b[at + 1..at + 5], &2u32.to_le_bytes());
    assert_eq!(&b[at + 5..at + 7], &[0xa5, 0x01]);
    assert_eq!(&b[at + 7..at + 11], &3u32.to_le_bytes(), "three quotients");
    assert_eq!(&b[at + 11..at + 15], &63u32.to_le_bytes());

    let mut lanes = b[..at].to_vec();
    lanes.push(1);
    lanes.extend(2u32.to_le_bytes());
    lanes.extend(Fp::from_u64(1 << 62).to_bytes());
    lanes.extend(Fp::ZERO.to_bytes());
    lanes.extend(&b[at + 7..]);
    let mut other = vec![("the lanes form", lanes)];
    for byte in [2, 255] {
        let mut bad = b.clone();
        bad[at] = byte;
        other.push(("an encoding never defined", bad));
    }
    for (name, bad) in other {
        assert_eq!(
            read_opening(&mut Reader::new(&bad)),
            Err("a response's encoding is not 0"),
            "{name}"
        );
    }
}

/// A base field element marked `k`, its bytes found nowhere else in the
/// openings this file writes.
fn mark(k: u64) -> Fp {
    Fp::from_u64(0x0b10_5eed_0000_0000 | k)
}

/// An extension field element marked `k`.
fn mark2(k: u64) -> Fp2 {
    Fp2 {
        c0: mark(k),
        c1: mark(0x100 | k),
    }
}

/// An opening carrying every message stage B adds, each marked: a fold's
/// scan of two rounds; every partial; the response; two quotients; the
/// terminal's scan; the merge of two rounds.
fn stage_b_opening() -> Opening {
    let mut o = one_fold_opening();
    o.folds[0].setup = Scan {
        sigma: mark2(1),
        rounds: vec![vec![mark2(2), mark2(3)], vec![mark2(4), mark2(5)]],
        s: mark2(6),
    };
    let t = &mut o.terminal;
    t.partials = vec![vec![mark(7); 64]; 2];
    t.nonce = 0x0b11_5eed;
    t.response = vec![0xa5, 0x01];
    t.quotients = vec![vec![mark(10); 63], vec![mark(11); 63]];
    t.setup = Scan {
        sigma: mark2(12),
        rounds: vec![vec![mark2(13), mark2(14)]],
        s: mark2(15),
    };
    t.merge = Merge {
        rounds: vec![vec![mark2(16), mark2(17)], vec![mark2(18), mark2(19)]],
        s: mark2(20),
    };
    o
}

/// **The messages stage B adds are refused on the wire, never by a panic**
/// (`docs/spec/proof.md` §9): an opening carrying a fold's scan, every
/// partial, the response, the quotients, the terminal's scan and the merge
/// round-trips, and is refused cut at every length; with `σ_S`, a scan
/// round's value, `s`, a quotient's coefficient, `σ_T`, a terminal scan
/// round's value, `s_T`, a merge round's value or `s*` at the modulus, as not
/// canonical; and with the count of a fold's scan rounds, of a round's
/// values, of the quotients, of a quotient's coefficients, of the Rice code's
/// bytes, of the terminal's scan rounds or of the merge's rounds at
/// `u32::MAX`, as longer than the bytes left. Every bit of
/// it flipped is refused or reads as another opening, which only its
/// verification judges.
#[test]
fn the_messages_stage_b_adds_are_refused_on_the_wire_never_a_panic() {
    let read = |bytes: &[u8]| read_opening(&mut Reader::new(bytes));
    let mut modulus = Fp::MINUS_ONE.to_bytes();
    modulus[0] += 1;
    let o = stage_b_opening();
    let b = opening_bytes(&o);
    let mut r = Reader::new(&b);
    assert_eq!(read_opening(&mut r), Ok(o.clone()));
    assert_eq!(r.finish(), Ok(()));
    for cut in 0..b.len() {
        assert!(read(&b[..cut]).is_err(), "cut at {cut}");
    }

    // Where each marked message starts: its first lane's first byte.
    let at = |x: Fp| {
        b.windows(8)
            .position(|w| w == x.to_bytes())
            .expect("a marked message")
    };
    let fields = [
        ("σ_S", at(mark(1))),
        ("a fold scan round's value", at(mark(3))),
        ("s", at(mark(6))),
        ("a quotient's coefficient", at(mark(11))),
        ("σ_T", at(mark(12))),
        ("a terminal scan round's value", at(mark(0x100 | 14))),
        ("s_T", at(mark(15))),
        ("a merge round's value", at(mark(18))),
        ("s*", at(mark(0x100 | 20))),
    ];
    for (name, i) in fields {
        let mut bad = b.clone();
        bad[i..i + 8].copy_from_slice(&modulus);
        assert_eq!(
            read(&bad),
            Err("a field element is not canonical"),
            "{name} at the modulus"
        );
    }

    // Each count stage B adds, just before what it counts.
    let nonce = b
        .windows(4)
        .position(|w| w == 0x0b11_5eedu32.to_le_bytes())
        .expect("the terminal's nonce");
    let mut counts = vec![
        ("a fold scan's rounds", at(mark(1)) + 16),
        ("a fold scan round's values", at(mark(2)) - 4),
        ("the quotients", at(mark(10)) - 8),
        ("a quotient's coefficients", at(mark(11)) - 4),
        ("the terminal scan's rounds", at(mark(12)) + 16),
        ("the merge's rounds", at(mark(15)) + 16),
        ("a merge round's values", at(mark(18)) - 4),
    ];
    // After the nonce, the response's encoding byte, then its count.
    counts.push(("the Rice code's bytes", nonce + 5));
    for (name, i) in counts {
        let mut bad = b.clone();
        bad[i..i + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            read(&bad),
            Err("a count is longer than the bytes left"),
            "{name}"
        );
    }

    for byte in 0..b.len() {
        for bit in 0..8 {
            let mut flipped = b.clone();
            flipped[byte] ^= 1 << bit;
            if let Ok(other) = read(&flipped) {
                assert_ne!(other, o, "byte {byte} bit {bit}");
            }
        }
    }
}

/// A fold's opening is one payload an opening slice, `list<list<Fp>>`: two
/// payloads, each after its own count, round-trip byte for byte.
#[test]
fn an_opening_of_two_slices_round_trips() {
    let proof = one_fold_opening();
    let b = opening_bytes(&proof);
    let u32_at = |at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    // No prefix value, the fold count and the tensor's presence byte, then
    // the opening: its payload count, then each payload's count and lanes.
    assert_eq!((u32_at(0), u32_at(4)), (0, 1));
    assert_eq!(u32_at(9), 2, "two opening payloads");
    for (at, lane) in [(13, 1), (13 + 4 + 16 * 8, 2)] {
        assert_eq!(u32_at(at), 16);
        assert_eq!(&b[at + 4..at + 12], &Fp::from_u64(lane).to_bytes());
    }
    let mut r = Reader::new(&b);
    assert_eq!(read_opening(&mut r), Ok(proof));
    assert_eq!(r.finish(), Ok(()));
}

/// Every refusal of the three readers is an `Err`: truncation — at every
/// length for the statement and the proof, and for the key at every length
/// before its circuits and one in 97 after — a trailing byte, a count the bytes
/// left cannot hold, a field element at the modulus, a boundary scalar out of
/// its range, and a key with a bit flipped.
#[test]
fn the_readers_refuse_rather_than_panic() {
    let public = statement().to_bytes();
    let proof = round_trip_proof().to_bytes();
    for cut in 0..public.len() {
        assert!(
            PublicInputs::from_bytes(&public[..cut]).is_err(),
            "public at {cut}"
        );
    }
    for cut in 0..proof.len() {
        assert!(
            ShardProof::from_bytes(&proof[..cut]).is_err(),
            "proof at {cut}"
        );
    }
    let mut long = public.clone();
    long.push(0);
    assert_eq!(
        PublicInputs::from_bytes(&long),
        Err("bytes follow the value")
    );
    let mut long = proof.clone();
    long.push(0);
    assert_eq!(ShardProof::from_bytes(&long), Err("bytes follow the value"));

    // A count far past the bytes: the witness commitment's.
    let mut huge = proof.clone();
    huge[24..28].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        ShardProof::from_bytes(&huge),
        Err("a count is longer than the bytes left")
    );
    // The digest at the modulus, in either half.
    for half in [8, 16] {
        let mut modulus = proof.clone();
        let mut p = Fp::MINUS_ONE.to_bytes();
        p[0] += 1;
        modulus[half..half + 8].copy_from_slice(&p);
        assert_eq!(
            ShardProof::from_bytes(&modulus),
            Err("a field element is not canonical")
        );
    }

    // A boundary timestamp of 2^38 and a boundary value of 2^32.
    let boundary = 7 + 4 + 4 + (4 + 4 * 6) + (4 + 4 * 4) + 4;
    let mut ts = public.clone();
    ts[boundary..boundary + 8].copy_from_slice(&Fp::from_u64(1 << 38).to_bytes());
    assert_eq!(
        PublicInputs::from_bytes(&ts),
        Err("a boundary timestamp is not below 2^38")
    );
    let mut ts = public.clone();
    ts[boundary..boundary + 8].copy_from_slice(&Fp::from_u64((1 << 38) - 1).to_bytes());
    assert!(
        PublicInputs::from_bytes(&ts).is_ok(),
        "2^38 − 1 is a timestamp"
    );
    // A timestamp and a value with their top byte set, whose low bytes are in
    // range: refused, not truncated to the honest statement.
    for (at, reason) in [
        (boundary + 10 * 8, "a boundary timestamp is not below 2^38"),
        (boundary + 42 * 8, "a boundary value word is not below 2^32"),
        (boundary + 73 * 8, "a boundary value word is not below 2^32"),
    ] {
        let mut wide = public.clone();
        wide[at + 7] ^= 1;
        assert_eq!(
            PublicInputs::from_bytes(&wide),
            Err(reason),
            "byte {}",
            at + 7
        );
    }
    // x1's low word, then its high word, at 2^32: each scalar is one word.
    for at in [33, 64] {
        let mut v = public.clone();
        let word = boundary + at * 8;
        v[word..word + 8].copy_from_slice(&Fp::from_u64(1 << 32).to_bytes());
        assert_eq!(
            PublicInputs::from_bytes(&v),
            Err("a boundary value word is not below 2^32"),
            "scalar {at}"
        );
    }

    // Both keys, `jbs_vk`'s with its family reading the generic table.
    for honest in [vk(), jbs_vk()] {
        // Every truncation of everything before the circuits, and one cut in
        // every 97 bytes of the circuits; a trailing byte.
        let key = honest.to_bytes();
        let header = {
            let mut bare = honest.clone();
            bare.circuits.clear();
            bare.to_bytes().len() - 4
        };
        let cuts = (0..header + 4).chain((header + 4..key.len()).step_by(97));
        for cut in cuts {
            assert!(
                VerifyingKey::from_bytes(&key[..cut]).is_err(),
                "key at {cut}"
            );
        }
        let mut long = key.clone();
        long.push(0);
        assert!(VerifyingKey::from_bytes(&long).is_err(), "a trailing byte");

        // A flipped bit is refused, never loaded and never a panic: one bit of
        // every byte before the circuits, the bit rotating with the byte, and
        // every bit of one byte in every 1009 of the circuits. A flip in the
        // counts and lengths up front is where a reader would over-read or
        // over-allocate; anywhere else the identity or the registry's bytes no
        // longer match.
        let header_flips = (0..header).map(|byte| (byte, byte % 8));
        let circuit_flips = (header..key.len())
            .step_by(1009)
            .flat_map(|byte| (0..8).map(move |bit| (byte, bit)));
        for (byte, bit) in header_flips.chain(circuit_flips) {
            let mut flipped = key.clone();
            flipped[byte] ^= 1 << bit;
            assert!(
                VerifyingKey::from_bytes(&flipped).is_err(),
                "byte {byte} bit {bit} flipped still loads"
            );
        }
    }
}

/// A key's load rules, §7.2: each edit to an honest key refused, naming it.
#[test]
fn a_key_that_breaks_a_load_rule_is_refused() {
    let honest = vk();
    let mut cases: Vec<(&str, VerifyingKey)> = Vec::new();

    let mut k = honest.clone();
    k.code_version = 2;
    cases.push(("code version 2", k));
    let mut k = honest.clone();
    k.identity.0[0] += Fp::ONE;
    cases.push(("the identity is not the digest", k));
    let mut k = honest.clone();
    k.entry_pc += 4;
    cases.push(("the identity is not the digest", k));
    let mut k = honest.clone();
    k.circuits.swap(1, 2);
    cases.push(("the key's circuits are not its config's families", k));
    let mut k = honest.clone();
    k.circuits.pop();
    cases.push(("not one circuit per config family", k));
    let mut k = honest.clone();
    k.circuits[0].channels.swap(0, 1);
    cases.push(("the circuit is not the protocol's", k));
    let mut k = honest.clone();
    k.circuits[0].artifact.layers[0].enforcing.pop();
    cases.push(("the circuit is not the protocol's", k));
    let mut k = honest.clone();
    k.circuits[1] = constraints::family_circuit(family::INIT_TEARDOWN, 18).unwrap();
    cases.push(("the circuit is not the protocol's", k));
    // The retired channel 4, named by a channel spec or by a lookup: no
    // circuit of the registry's names it (`constants::lookup_channel::RETIRED`).
    let mut k = honest.clone();
    k.circuits[0].channels[0].channel = lookup_channel::RETIRED[0];
    cases.push(("the circuit is not the protocol's", k));
    let mut k = honest.clone();
    k.circuits[0].artifact.lookups[0].channel = lookup_channel::RETIRED[0];
    cases.push(("the circuit is not the protocol's", k));

    // A config the circuits still match, at another height: the add/sub
    // family has no circuit at 2^18, between its compact form at 2^16 and
    // 2^19.
    let mut k = honest.clone();
    k.config.families[0].1 = 1 << 18;
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    cases.push(("no circuit proves it at height", k));
    let mut k = honest.clone();
    k.setup_commitments.pop();
    cases.push(("not one setup commitment per config family", k));
    let mut k = honest.clone();
    k.setup_commitments[0].0.pop();
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    cases.push(("the setup commitment is not its setup columns' shape", k));
    let mut k = honest.clone();
    k.config.families[1].1 = 1 << 18;
    cases.push(("not one a program derives", k));
    let mut k = honest.clone();
    k.config.bytecode_size_words += 1;
    cases.push(("the identity is not the digest", k));

    for (want, k) in cases {
        let e = k.check().unwrap_err();
        assert!(e.contains(want), "expected `{want}`: {e}");
        assert!(VerifyingKey::from_bytes(&k.to_bytes()).is_err(), "{want}");
    }

    // A key whose config names a family its circuits do not: add/sub's
    // circuit under a config of `JUMP_BRANCH_SLT` alone, whose circuit exists.
    let mut k = honest.clone();
    k.config = VmConfig {
        families: {
            let mut f = vec![(JBS, 1 << 20), (7, 1 << 16), (8, 1 << 16)];
            f.extend(common::window_families(1 << 16));
            f
        },
        bytecode_size_words: 1 << 20,
    };
    k.identity = identity_digest(
        k.code_version,
        &k.config,
        k.entry_pc,
        &k.setup_commitments,
        &k.circuits,
    );
    let e = k.check().unwrap_err();
    assert!(
        e.contains("the key's circuits are not its config's families"),
        "{e}"
    );
    // An in-memory key the decoder could not produce: a channel spec naming
    // an inner column, which no key serializes. The registry refuses it
    // before the identity would hash it.
    let mut k = honest.clone();
    k.circuits[0].channels[0].multiplicity = constraints::PolyAddress::Inner {
        layer: 1,
        offset: 0,
    };
    let e = k.check().unwrap_err();
    assert!(e.contains("the circuit is not the protocol's"), "{e}");
}

/// **A statement of an earlier format does not decode** (`docs/spec/proof.md`
/// §9): the fixed statement order's, with no `order` and its roots listed
/// after its commitments, reads its window list where the order stands and
/// is refused, never read as this format's statement.
#[test]
fn a_statement_of_the_fixed_order_does_not_decode() {
    let public = statement();
    let mut w = Writer::new();
    w.bytes(&public.input);
    w.bytes(&public.output);
    w.u32(public.exit_status);
    w.u32s(&public.shard_counts);
    w.u32s(&public.windows);
    for x in verifier_core::boundary_scalars(&public.boundary) {
        w.fp(x);
    }
    w.count(public.memory_commitments.len());
    for c in &public.memory_commitments {
        verifier_core::write_commitment(&mut w, c);
    }
    w.count(public.memory_commitments.len());
    for _ in &public.memory_commitments {
        w.fp2(Fp2::from(Fp::from_u64(3)));
        w.fp2(Fp2::from(Fp::from_u64(4)));
    }
    assert!(PublicInputs::from_bytes(&w.bytes).is_err());
    // And this format's reads back.
    assert_eq!(PublicInputs::from_bytes(&public.to_bytes()), Ok(public));
}
