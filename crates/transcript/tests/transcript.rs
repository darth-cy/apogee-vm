//! The duplex and its typed messages, by what `docs/spec/transcript.md` §2–§3
//! says of them: that the duplex is Chiesa–Orrù's, what a challenge depends
//! on, what a snapshot resumes, what decoding refuses, and what `io_digest`
//! binds.

use constants::transcript_tags::{
    PUBLIC_INPUTS, PUBLIC_INPUT_STREAM, PUBLIC_OUTPUT_STREAM, SUMCHECK_CHALLENGE, SUMCHECK_ROUND,
    WITNESS_DIGEST,
};
use field::{Fp, Fp2, Fr, A64_C5};
use test_support::Rng;
use transcript::{
    initial_state, io_digest, io_digest_of, poseidon2_bn254_permute, poseidon2_permute,
    string_digest, Suite, Transcript, TranscriptEvent, TranscriptSnapshot, P2BN254_PROTOCOL_ID,
    PROTOCOL_ID, RATE, WIDTH,
};

/// A suite's sponge as a reference writes it, absorbing and squeezing lanes.
trait Model {
    fn absorb(&mut self, input: &[Fp]);
    fn squeeze(&mut self, output: &mut [Fp]);

    fn message(&mut self, tag: u64, n: usize, payload: &[Fp]) {
        self.absorb(&[Fp::from_u64(tag), Fp::from_u64(n as u64)]);
        self.absorb(payload);
    }
}

/// Chiesa–Orrù's duplex as spongefish writes it (`DuplexSponge`: slice absorb
/// and squeeze over `absorb_pos` and `squeeze_pos`), started from §2's state
/// and framed by §3, sharing only the permutation with the crate.
struct Co25 {
    state: [Fp; WIDTH],
    absorb_pos: usize,
    squeeze_pos: usize,
}

impl Co25 {
    fn new() -> Co25 {
        let mut state = [Fp::ZERO; WIDTH];
        for (i, chunk) in PROTOCOL_ID.chunks(7).enumerate() {
            let mut le = [0u8; 8];
            le[..chunk.len()].copy_from_slice(chunk);
            state[RATE + i] = Fp::from_canonical(u64::from_le_bytes(le)).unwrap();
        }
        Co25 {
            state,
            absorb_pos: 0,
            squeeze_pos: RATE,
        }
    }
}

impl Model for Co25 {
    fn absorb(&mut self, mut input: &[Fp]) {
        if input.is_empty() {
            return;
        }
        self.squeeze_pos = RATE;
        while !input.is_empty() {
            if self.absorb_pos == RATE {
                poseidon2_permute(&mut self.state);
                self.absorb_pos = 0;
            } else {
                let n = input.len().min(RATE - self.absorb_pos);
                self.state[self.absorb_pos..self.absorb_pos + n].copy_from_slice(&input[..n]);
                self.absorb_pos += n;
                input = &input[n..];
            }
        }
    }

    fn squeeze(&mut self, mut output: &mut [Fp]) {
        if output.is_empty() {
            return;
        }
        self.absorb_pos = 0;
        while !output.is_empty() {
            if self.squeeze_pos == RATE {
                self.squeeze_pos = 0;
                poseidon2_permute(&mut self.state);
            }
            let n = output.len().min(RATE - self.squeeze_pos);
            let (chunk, rest) = std::mem::take(&mut output).split_at_mut(n);
            chunk.copy_from_slice(&self.state[self.squeeze_pos..self.squeeze_pos + n]);
            self.squeeze_pos += n;
            output = rest;
        }
    }
}

/// P2BN254 as `docs/spec/transcript.md` §6.2 writes it: §3's lanes three to
/// an `Fr`, a partial one zero-filled before a squeeze, into spongefish's
/// duplex over `Fr` at rate 2; each `Fr` squeezed split into its two 127-bit
/// halves, each mod `p`. Shares the permutation and `Fr` with the crate.
struct P2 {
    held: Vec<Fp>,
    state: [Fr; 3],
    absorb_pos: usize,
    squeeze_pos: usize,
}

impl P2 {
    fn new() -> P2 {
        let mut id = [0u8; 32];
        id[..31].copy_from_slice(P2BN254_PROTOCOL_ID);
        let id = Fr::from_bytes(&id).unwrap();
        P2 {
            held: Vec::new(),
            state: [Fr::ZERO, Fr::ZERO, id],
            absorb_pos: 0,
            squeeze_pos: 2,
        }
    }

    fn pack(&mut self) {
        self.held.resize(3, Fp::ZERO);
        let lanes = self.held.drain(..).map(Fp::to_u64).collect::<Vec<_>>();
        self.squeeze_pos = 2;
        if self.absorb_pos == 2 {
            poseidon2_bn254_permute(&mut self.state);
            self.absorb_pos = 0;
        }
        self.state[self.absorb_pos] =
            Fr::from_canonical([lanes[0], lanes[1], lanes[2], 0]).unwrap();
        self.absorb_pos += 1;
    }
}

impl Model for P2 {
    fn absorb(&mut self, input: &[Fp]) {
        for &x in input {
            self.held.push(x);
            if self.held.len() == 3 {
                self.pack();
            }
        }
    }

    fn squeeze(&mut self, output: &mut [Fp]) {
        if !self.held.is_empty() {
            self.pack();
        }
        self.absorb_pos = 0;
        for pair in output.chunks_mut(2) {
            if self.squeeze_pos == 2 {
                poseidon2_bn254_permute(&mut self.state);
                self.squeeze_pos = 0;
            }
            let y = self.state[self.squeeze_pos].to_bytes();
            self.squeeze_pos += 1;
            let low = u128::from_le_bytes(y[..16].try_into().unwrap());
            let high = u128::from_le_bytes(y[16..].try_into().unwrap());
            let halves = [low % (1 << 127), high << 1 | low >> 127];
            for (lane, half) in pair.iter_mut().zip(halves) {
                *lane = Fp::from_canonical((half % A64_C5 as u128) as u64).unwrap();
            }
        }
    }
}

/// The transcript is the CO25 duplex over §3's framing: every challenge and the
/// closing digest agree on seeded scripts whose messages straddle the rate.
#[test]
fn the_duplex_is_chiesa_orrus() {
    conforms(Suite::A64, Co25::new);
}

/// P2BN254 is the same messages packed three lanes an `Fr`, each challenge
/// one `Fr`'s halves and the digest four `Fr`'s, on the same scripts, which
/// end messages and squeeze at every offset of the packing and the rate.
#[test]
fn p2bn254_packs_three_lanes_an_fr_and_splits_each_fr_in_two() {
    conforms(Suite::P2BN254, P2::new);
}

fn conforms<M: Model>(suite: Suite, new: fn() -> M) {
    let mut rng = Rng::new(20261107);
    for _ in 0..64 {
        let (mut t, mut model) = (Transcript::of(suite), new());
        for _ in 0..(rng.next_u64() % 24) {
            let len = (rng.next_u64() % 19) as usize;
            match rng.next_u64() % 4 {
                0 => {
                    let xs: Vec<Fp> = (0..len).map(|_| Fp::from_u64(rng.next_u64())).collect();
                    t.append_scalars(SUMCHECK_ROUND, &xs);
                    model.message(SUMCHECK_ROUND, len, &xs);
                }
                3 => {
                    let lanes: Vec<Fp> =
                        (0..2 * len).map(|_| Fp::from_u64(rng.next_u64())).collect();
                    let xs: Vec<Fp2> = lanes
                        .chunks(2)
                        .map(|c| Fp2 { c0: c[0], c1: c[1] })
                        .collect();
                    t.append_ext(SUMCHECK_ROUND, &xs);
                    model.message(SUMCHECK_ROUND, 2 * len, &lanes);
                }
                1 => {
                    let bytes = rng.next_bytes(len);
                    let lanes: Vec<Fp> = bytes
                        .chunks(7)
                        .map(|c| Fp::from_u64(c.iter().rev().fold(0, |v, &b| (v << 8) | b as u64)))
                        .collect();
                    t.append_bytes(PUBLIC_INPUTS, &bytes);
                    model.message(PUBLIC_INPUTS, len, &lanes);
                }
                _ => {
                    let mut c = [Fp::ZERO; 2];
                    model.absorb(&[Fp::from_u64(SUMCHECK_CHALLENGE)]);
                    model.squeeze(&mut c);
                    assert_eq!(t.challenge(SUMCHECK_CHALLENGE), Fp2 { c0: c[0], c1: c[1] });
                }
            }
        }
        let mut digest = [Fp::ZERO; RATE];
        model.squeeze(&mut digest);
        assert_eq!(t.digest(), digest);
    }
}

fn all_distinct<T: PartialEq + std::fmt::Debug>(xs: &[T]) {
    for (i, x) in xs.iter().enumerate() {
        for (j, y) in xs[..i].iter().enumerate() {
            assert_ne!(x, y, "cases {j} and {i} agree");
        }
    }
}

/// Scripts that differ in any message, by its tag, its length, a value or a
/// split, draw different challenges. Each pair is one the framing has to keep
/// apart, and the 8-lane rate boundary falls inside several of them.
#[test]
fn every_difference_in_the_messages_moves_the_challenge() {
    let a = Fp::from_u64(7);
    let z = Fp::ZERO;
    let scripts: [&dyn Fn(&mut Transcript); 15] = [
        &|_| {},
        &|t| t.append_scalars(SUMCHECK_ROUND, &[]),
        &|t| t.append_scalar(SUMCHECK_ROUND, a),
        &|t| t.append_scalar(WITNESS_DIGEST, a),
        &|t| t.append_scalars(SUMCHECK_ROUND, &[a, z]),
        &|t| {
            t.append_scalar(SUMCHECK_ROUND, a);
            t.append_scalar(SUMCHECK_ROUND, z);
        },
        &|t| t.append_scalars(SUMCHECK_ROUND, &[a; 6]),
        &|t| t.append_scalars(SUMCHECK_ROUND, &[a; 7]),
        &|t| t.append_bytes(PUBLIC_INPUTS, b""),
        &|t| t.append_bytes(PUBLIC_INPUTS, b"abc"),
        &|t| t.append_bytes(PUBLIC_INPUTS, b"abc\0"),
        &|t| {
            t.append_bytes(PUBLIC_INPUTS, b"ab");
            t.append_bytes(PUBLIC_INPUTS, b"c");
        },
        &|t| t.append_bytes(PUBLIC_INPUTS, &[0xff; 7]),
        &|t| t.append_bytes(PUBLIC_INPUTS, &[0xff; 8]),
        &|t| {
            t.challenge(SUMCHECK_CHALLENGE);
        },
    ];
    let drawn: Vec<Fp2> = scripts
        .iter()
        .map(|script| {
            let mut t = Transcript::new();
            script(&mut t);
            t.challenge(SUMCHECK_CHALLENGE)
        })
        .collect();
    all_distinct(&drawn);
}

/// One step of a script that passes the rate boundary at many offsets.
fn step(t: &mut Transcript, i: usize) -> Option<Fp2> {
    match i % 3 {
        0 => t.append_scalars(SUMCHECK_ROUND, &vec![Fp::from_u64(i as u64); i % 11]),
        1 => t.append_bytes(PUBLIC_INPUTS, &vec![i as u8; 3 * i]),
        _ => return Some(t.challenge(SUMCHECK_CHALLENGE)),
    }
    None
}

/// A snapshot taken after any step, through `postcard`, resumes the stream:
/// every later challenge and the digest agree, and the log starts empty. A
/// P2BN254 snapshot, the lanes held for its next `Fr` among it, resumes it too
/// and has no wire form.
#[test]
fn a_snapshot_resumes_the_stream() {
    const STEPS: usize = 30;
    for (suite, cut) in (0..=STEPS).flat_map(|c| [(Suite::A64, c), (Suite::P2BN254, c)]) {
        let mut original = Transcript::of(suite);
        for i in 0..cut {
            let _ = step(&mut original, i);
        }

        let mut buf = [0u8; 256];
        let bytes = postcard::to_slice(&original.snapshot(), &mut buf);
        let snapshot: TranscriptSnapshot = match suite {
            Suite::A64 => {
                postcard::from_bytes(bytes.expect("a snapshot fits")).expect("it decodes")
            }
            Suite::P2BN254 => bytes.map_or(original.snapshot(), |_| panic!("no wire form")),
        };
        let mut resumed = Transcript::restore(&snapshot);
        assert!(resumed.event_log().is_empty());

        for i in cut..STEPS {
            assert_eq!(
                step(&mut original, i),
                step(&mut resumed, i),
                "{suite:?}: step {i} after {cut}"
            );
        }
        assert_eq!(original.digest(), resumed.digest());
    }
}

/// A P2BN254 snapshot records its sponge as a boundary state holds it
/// (§6.2): each `Fr`'s four base-`p` digits, the held lanes, and `3a + h`,
/// at every offset of the packing and the rate.
#[test]
fn a_p2bn254_snapshot_records_each_fr_in_base_p_digits() {
    let fr = |d: u64| Fr::from_canonical([d, 0, 0, 0]).unwrap();
    let (mut t, mut model) = (Transcript::of(Suite::P2BN254), P2::new());
    for i in 0..24 {
        let (lanes, at) = (t.snapshot().lanes(), t.snapshot().absorbed());
        for (digits, x) in lanes.chunks(4).zip(model.state) {
            let y = digits
                .iter()
                .rev()
                .fold(Fr::ZERO, |y, d| y * fr(A64_C5) + fr(d.to_u64()));
            assert_eq!(y, x);
        }
        let mut held = model.held.clone();
        held.resize(4, Fp::ZERO);
        assert_eq!(
            (&lanes[12..], at),
            (&held[..], 3 * model.absorb_pos + model.held.len())
        );
        let xs: Vec<Fp> = (0..i % 4).map(|j| Fp::from_u64(u64::MAX - j)).collect();
        t.append_scalars(SUMCHECK_ROUND, &xs);
        model.message(SUMCHECK_ROUND, xs.len(), &xs);
    }
}

/// Decoding refuses a lane at or above `p` and duplex positions no operation
/// sequence reaches; it accepts the positions one does.
#[test]
fn decoding_refuses_what_no_transcript_produces() {
    let decode = |lanes: [u64; WIDTH], absorbed: u8, squeezed: u8| {
        let mut buf = [0u8; 256];
        let lanes = lanes.map(u64::to_le_bytes);
        let bytes = postcard::to_slice(&(lanes, absorbed, squeezed), &mut buf).unwrap();
        assert_eq!(bytes.len(), 8 * WIDTH + 2, "a fixed-size form");
        postcard::from_bytes::<TranscriptSnapshot>(bytes).is_ok()
    };
    let lanes = [1u64; WIDTH];
    let mut high = lanes;
    high[WIDTH - 1] = A64_C5;

    assert!(decode(lanes, 0, 8) && decode(lanes, 8, 8) && decode(lanes, 0, 2));
    assert!(!decode(high, 0, 8), "a lane equal to p");
    assert!(!decode(lanes, 9, 8), "past the rate");
    assert!(!decode(lanes, 0, 9), "past the rate");
    assert!(!decode(lanes, 0, 0), "permuted, nothing read");
    assert!(!decode(lanes, 3, 2), "absorbed and squeezed at once");
}

/// `io_digest` moves when the ordered pair does: swapped, extended by a zero
/// byte, a bit flipped, a byte moved from one stream to the other, or a chunk
/// boundary crossed.
#[test]
fn io_digest_binds_the_ordered_pair() {
    let (a, b) = (b"apogee".to_vec(), b"tenacity".to_vec());
    let mut flipped = a.clone();
    flipped[3] ^= 0x10;
    let pairs = [
        (vec![], vec![]),
        (vec![0], vec![]),
        (vec![], vec![0]),
        (a.clone(), b.clone()),
        (b.clone(), a.clone()),
        ([&a[..], &[0]].concat(), b.clone()),
        (flipped, b.clone()),
        (a[..5].to_vec(), [&a[5..], &b[..]].concat()),
        (vec![7; 7], vec![]),
        (vec![7; 8], vec![]),
    ];
    let digests: Vec<_> = pairs.iter().map(|(i, o)| io_digest(i, o)).collect();
    all_distinct(&digests);
}

/// `io_digest` is two levels (`docs/spec/proof.md` §2): each string's
/// digest in a sponge of its own, then a fresh sponge of one `PUBLIC_INPUTS`
/// message, `[d_in, d_out]`, 16 lanes — never one sponge over both strings.
#[test]
fn io_digest_is_a_digest_of_the_strings_digests() {
    let (input, output) = (b"the input".to_vec(), vec![9u8; 40]);
    let d_in = {
        let mut t = Transcript::new();
        t.append_bytes(PUBLIC_INPUT_STREAM, &input);
        t.digest()
    };
    let d_out = {
        let mut t = Transcript::new();
        t.append_bytes(PUBLIC_OUTPUT_STREAM, &output);
        t.digest()
    };
    assert_eq!(string_digest(PUBLIC_INPUT_STREAM, &input), d_in);
    assert_eq!(string_digest(PUBLIC_OUTPUT_STREAM, &output), d_out);
    let mut t = Transcript::new();
    t.append_scalars(PUBLIC_INPUTS, &[d_in, d_out].concat());
    let want = t.digest();
    assert_eq!(io_digest(&input, &output), want);
    assert_eq!(io_digest_of(&d_in, &d_out), want);
    // The one-sponge form of the fixed statement order's format is another
    // digest.
    let mut one = Transcript::new();
    one.append_bytes(PUBLIC_INPUT_STREAM, &input);
    one.append_bytes(PUBLIC_OUTPUT_STREAM, &output);
    assert_ne!(one.digest(), want);
}

#[test]
fn the_event_log_names_each_typed_operation() {
    let mut t = Transcript::new();
    t.append_scalars(SUMCHECK_ROUND, &[Fp::ONE; 3]);
    t.append_bytes(PUBLIC_INPUTS, &[0; 15]);
    t.challenge(SUMCHECK_CHALLENGE);
    assert_eq!(
        t.event_log(),
        [
            TranscriptEvent::Absorb {
                tag: SUMCHECK_ROUND,
                n: 3
            },
            TranscriptEvent::Absorb {
                tag: PUBLIC_INPUTS,
                n: 3
            },
            TranscriptEvent::Challenge {
                tag: SUMCHECK_CHALLENGE
            },
        ]
    );
}

/// `initial_state` is §2's fresh state, as Chiesa–Orrù's duplex starts from
/// it, and a fresh sponge's digest is its permutation's rate: the state
/// `RX_IO`'s `fresh` reads is the one a verifier's transcript starts from.
#[test]
fn the_initial_state_is_the_fresh_sponges() {
    let state = initial_state();
    assert_eq!(state, Co25::new().state);
    assert!(
        state[..RATE].iter().all(|x| *x == Fp::ZERO),
        "the rate is zero"
    );
    let mut permuted = state;
    poseidon2_permute(&mut permuted);
    assert_eq!(Transcript::new().digest()[..], permuted[..RATE]);
}
