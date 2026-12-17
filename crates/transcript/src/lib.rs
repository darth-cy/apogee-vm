#![no_std]
//! The Poseidon2 duplex transcript over the A64-C5 field, specified in
//! `docs/spec/transcript.md`:
//!
//! - the Poseidon2-A64-C5 permutation (§1);
//! - Chiesa–Orrù's overwrite duplex, rate 8 and capacity 8, keyed by
//!   [`PROTOCOL_ID`] (§2);
//! - the typed messages, challenges, digests, snapshots and event log (§3);
//! - the wrap's suite, P2BN254: the same messages over Poseidon2-BN254, its
//!   duplex packing three lanes to an `Fr` ([`Suite`]).
//!
//! `#![no_std]`: guests and the no_std verifier core link it.

extern crate alloc;

use alloc::vec::Vec;
use field::{Fp, Fp2};

mod p2bn254;
mod params;

pub use p2bn254::{poseidon2_bn254_permute, P2BN254_PROTOCOL_ID};

/// A transcript suite (`docs/spec/transcript.md`, Suites): what a lane is
/// absorbed into, the permutation and its protocol identifier. The typed
/// messages, their framing and the tags are the same under both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Suite {
    /// Poseidon2-A64-C5 over `Fp`: every proof of layers 0 to 255.
    A64,
    /// Poseidon2-BN254 over `Fr`, three lanes an `Fr`: the wrap's proof, at
    /// layer 256.
    P2BN254,
}

impl Suite {
    /// The suite of a proof at `layer`: A64 below `constants::MAX_LAYER`,
    /// P2BN254 at it. No proof is made above it.
    pub const fn at(layer: u32) -> Suite {
        if layer < constants::MAX_LAYER {
            Suite::A64
        } else {
            Suite::P2BN254
        }
    }
}

// ---------------------------------------------------------------------------
// Poseidon2-A64-C5 (§1.2): width 16, `x^3`, 6 full rounds, 42 partial rounds,
// 6 full rounds.
// ---------------------------------------------------------------------------

/// The permutation's width.
pub const WIDTH: usize = 16;

/// The sponge's rate: lanes `0..RATE` are absorbed into and squeezed from,
/// lanes `RATE..WIDTH` are the capacity.
pub const RATE: usize = 8;

/// HorizenLabs' `M4`, MDS over `p`: every minor is a nonzero integer of
/// magnitude at most 64.
pub const M4: [[u128; 4]; 4] = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]];

/// `x^3`, a permutation of the field because `3 ∤ p − 1`.
pub fn sbox(x: Fp) -> Fp {
    x * x * x
}

/// The external layer `circ(2·M4, M4, M4, M4)`: block `b` becomes
/// `M4·s_b + Σ_j M4·s_j`. An entry of `y` is below `16p` and one of `sum` below
/// `64p`, so each lane is reduced once.
pub fn external(s: &mut [Fp; WIDTH]) {
    let v = s.map(Fp::to_u64);
    let y: [[u128; 4]; 4] = core::array::from_fn(|b| {
        core::array::from_fn(|r| (0..4).map(|c| M4[r][c] * v[4 * b + c] as u128).sum())
    });
    let sum: [u128; 4] = core::array::from_fn(|r| y.iter().map(|block| block[r]).sum());
    for (i, x) in s.iter_mut().enumerate() {
        *x = Fp::from_u128(y[i / 4][i % 4] + sum[i % 4]);
    }
}

/// The internal layer `M_I = J + diag(μ − 1)`: lane `i` becomes
/// `(μ_i − 1)·s_i + Σ_j s_j`, below `p² + 16p < 2^128`.
pub fn internal(s: &mut [Fp; WIDTH]) {
    let sum: u128 = s.iter().map(|x| x.to_u64() as u128).sum();
    for (x, &d) in s.iter_mut().zip(&params::INTERNAL_DIAG_M_1) {
        *x = Fp::from_u128(d as u128 * x.to_u64() as u128 + sum);
    }
}

// The round constants of `params` as field elements, converted at compile time
// so that no round pays for the conversion; public, with `M4`, `INTERNAL_DIAG`
// and the two layers, for the circuit that proves the permutation
// (`docs/spec/precompiles.md` §3).
/// The six initial full rounds' constants.
pub const RC_INITIAL: [[Fp; WIDTH]; 6] = rows(params::RC_INITIAL);
/// The 42 partial rounds' constants, one a round, for lane 0.
pub const RC_PARTIAL: [Fp; 42] = lanes(params::RC_PARTIAL);
/// The six terminal full rounds' constants.
pub const RC_TERMINAL: [[Fp; WIDTH]; 6] = rows(params::RC_TERMINAL);
/// `μ_i − 1`, the internal matrix's diagonal less one.
pub const INTERNAL_DIAG: [Fp; WIDTH] = lanes(params::INTERNAL_DIAG_M_1);

const fn lanes<const N: usize>(xs: [u64; N]) -> [Fp; N] {
    let mut out = [Fp::ZERO; N];
    let mut i = 0;
    while i < N {
        out[i] = Fp::from_u64(xs[i]);
        i += 1;
    }
    out
}

const fn rows<const R: usize>(xs: [[u64; WIDTH]; R]) -> [[Fp; WIDTH]; R] {
    let mut out = [[Fp::ZERO; WIDTH]; R];
    let mut i = 0;
    while i < R {
        out[i] = lanes(xs[i]);
        i += 1;
    }
    out
}

/// A round constant into every lane, the S-box on every lane, then `M_E`.
fn full_round(s: &mut [Fp; WIDTH], rc: &[Fp; WIDTH]) {
    for (x, &c) in s.iter_mut().zip(rc) {
        *x = sbox(*x + c);
    }
    external(s);
}

/// The Poseidon2-A64-C5 permutation, in place.
pub fn poseidon2_permute(state: &mut [Fp; WIDTH]) {
    external(state);
    for rc in &RC_INITIAL {
        full_round(state, rc);
    }
    for &rc in &RC_PARTIAL {
        state[0] = sbox(state[0] + rc);
        internal(state);
    }
    for rc in &RC_TERMINAL {
        full_round(state, rc);
    }
}

// ---------------------------------------------------------------------------
// The duplex sponge (§2) and its typed messages (§3).
// ---------------------------------------------------------------------------

/// The protocol identifier, packed seven bytes to a lane into the capacity of
/// every fresh sponge. It names the construction, not the crate, and changes
/// whenever the construction does.
pub const PROTOCOL_ID: &[u8] = b"apogee-vm/transcript-a64-c5/v1";

const _: () = assert!(PROTOCOL_ID.len() <= 7 * (WIDTH - RATE));

/// A domain-separation tag. Values live only in `constants::transcript_tags`.
pub type Tag = u64;

/// A digest: the whole rate after the last message.
pub type Digest = [Fp; RATE];

/// Up to seven bytes, little-endian: below `2^56 < p`, so one canonical lane.
fn lane(bytes: &[u8]) -> Fp {
    debug_assert!(bytes.len() <= 7);
    let mut le = [0u8; 8];
    le[..bytes.len()].copy_from_slice(bytes);
    Fp::from_u64(u64::from_le_bytes(le))
}

/// A fresh sponge's state (§2): the rate zero and [`PROTOCOL_ID`] in the
/// capacity, seven bytes a lane. `RX_IO`'s `fresh` reads it
/// (`docs/spec/rx.md` §2.3).
pub fn initial_state() -> [Fp; WIDTH] {
    let mut state = [Fp::ZERO; WIDTH];
    for (x, chunk) in state[RATE..].iter_mut().zip(PROTOCOL_ID.chunks(7)) {
        *x = lane(chunk);
    }
    state
}

/// Chiesa–Orrù's overwrite duplex (§2) over `W` lanes of `L`, the first `R`
/// the rate, with its positions: the sponge every suite runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Duplex<L, const W: usize, const R: usize> {
    state: [L; W],
    /// Rate lanes written since the last permutation or squeeze.
    absorbed: u8,
    /// Rate lanes read since the last permutation; `R` when none is left.
    squeezed: u8,
}

impl<L: Copy, const W: usize, const R: usize> Duplex<L, W, R> {
    fn new(state: [L; W]) -> Self {
        Duplex {
            state,
            absorbed: 0,
            squeezed: R as u8,
        }
    }

    /// Overwrite the next rate lane, permuting first when the rate is full.
    fn absorb(&mut self, x: L, permute: fn(&mut [L; W])) {
        if self.absorbed as usize == R {
            permute(&mut self.state);
            self.absorbed = 0;
        }
        self.state[self.absorbed as usize] = x;
        self.absorbed += 1;
        self.squeezed = R as u8;
    }

    /// Read the next rate lane, permuting first when none is left: the first
    /// squeeze after an absorb always comes from a fresh permutation.
    fn squeeze(&mut self, permute: fn(&mut [L; W])) -> L {
        if self.squeezed as usize == R {
            permute(&mut self.state);
            self.squeezed = 0;
        }
        self.absorbed = 0;
        self.squeezed += 1;
        self.state[self.squeezed as usize - 1]
    }
}

/// A transcript's sponge, under its suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sponge {
    A64(Duplex<Fp, WIDTH, RATE>),
    P2BN254(p2bn254::Packed),
}

impl Sponge {
    fn suite(&self) -> Suite {
        match self {
            Sponge::A64(_) => Suite::A64,
            Sponge::P2BN254(_) => Suite::P2BN254,
        }
    }
}

/// A record of one typed operation. Metadata only: the log never feeds the
/// sponge, and a snapshot does not carry it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TranscriptEvent {
    /// A message under `tag` with `n` payload lanes: its scalars, two per
    /// `F_{p^2}` element, or its 7-byte chunks. The frame's two lanes are not
    /// counted.
    Absorb { tag: Tag, n: usize },
    /// A challenge drawn under `tag`.
    Challenge { tag: Tag },
}

/// A transcript's sponge state and duplex positions, under its suite:
/// exactly what resumes its stream. A deterministic function of the
/// operations that produced it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TranscriptSnapshot(Sponge);

impl TranscriptSnapshot {
    /// The suite it is under.
    pub fn suite(&self) -> Suite {
        self.0.suite()
    }

    /// The sponge's 16 lanes, the rate's 8 first; under P2BN254 its three
    /// `Fr` as four base-`p` digits each, low first, then the held lanes and
    /// two zeros (§6.2), what a boundary state records.
    pub fn lanes(&self) -> [Fp; WIDTH] {
        match &self.0 {
            Sponge::A64(d) => d.state,
            Sponge::P2BN254(s) => s.lanes(),
        }
    }

    /// Its absorb position: the rate lanes written since the last permutation
    /// or squeeze, 0 to [`RATE`]; under P2BN254 `3a + h`, the duplex's `a`
    /// and the `h` lanes held, 0 to 8.
    pub fn absorbed(&self) -> usize {
        match &self.0 {
            Sponge::A64(d) => d.absorbed as usize,
            Sponge::P2BN254(s) => s.absorbed(),
        }
    }

    /// Its squeeze position: the rate lanes read since the last permutation,
    /// [`RATE`] when none is left, as after any absorb. Only A64's: RX
    /// resumes only A64 sponges (§1, Suites), and a P2BN254 snapshot asked
    /// for it is a caller error and panics.
    pub fn squeezed(&self) -> usize {
        match &self.0 {
            Sponge::A64(d) => d.squeezed as usize,
            Sponge::P2BN254(_) => panic!("a P2BN254 sponge is not resumed: RX runs only A64"),
        }
    }

    /// The snapshot of a sponge that has only absorbed since its last
    /// squeeze: `state` its 16 lanes, `absorbed` its absorb position, its
    /// squeeze position [`RATE`], as after any absorb; `None` for an absorb
    /// position past the rate. What a global sponge carried as lanes and a
    /// position resumes from (`docs/spec/proof.md` §10.1), for G1 to G7
    /// only absorb.
    pub fn absorbing(state: [Fp; WIDTH], absorbed: usize) -> Option<TranscriptSnapshot> {
        (absorbed <= RATE).then_some(TranscriptSnapshot(Sponge::A64(Duplex {
            state,
            absorbed: absorbed as u8,
            squeezed: RATE as u8,
        })))
    }
}

/// The Poseidon2 duplex transcript, under its suite.
pub struct Transcript {
    sponge: Sponge,
    events: Vec<TranscriptEvent>,
}

// A `Default` impl would be a second name for `new` with no caller; the lint
// has nothing to catch here.
#[allow(clippy::new_without_default)]
impl Transcript {
    /// A fresh A64 sponge: [`initial_state`], nothing absorbed or squeezed.
    pub fn new() -> Transcript {
        Transcript::of(Suite::A64)
    }

    /// A fresh sponge under `suite`.
    pub fn of(suite: Suite) -> Transcript {
        let sponge = match suite {
            Suite::A64 => Sponge::A64(Duplex::new(initial_state())),
            Suite::P2BN254 => Sponge::P2BN254(p2bn254::Packed::new()),
        };
        Transcript {
            sponge,
            events: Vec::new(),
        }
    }

    /// The suite it is under.
    pub fn suite(&self) -> Suite {
        self.sponge.suite()
    }

    fn absorb(&mut self, x: Fp) {
        match &mut self.sponge {
            Sponge::A64(d) => d.absorb(x, poseidon2_permute),
            Sponge::P2BN254(p) => p.absorb(x),
        }
    }

    /// Two lanes, a challenge's or a quarter of a digest: A64's next two,
    /// P2BN254's next `Fr`'s two halves.
    fn squeeze_pair(&mut self) -> [Fp; 2] {
        match &mut self.sponge {
            Sponge::A64(d) => [d.squeeze(poseidon2_permute), d.squeeze(poseidon2_permute)],
            Sponge::P2BN254(p) => p.squeeze_pair(),
        }
    }

    /// The two lanes every message opens with. A tag is a small constant and a
    /// length is below `2^63`, so each is one canonical lane.
    fn frame(&mut self, tag: Tag, n: usize) {
        self.absorb(Fp::from_u64(tag));
        self.absorb(Fp::from_u64(n as u64));
    }

    /// Absorb one scalar under `tag`. Exactly `append_scalars(tag, &[x])`.
    pub fn append_scalar(&mut self, tag: Tag, x: Fp) {
        self.append_scalars(tag, &[x]);
    }

    /// Absorb `tag`, the scalar count, then the scalars.
    pub fn append_scalars(&mut self, tag: Tag, xs: &[Fp]) {
        self.frame(tag, xs.len());
        for &x in xs {
            self.absorb(x);
        }
        self.events
            .push(TranscriptEvent::Absorb { tag, n: xs.len() });
    }

    /// Absorb `F_{p^2}` elements under `tag`: exactly `append_scalars` of their
    /// coordinates, `c0` then `c1` of each.
    pub fn append_ext(&mut self, tag: Tag, xs: &[Fp2]) {
        self.frame(tag, 2 * xs.len());
        for x in xs {
            self.absorb(x.c0);
            self.absorb(x.c1);
        }
        self.events.push(TranscriptEvent::Absorb {
            tag,
            n: 2 * xs.len(),
        });
    }

    /// Absorb `tag`, the byte length, then the bytes in 7-byte little-endian
    /// lanes, the last zero-padded. The byte length, not the lane count, keeps
    /// `"abc"` and `"abc\0"` apart.
    pub fn append_bytes(&mut self, tag: Tag, bytes: &[u8]) {
        self.frame(tag, bytes.len());
        for chunk in bytes.chunks(7) {
            self.absorb(lane(chunk));
        }
        self.events.push(TranscriptEvent::Absorb {
            tag,
            n: bytes.len().div_ceil(7),
        });
    }

    /// Absorb `tag` and draw one challenge in `F_{p^2}`, `c0` then `c1`: two
    /// lanes of a fresh permutation, or under P2BN254 the halves of one `Fr`.
    pub fn challenge(&mut self, tag: Tag) -> Fp2 {
        self.absorb(Fp::from_u64(tag));
        let [c0, c1] = self.squeeze_pair();
        self.events.push(TranscriptEvent::Challenge { tag });
        Fp2 { c0, c1 }
    }

    /// End a digest sponge: the eight rate lanes of one more permutation, or
    /// under P2BN254 the halves of four `Fr`.
    pub fn digest(mut self) -> Digest {
        let mut out = [Fp::ZERO; RATE];
        for pair in out.chunks_exact_mut(2) {
            pair.copy_from_slice(&self.squeeze_pair());
        }
        out
    }

    /// Capture the sponge state and its positions.
    pub fn snapshot(&self) -> TranscriptSnapshot {
        TranscriptSnapshot(self.sponge)
    }

    /// Resume a transcript from a snapshot, with an empty event log.
    pub fn restore(s: &TranscriptSnapshot) -> Transcript {
        Transcript {
            sponge: s.0,
            events: Vec::new(),
        }
    }

    /// Every typed operation this transcript has performed, in order.
    pub fn event_log(&self) -> &[TranscriptEvent] {
        &self.events
    }
}

// ---------------------------------------------------------------------------
// Snapshot serde (§3): an A64 snapshot's `(lanes, absorbed, squeezed)`, each
// lane `Fp`'s 8 canonical bytes, so a snapshot is a fixed 130 bytes under
// postcard. A P2BN254 snapshot has no wire form.
// ---------------------------------------------------------------------------

impl serde::Serialize for TranscriptSnapshot {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let Sponge::A64(d) = &self.0 else {
            return Err(serde::ser::Error::custom(
                "a P2BN254 snapshot has no wire form",
            ));
        };
        (d.state, d.absorbed, d.squeezed).serialize(s)
    }
}

impl<'de> serde::Deserialize<'de> for TranscriptSnapshot {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<TranscriptSnapshot, D::Error> {
        use serde::de::Error;
        // A lane at or above `p` is refused by `Fp`'s own decoding.
        let (state, absorbed, squeezed) = <([Fp; WIDTH], u8, u8)>::deserialize(d)?;

        // Refuse positions no operation sequence reaches. A squeeze leaves
        // `squeezed ≥ 1` and `absorbed = 0`; an absorb leaves `squeezed = RATE`.
        let (a, q) = (absorbed as usize, squeezed as usize);
        if a > RATE || !(1..=RATE).contains(&q) || (a > 0 && q < RATE) {
            return Err(D::Error::custom("malformed transcript snapshot"));
        }
        Ok(TranscriptSnapshot(Sponge::A64(Duplex {
            state,
            absorbed,
            squeezed,
        })))
    }
}

// ---------------------------------------------------------------------------
// The public I/O digest.
// ---------------------------------------------------------------------------

/// A public string's digest, `docs/spec/proof.md` §2: [`Transcript::digest`]
/// of a fresh sponge after one message, `append_bytes(tag, bytes)`,
/// `PUBLIC_INPUT_STREAM` and the input for `d_in` or `PUBLIC_OUTPUT_STREAM`
/// and the output for `d_out`.
pub fn string_digest(tag: Tag, bytes: &[u8]) -> Digest {
    string_digest_in(Suite::A64, tag, bytes)
}

fn string_digest_in(suite: Suite, tag: Tag, bytes: &[u8]) -> Digest {
    let mut t = Transcript::of(suite);
    t.append_bytes(tag, bytes);
    t.digest()
}

/// The digest that binds a statement's public input and public output,
/// `docs/spec/public-values.md` §5 and `docs/spec/proof.md` §2: a digest of
/// the two strings' digests, [`Transcript::digest`] of a fresh sponge after
/// one message, `append_scalars(PUBLIC_INPUTS, [d_in, d_out])`, each a
/// [`string_digest`]. So a recursion node closing a block holds two digests
/// and never a string, and a block's claim is the same 8 lanes whatever the
/// strings' lengths.
pub fn io_digest(public_input: &[u8], public_output: &[u8]) -> Digest {
    io_digest_in(Suite::A64, public_input, public_output)
}

/// [`io_digest`] with each of its three sponges under `suite`: what G6
/// absorbs in a proof under it (`docs/spec/transcript.md`, Suites).
pub fn io_digest_in(suite: Suite, public_input: &[u8], public_output: &[u8]) -> Digest {
    use constants::transcript_tags::{PUBLIC_INPUT_STREAM, PUBLIC_OUTPUT_STREAM};
    io_digest_of_in(
        suite,
        &string_digest_in(suite, PUBLIC_INPUT_STREAM, public_input),
        &string_digest_in(suite, PUBLIC_OUTPUT_STREAM, public_output),
    )
}

/// [`io_digest`] from the two strings' digests, `d_in` and `d_out`: what a
/// node holding them, and no string, computes.
pub fn io_digest_of(d_in: &Digest, d_out: &Digest) -> Digest {
    io_digest_of_in(Suite::A64, d_in, d_out)
}

fn io_digest_of_in(suite: Suite, d_in: &Digest, d_out: &Digest) -> Digest {
    let mut t = Transcript::of(suite);
    let mut message = [Fp::ZERO; 16];
    message[..8].copy_from_slice(d_in);
    message[8..].copy_from_slice(d_out);
    t.append_scalars(constants::transcript_tags::PUBLIC_INPUTS, &message);
    t.digest()
}
