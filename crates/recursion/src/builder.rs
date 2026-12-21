//! The builder, `docs/spec/recursion.md` §6.1: RX's machine
//! (`docs/spec/rx.md` §2) as a typed interface. Every program of §5 is a Rust
//! function over a [`Builder`], written against the native function it
//! mirrors and never copied from it; a back end gives the program its
//! meaning, [`crate::Native`] by evaluating it (§6.2) and the RX back end by
//! recording it (§6.3).
//!
//! What a program can say is what RX can do, and nothing else:
//!
//! - **values**, `Fp2` elements each defined once: `CONST`, `ADD`, `SUB`,
//!   `MUL`, `MULADD`, `INV`, `ASSERT_EQ`, `ASSERT_ZERO`, `RANGE`, `SPLIT` and
//!   `READ` (rx.md §2.2). `IN` and `OUT`, which move lanes between values and
//!   the sponge's ports, are the back end's: a program says which lanes go
//!   where, never which port;
//! - **lanes**, base values as RAM holds them and a sponge absorbs them, two
//!   little-endian words below `p`: loaded at `dp + c` or at an absolute
//!   address ([`At`]), stored at an absolute one only (L3, recursion.md
//!   §3.2);
//! - **sponges**, transcript.md §2's duplex with §3's typed messages: lanes
//!   absorbed where they lie in RAM, from values or as constants ([`Lane`]),
//!   a message in pieces, challenges and digests as values, a state saved to
//!   values and restored ([`Saved`], rx.md §2.3);
//! - a **folding challenge** by its value `c(α)` from its stream
//!   (rx.md §2.4);
//! - the **ledger**'s load, check and store (recursion.md §3.2) and the
//!   advice's **hints**, composed of the above.
//!
//! An assertion names the [`Class`] a native verifier refuses with at the
//! step it mirrors (`VerifyError`, proof.md §6). A back end that evaluates
//! fails at the first false one with that class; the RX form of a false
//! assertion has no witness. A program is straight-line: what varies with a
//! statement varies in which programs the driver calls (rx.md §2.5).

use field::{Fp, Fp2};
use pcs_verify::sample::Family;
use transcript::{Tag, RATE, WIDTH};
use verifier_core::VerifyError;

/// The class a false assertion refuses with: the class of the native step it
/// mirrors (`docs/spec/proof.md` §6).
pub type Class = VerifyError;

/// Bytes a lane spans in RAM: two little-endian words.
pub const LANE_BYTES: u32 = 8;

/// Where a lane lies in RAM (`docs/spec/rx.md` §2.3: an op's address is
/// `base + dp` or `base`). Lane `j` of a run is `8j` bytes past the first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum At {
    /// `dp + c`: the call's data, laid out by the plan in the advice
    /// (`docs/spec/recursion.md` §2.4). Loaded, never stored (L3).
    Dp(u32),
    /// An absolute address the image fixes: the ledger's slots, the frames,
    /// the public windows.
    Abs(u32),
}

impl At {
    /// The lane `j` lanes past this one.
    pub fn lane(self, j: usize) -> At {
        let off = u32::try_from(j)
            .ok()
            .and_then(|j| j.checked_mul(LANE_BYTES))
            .expect("a run of lanes spans less than 2^32 bytes");
        match self {
            At::Dp(c) => At::Dp(c.checked_add(off).expect("an offset is below 2^32")),
            At::Abs(a) => At::Abs(a.checked_add(off).expect("an address is below 2^32")),
        }
    }
}

/// What a sponge absorbs (`docs/spec/rx.md` §2.3's lane slots): a lane, or
/// for [`Lane::Ext`] two.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane<V> {
    /// A constant lane: a message's tag or length (an op's `ka` and `kb`),
    /// or another the program fixes.
    Const(Fp),
    /// A base value's one lane, its `c0`; its `c1` must be 0.
    Base(V),
    /// Both lanes of a value, `c0` then `c1`, as `append_ext` absorbs one.
    Ext(V),
    /// The RAM lane at an address, absorbed where it lies.
    Ram(At),
}

impl<V> Lane<V> {
    /// The lanes it absorbs: two for [`Lane::Ext`], one otherwise.
    pub fn width(&self) -> usize {
        match self {
            Lane::Ext(_) => 2,
            _ => 1,
        }
    }
}

/// A sponge as a blob carries it between calls (`docs/spec/recursion.md`
/// §3.5, `docs/spec/rx.md` §2.3): its sixteen lanes, as base values, and its
/// two duplex positions, which a program knows from its script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Saved<V> {
    /// Lanes 0–7 the rate, 8–15 the capacity.
    pub lanes: [V; WIDTH],
    /// Rate lanes written since the last permutation or squeeze, `0..=8`.
    pub absorbed: u8,
    /// Rate lanes read since the last permutation, `1..=8`; 8 when none is
    /// left.
    pub squeezed: u8,
}

/// Whether the duplex reaches the positions `(absorbed, squeezed)`
/// (`docs/spec/transcript.md` §3, as a snapshot's decoding checks them): a
/// squeeze leaves `squeezed ≥ 1` and `absorbed = 0`, an absorb leaves
/// `squeezed = 8`.
pub fn reachable(absorbed: u8, squeezed: u8) -> bool {
    let (a, s) = (absorbed as usize, squeezed as usize);
    a <= RATE && (1..=RATE).contains(&s) && (a == 0 || s == RATE)
}

/// Where the ledger lies and how it seals (`docs/spec/recursion.md` §3.2):
/// `LEDGER_IN` and `LEDGER_OUT`, absolute addresses the image fixes (§2.2),
/// the tag every seal's message carries, `NODE_SEAL` (transcript.md §4), and
/// the ledger's own seal kind, `LEDGER` (§3.4). The numbers are the image's
/// and `constants`'; a program passes them here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ledger {
    /// `LEDGER_IN`: `Σ`, the one word set trusted between calls (L1).
    pub input: u32,
    /// `LEDGER_OUT`: where a phase program stores `Σ′` (L3).
    pub output: u32,
    /// The tag of every seal's message.
    pub tag: Tag,
    /// The ledger's seal kind.
    pub kind: u64,
}

/// RX's machine as a typed interface (`docs/spec/recursion.md` §6.1).
///
/// The required methods are RX's ops and IO forms; the provided ones are
/// composed of them, so a back end implements only the first. Every value a
/// method takes was returned by an earlier call on the same builder, in the
/// same program: values are single-assignment and a program reads only what
/// it wrote (rx.md §2.5).
pub trait Builder {
    /// A value: an `Fp2` element, defined once.
    type V: Copy;
    /// A sponge in progress: its state and its duplex positions.
    type Sponge;
    /// A block of consecutive values, which [`Builder::read`] indexes.
    type Block;
    /// `α^0 … α^{dim−1}` in `RX_CHAL`'s store, for one challenge family at
    /// one base: what [`Builder::chal_eval`] reads a challenge's positions'
    /// powers from.
    type Powers;

    // -- values (rx.md §2.2) ------------------------------------------------

    /// `CONST`: the value `x`.
    fn constant(&mut self, x: Fp2) -> Self::V;
    /// `ADD`: `a + b`.
    fn add(&mut self, a: Self::V, b: Self::V) -> Self::V;
    /// `SUB`: `a − b`.
    fn sub(&mut self, a: Self::V, b: Self::V) -> Self::V;
    /// `MUL`: `a·b`.
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V;
    /// `MULADD`: `a·b + c`.
    fn muladd(&mut self, a: Self::V, b: Self::V, c: Self::V) -> Self::V;
    /// `INV`: `a⁻¹`, holding `a ≠ 0`.
    fn inv(&mut self, a: Self::V, class: Class) -> Self::V;
    /// `ASSERT_EQ`: holds `a = b`; its value is `a`.
    fn assert_eq(&mut self, a: Self::V, b: Self::V, class: Class) -> Self::V;
    /// `ASSERT_ZERO`: holds `a = 0`; its value is `a`, a zero computed from
    /// `a`'s operands (an anchor, L5).
    fn assert_zero(&mut self, a: Self::V, class: Class) -> Self::V;
    /// `RANGE`: holds `a` a base value below `2^bits`, `16 ≤ bits ≤ 32`;
    /// its value is `a`. [`Builder::bound`] composes other bounds.
    fn range(&mut self, a: Self::V, bits: u32, class: Class) -> Self::V;
    /// `SPLIT`: holds `a` a base value; its value is `⌊a/2^bits⌋`,
    /// `16 ≤ bits ≤ 32`, and `a − 2^bits·o` is in `[0, 2^bits)`. The value is
    /// that high part only once a later op bounds it below `2^(63−bits)`
    /// (rx.md §2.2), which the program owes; [`Builder::low`] is the rest.
    fn split(&mut self, a: Self::V, bits: u32, class: Class) -> Self::V;
    /// The values `xs`, consecutive, as `READ` indexes them: 1 to `2^16`.
    fn block(&mut self, xs: &[Self::V]) -> Self::Block;
    /// `READ`: the value at `idx` of `block`, holding `idx` a base value
    /// below its length.
    fn read(&mut self, block: &Self::Block, idx: Self::V, class: Class) -> Self::V;

    // -- RAM (rx.md §2.3) ---------------------------------------------------

    /// `n` lanes from `at` on, each a base value.
    fn load(&mut self, at: At, n: usize) -> Vec<Self::V>;
    /// `n` values from `2n` lanes at `at` on, `c0` then `c1` of each.
    fn load_ext(&mut self, at: At, n: usize) -> Vec<Self::V>;
    /// Stores the lanes of base values `xs` from the absolute address `at`
    /// on (L3). A program's stores are its last ops (L4) and each lane it
    /// stores is computed from its op 0 (L5); the RX back end refuses a
    /// program that breaks either.
    fn store(&mut self, at: u32, xs: &[Self::V]);

    // -- sponges (rx.md §2.3, transcript.md §2–§3) --------------------------

    /// A fresh sponge: rate zero, `PROTOCOL_ID` in the capacity.
    fn fresh(&mut self) -> Self::Sponge;
    /// Absorbs `lanes` in order, as transcript.md §2's `absorb` of each.
    fn absorb(&mut self, sp: &mut Self::Sponge, lanes: &[Lane<Self::V>]);
    /// Absorbs the `n` lanes at `at` on where they lie and returns them, each
    /// a base value: a proof's message, absorbed and then computed with.
    fn absorb_load(&mut self, sp: &mut Self::Sponge, at: At, n: usize) -> Vec<Self::V>;
    /// Absorbs the `2n` lanes at `at` on where they lie and returns them as
    /// `n` values, `c0` then `c1` of each: an `Fp2` message.
    fn absorb_load_ext(&mut self, sp: &mut Self::Sponge, at: At, n: usize) -> Vec<Self::V>;
    /// transcript.md §3's `challenge(tag)`: absorbs `tag`, then the next two
    /// squeezed lanes are the value's `c0` and `c1`.
    fn challenge(&mut self, sp: &mut Self::Sponge, tag: Tag) -> Self::V;
    /// transcript.md §3's `digest()`: eight squeezed lanes, as base values.
    /// The sponge ends.
    fn digest(&mut self, sp: Self::Sponge) -> [Self::V; RATE];
    /// The sponge's state as values, to carry to a later call in a blob; the
    /// sponge ends here.
    fn save(&mut self, sp: Self::Sponge) -> Saved<Self::V>;
    /// The sponge [`Builder::save`] saved, from its lanes as values.
    fn restore(&mut self, saved: &Saved<Self::V>) -> Self::Sponge;
    /// The sponge whose sixteen lanes lie at `at` on, at the positions the
    /// program knows, and the lanes as values: a blob's state, restored and
    /// held to its seal with one touch of each word.
    fn restore_load(
        &mut self,
        at: At,
        absorbed: u8,
        squeezed: u8,
    ) -> (Self::Sponge, Saved<Self::V>);

    // -- folding challenges (rx.md §2.4) ------------------------------------

    /// The power block `α^0 … α^{dim−1}` of `family`, `FAMILY_128` or
    /// `FAMILY_64`, at the base `alpha`, which every challenge evaluated at
    /// that base shares.
    fn chal_powers(&mut self, family: Family, alpha: Self::V) -> Self::Powers;
    /// `c(α)` of coordinate `i`'s folding challenge at a fold's `root` and
    /// `nonce` (pcs.md §2, R8): the member of `powers`' family that lanes 0–2
    /// of its stream's block 0 index, evaluated at the block's base. Holds
    /// the index accepted: a coordinate that refuses its nonce fails with
    /// `class`. The nonce is read as its `c0`, as `RX_CHAL`'s `CHECK` reads
    /// its entry.
    fn chal_eval(
        &mut self,
        root: Self::V,
        nonce: Self::V,
        i: u32,
        powers: &Self::Powers,
        class: Class,
    ) -> Self::V;
    /// [`Builder::chal_eval`] at a coordinate the program computed, `i`, a
    /// base value: `RX_CHAL`'s data mode (rx.md §5.4), whose `CHECK` reads
    /// the coordinate at its port, an `OUT1` of `i` before the challenge's
    /// first `PICK`. A coordinate that is not a base value fails with
    /// `class`, as its `OUT1` does.
    fn chal_eval_at(
        &mut self,
        root: Self::V,
        nonce: Self::V,
        i: Self::V,
        powers: &Self::Powers,
        class: Class,
    ) -> Self::V;

    // -- composed: constants and bounds -------------------------------------

    /// `CONST` of the base value `x mod p`.
    fn base(&mut self, x: u64) -> Self::V {
        self.constant(Fp2::from(Fp::from_u64(x)))
    }

    /// `CONST` 0.
    fn zero(&mut self) -> Self::V {
        self.constant(Fp2::ZERO)
    }

    /// `CONST` 1.
    fn one(&mut self) -> Self::V {
        self.constant(Fp2::ONE)
    }

    /// The conjugate `x̄ = x^p`, the Frobenius of `Fp2 = Fp[ι]/(ι² − 2)`
    /// (`programs::opening::arith::conj`): `MUL`s by squaring, as RX has no
    /// op that takes a value's coordinates. A back end that has one gives
    /// the same value as `(x.c0, −x.c1)`.
    fn conj(&mut self, x: Self::V) -> Self::V
    where
        Self: Sized,
    {
        crate::programs::opening::arith::pow(self, x, field::A64_C5)
    }

    /// The low part of [`Builder::split`]'s `a` at `hi`:
    /// `MULADD(hi, −2^bits, a) = a − 2^bits·hi` (rx.md §2.2).
    fn low(&mut self, a: Self::V, hi: Self::V, bits: u32) -> Self::V {
        assert!(bits < 64, "a split is below 2^64");
        let k = self.constant(Fp2::from(-Fp::from_u64(1 << bits)));
        self.muladd(hi, k, a)
    }

    /// Holds `a` a base value below `2^bits`, `1 ≤ bits ≤ 63`, as rx.md §2.2
    /// composes bounds: `RANGE` from 16 to 32 bits; below 16, `RANGE` of `a`
    /// and of `2^(16−bits)·a`; above 32, `SPLIT` at 32 and the high part
    /// bounded below `2^(bits−32)`, which also makes it the high part. Its
    /// value is `a`.
    fn bound(&mut self, a: Self::V, bits: u32, class: Class) -> Self::V {
        match bits {
            16..=32 => self.range(a, bits, class),
            1..=15 => {
                self.range(a, 16, class);
                let k = self.base(1 << (16 - bits));
                let scaled = self.mul(k, a);
                self.range(scaled, 16, class);
                a
            }
            33..=63 => {
                let hi = self.split(a, 32, class);
                self.bound(hi, bits - 32, class);
                a
            }
            _ => panic!("a bound is from 1 to 63 bits, not {bits}"),
        }
    }

    /// Holds `a[j] = b[j]` for every `j`: two digests, two records.
    fn assert_all_eq(&mut self, a: &[Self::V], b: &[Self::V], class: Class) {
        assert_eq!(a.len(), b.len(), "equal lists have equal lengths");
        for (&x, &y) in a.iter().zip(b) {
            self.assert_eq(x, y, class);
        }
    }

    // -- composed: the advice's hints (recursion.md §2.4) -------------------

    /// `n` lanes of the advice that no transcript absorbs, each a base
    /// value: an index, a quotient, a walk's entry, a merge's round. Nothing
    /// in the advice is trusted, so the program holds each hint to what it
    /// must be by later assertions or by a seal.
    fn hint(&mut self, at: At, n: usize) -> Vec<Self::V> {
        self.load(at, n)
    }

    // -- composed: typed messages (transcript.md §3) ------------------------

    /// A message's two framing lanes, its tag and its length: the payload's
    /// lane count, or a byte message's byte count. A message absorbed in
    /// pieces, by several absorbs or a walk of calls with the sponge saved
    /// between them (rx.md §2.3's lane-at-a-time mode), opens with this; a
    /// length the statement varies is a value.
    fn begin(&mut self, sp: &mut Self::Sponge, tag: Tag, len: Lane<Self::V>) {
        self.absorb(sp, &[Lane::Const(Fp::from_u64(tag)), len]);
    }

    /// `append_scalars(tag, xs)` of base values.
    fn append_scalars(&mut self, sp: &mut Self::Sponge, tag: Tag, xs: &[Self::V]) {
        let mut lanes = frame(tag, xs.len());
        lanes.extend(xs.iter().map(|&x| Lane::Base(x)));
        self.absorb(sp, &lanes);
    }

    /// `append_ext(tag, xs)`: two lanes a value.
    fn append_ext(&mut self, sp: &mut Self::Sponge, tag: Tag, xs: &[Self::V]) {
        let mut lanes = frame(tag, 2 * xs.len());
        lanes.extend(xs.iter().map(|&x| Lane::Ext(x)));
        self.absorb(sp, &lanes);
    }

    /// `append_scalars(tag, ·)` of the `n` lanes at `at` on, absorbed where
    /// they lie.
    fn append_ram(&mut self, sp: &mut Self::Sponge, tag: Tag, at: At, n: usize) {
        let mut lanes = frame(tag, n);
        lanes.extend((0..n).map(|j| Lane::Ram(at.lane(j))));
        self.absorb(sp, &lanes);
    }

    /// `append_scalars(tag, ·)` of the `n` lanes at `at` on, absorbed where
    /// they lie and returned as base values.
    fn append_load(&mut self, sp: &mut Self::Sponge, tag: Tag, at: At, n: usize) -> Vec<Self::V> {
        self.begin(sp, tag, Lane::Const(Fp::from_u64(n as u64)));
        self.absorb_load(sp, at, n)
    }

    /// `append_ext(tag, ·)` of the `n` values whose `2n` lanes lie at `at`
    /// on, absorbed where they lie and returned as values.
    fn append_load_ext(
        &mut self,
        sp: &mut Self::Sponge,
        tag: Tag,
        at: At,
        n: usize,
    ) -> Vec<Self::V> {
        self.begin(sp, tag, Lane::Const(Fp::from_u64(2 * n as u64)));
        self.absorb_load_ext(sp, at, n)
    }

    /// The `n` lanes at `at` on, absorbed where they lie: a piece of a
    /// message [`Builder::begin`] opened.
    fn absorb_ram(&mut self, sp: &mut Self::Sponge, at: At, n: usize) {
        let lanes: Vec<_> = (0..n).map(|j| Lane::Ram(at.lane(j))).collect();
        self.absorb(sp, &lanes);
    }

    // -- composed: seals and the ledger (recursion.md §3.2) -----------------

    /// `seal(kind, x)`: `digest()` of a fresh sponge after
    /// `append_scalars(tag, [kind] ++ x)`, `tag` being `NODE_SEAL`.
    fn seal(&mut self, tag: Tag, kind: u64, x: &[Self::V]) -> [Self::V; RATE] {
        let mut sp = self.fresh();
        let mut lanes = frame(tag, 1 + x.len());
        lanes.push(Lane::Const(Fp::from_u64(kind)));
        lanes.extend(x.iter().map(|&v| Lane::Base(v)));
        self.absorb(&mut sp, &lanes);
        self.digest(sp)
    }

    /// The `digest()` of a sponge that stays A64 at every layer (W13): a
    /// key's identity and setup commitments' digests, and `fam` over
    /// identities. A back end under another suite computes it natively from
    /// the constant lanes absorbed.
    fn key_digest(&mut self, sp: Self::Sponge) -> [Self::V; RATE] {
        self.digest(sp)
    }

    /// [`Builder::seal`] of constant lanes, as constants: an A64 back end's
    /// computed natively.
    fn sealed(&mut self, kind: u64, lanes: &[Fp]) -> [Self::V; RATE] {
        let d = verifier_core::seal(kind, lanes);
        core::array::from_fn(|j| self.base(d[j].to_u64()))
    }

    /// The ledger's load (L1, L2): `Σ`, the eight lanes at `LEDGER_IN`. A
    /// phase program's and `FINISH`'s op 0.
    fn ledger_load(&mut self, ledger: &Ledger) -> [Self::V; RATE] {
        let sigma = self.load(At::Abs(ledger.input), RATE);
        core::array::from_fn(|j| sigma[j])
    }

    /// The ledger's check (L2): `seal(LEDGER, record) = Σ`, `record` read at
    /// the call's `dp`. Returns the anchor (L5): a zero the check asserts,
    /// computed from `Σ` and so from op 0, which [`Builder::ledger_store`]
    /// adds into every lane it stores.
    fn ledger_check(
        &mut self,
        ledger: &Ledger,
        sigma: &[Self::V; RATE],
        record: &[Self::V],
        class: Class,
    ) -> Self::V {
        let seal = self.seal(ledger.tag, ledger.kind, record);
        anchor(self, &seal, sigma, class)
    }

    /// [`Builder::ledger_check`] of the record whose `n` lanes lie at `at`,
    /// absorbed into its seal where they lie (`docs/spec/recursion.md` §6.4
    /// item 5): each word touched once, and an op a lane fewer than loading
    /// the lanes and sealing the values. The same message as
    /// [`Builder::seal`]'s; returns the record's lanes, as base values, and
    /// the anchor.
    fn ledger_check_at(
        &mut self,
        ledger: &Ledger,
        sigma: &[Self::V; RATE],
        at: At,
        n: usize,
        class: Class,
    ) -> (Vec<Self::V>, Self::V) {
        let mut sp = self.fresh();
        let mut lanes = frame(ledger.tag, 1 + n);
        lanes.push(Lane::Const(Fp::from_u64(ledger.kind)));
        self.absorb(&mut sp, &lanes);
        let record = self.absorb_load(&mut sp, at, n);
        let seal = self.digest(sp);
        let anchor = anchor(self, &seal, sigma, class);
        (record, anchor)
    }

    /// The ledger's store (L3, L4, L5): `Σ′ = seal(LEDGER, record)` at
    /// `LEDGER_OUT`, each lane plus the `anchor` [`Builder::ledger_check`]
    /// returned. A phase program's last op.
    fn ledger_store(&mut self, ledger: &Ledger, record: &[Self::V], anchor: Self::V) {
        let seal = self.seal(ledger.tag, ledger.kind, record);
        let lanes: Vec<_> = seal.iter().map(|&s| self.add(s, anchor)).collect();
        self.store(ledger.output, &lanes);
    }
}

/// The ledger check's assertions (L2): `seal = Σ`, lane by lane. Returns the
/// anchor (L5), the last zero asserted, computed from `Σ` and so from op 0.
fn anchor<B: Builder + ?Sized>(
    b: &mut B,
    seal: &[B::V; RATE],
    sigma: &[B::V; RATE],
    class: Class,
) -> B::V {
    let mut anchor = None;
    for (&s, &t) in seal.iter().zip(sigma) {
        let d = b.sub(s, t);
        anchor = Some(b.assert_zero(d, class));
    }
    anchor.expect("a seal has eight lanes")
}

/// A message's frame, `tag` then its length, as constant lanes.
fn frame<V>(tag: Tag, len: usize) -> Vec<Lane<V>> {
    vec![
        Lane::Const(Fp::from_u64(tag)),
        Lane::Const(Fp::from_u64(len as u64)),
    ]
}
