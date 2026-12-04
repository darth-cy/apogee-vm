//! `SHARD(f, h)`, `SHARD_END(at)` and `WORDS(string, n, last)`,
//! `docs/spec/recursion.md` §4.3 item 2: one shard of an opening batch
//! verified as `verify_shard_local` verifies it (`docs/spec/proof.md` §6
//! steps 4–10c), its GKR pass driven by the circuit's artifact
//! (`docs/spec/gkr.md` §5), its digest absorbed as the batch's O2, and a
//! public window's step 10c walked over its string.
//!
//! Each is a phase program of the `BATCH` phase: op 0 loads `Σ`, `R` is held
//! to it, the batch blob ([`Batch`], its shard form) to `R.batch`, and the
//! last op stores `Σ′` ([`super::frame`]). A call's data at `dp`:
//!
//! ```text
//! SHARD      R, B, then the shard: index, [window: ZERO_WINDOWS only], the proof's global
//!            digest, ts_window, the W commitment's lanes, the outputs, each transition's
//!            rounds and claims from the top transition down, d_M, d_S, [len: a public window]
//! SHARD_END  R, B, the pending state: the shard's digest, the seal of the walk to come
//! WORDS      R, B, the pending blob P, then the piece's words
//! ```
//!
//! **The O2 shared** (§6.4 item 1). `SHARD` is one program a `(f, h)`: it
//! leaves its digest, with the seal of a public window's walk to come (0 for
//! none), as the pending state of the stage `SHARD_END`. `SHARD_END(at)`, a
//! small program of each of the batch sponge's four positions, absorbs the
//! digest as O2 and leaves the walk's seal pending, so a public window's
//! `WORDS` follow it.
//!
//! **What `SHARD` checks** is `verify_shard_local`'s, in its order: step 4
//! (the time window), step 5 (the seed's digest), the shapes (fixed by the
//! program, so the plan refuses a proof of another shape as step 6 does), the
//! GKR pass (step 7, its classes), step 9 per channel. Step 8 holds by
//! construction: every claim is at the one point the pass ends at. Step 10a
//! is the record's: the record carries the proof's roots, and closing holds
//! the chain to the statement's `h_star` (`docs/spec/proof.md` §10.3, C3).
//! Step 10c is [`words`]'s, the string's length varying.
//!
//! Every op is a [`Builder`] op, so the program runs natively and is emitted
//! as RX alike (§6). [`run`] lays out the calls' data and runs them natively.

pub mod run;

use crate::programs::opening::generic::{self, KindAt, Running, RUNNING_LANES};

use std::collections::BTreeMap;

use constants::memory::{RAM_LIVE_BIT, READ_ROOT, TS_BITS, WRITE_ROOT};
use constants::recursion::{phase, seal};
use constants::transcript_tags as tags;
use constants::{address_space, challenge_slot as slot, family, lookup_channel};
use constraints::{CircuitArtifact, Coeff, GateDef, PolyAddress, VirtualKind};
use field::{Fp, Fp2};
use transcript::{RATE, WIDTH};
use verifier_core::{
    advice_first_window, committed_groups, opening_shape, FamilyCircuit, Kind, VerifyError,
};

use super::frame::{assert_is, enter, leave, seal_lanes, Cursor, Digest, Record, BLOB, ORDER};
use crate::builder::{Builder, Class, Lane, Ledger, Saved, LANE_BYTES};

// -- classes: verify_shard_local's, word for word -------------------------------

/// Step 4.
pub const TIME_WINDOW: Class =
    VerifyError::Statement("the time window is not [start, end) in the clock");
/// Step 5.
pub const SEED: Class = VerifyError::Statement("the proof was made for another statement");
/// Step 7's `MissingChallenge`, a property of the circuit.
pub const SLOT: Class = VerifyError::Malformed("the circuit names a challenge no shard draws");
/// Step 10c's, a property of the circuit.
pub const NO_VALUE: Class = VerifyError::Malformed("a public value shard has no value column");
/// Step 10c, the input.
pub const INPUT: Class =
    VerifyError::MemoryArgument("the public input window is not the statement's input");
/// Step 10c, the output.
pub const OUTPUT: Class =
    VerifyError::MemoryArgument("the public output window is not the statement's output");

/// Step 7's class at transition `k`: `LayerInconsistency { layer: k }`.
/// `SHARD(f, h)`'s refusal of a position of another family: the advice
/// picks the program, and the position names its family.
pub const FAMILY: Class =
    VerifyError::Malformed("the proof names a shard the statement does not have");
/// A position whose memory commitment is not its family's `M` shape.
pub const MEMORY_SHAPE: Class =
    VerifyError::Malformed("the memory commitment is not the circuit's memory columns' shape");
/// A position's window that is not its shard's: for `ZERO_WINDOWS` an id
/// not above the cursor's last or past the address space, for another
/// window family not `shard_window`'s, for any other family not 0.
pub const WINDOW: Class = VerifyError::Statement("a position's window is not its shard's");
/// A key entry its path does not hold to the key root `kt`.
pub const KEY: Class = VerifyError::Statement("a shard's key entry is not under the key root");

pub fn constraint(k: usize) -> Class {
    VerifyError::Constraint { layer: k }
}

// -- the batch blob's shard form -------------------------------------------------

/// The batch blob's stage, its first lane: which programs may continue it.
/// `ROOT` and the opening's programs number theirs after these.
pub mod stage {
    /// From `BATCH_BEGIN` to `s = b`: `SHARD` and `WORDS`, and `ROOT` at the
    /// end.
    pub const SHARDS: u64 = 1;
    /// After `SHARD`: its O2, `SHARD_END`, which returns to `SHARDS`.
    pub const SHARD_END: u64 = 6;
    /// After `STATEMENT`: the position's `SHARD`, its pending state the
    /// position's family, window, commitment lanes and `d_M`.
    pub const POSITION: u64 = 9;
}

/// `STATEMENT`'s pending state for `SHARD`: `f_s`, `w_s`, `ℓ`, then `d_M`.
pub const POSITION_LANES: usize = 3 + RATE;

/// The cursor's lanes beside `B` (`docs/spec/recursion.md` §4.1): one count
/// a family id, then the last `ZERO_WINDOWS` id.
pub const CURSOR_LANES: usize = family::COUNT as usize + 1;

/// A key root's depth: 64 slots (`docs/spec/proof.md` §10.1).
pub const KEY_DEPTH: usize = 6;

/// `SHARD_END`'s pending state: the shard's digest, then the seal of the
/// public window's walk to come, 0 for none.
pub const END_LANES: usize = 2 * RATE;

/// The strings a public window carries, as `WORDS` and the blobs name them.
pub const INPUT_STRING: u64 = 0;
pub const OUTPUT_STRING: u64 = 1;

/// The window's variables: `PUBLIC_WINDOW_HEIGHT` words.
pub const PUBLIC_VARS: usize = family::PUBLIC_WINDOW_HEIGHT.trailing_zeros() as usize;

/// The position of a `WORDS` sponge between calls: its message's frame, two
/// lanes, then whole rate blocks.
pub const STRING_AT: u8 = 2;

/// Where `B` lies past `R`; a `SHARD` call's data past `B`; a `SHARD_END`
/// call's pending state and a `WORDS` call's `P` past `B`, and its words
/// past `P`.
const BATCH_AT: u32 = LANE_BYTES * Record::<()>::LANES as u32;
const SHARD_DATA_AT: u32 = BATCH_AT + LANE_BYTES * Batch::<()>::LANES as u32;
const PENDING_AT: u32 = SHARD_DATA_AT;
const WORDS_DATA_AT: u32 = PENDING_AT + LANE_BYTES * Pending::<()>::LANES as u32;

/// The batch blob `B` while its shards run, `docs/spec/recursion.md` §4.3:
/// `R.batch = seal(BATCH, B)`, its **shard form**. `glob` and the products
/// are `Fp2` values, two lanes each; every other field is base lanes. The
/// cursor's 34 lanes ride beside it under `w_s`, their seal (§4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Batch<V> {
    pub stage: V,
    /// The batch's range `[a, b)` and the next position `s`.
    pub a: V,
    pub b: V,
    pub s: V,
    /// The block's identity and key root, as `BATCH_BEGIN` read them.
    pub identity: Digest<V>,
    pub kt: Digest<V>,
    /// The five memory challenges, then the global state digest.
    pub glob: [V; 6],
    /// The global sponge at `a` and at `s`: its position, then its 16 lanes.
    pub g_a: [V; 1 + WIDTH],
    pub g_s: [V; 1 + WIDTH],
    /// The cursor's seal at `a` and at `s`.
    pub w_a: Digest<V>,
    pub w_s: Digest<V>,
    /// `P_read`, `P_write` over the batch's shards so far.
    pub products: [V; 2],
    /// The claim chain, one link a shard (§3.5's producer).
    pub claims: Digest<V>,
    /// The layout's totals, each shard's kind's part added
    /// (`docs/spec/recursion.md` §5.1 item 1): what `ROOT(μ)` lays the root
    /// out from and `ROOT_END(μ)` holds the groups' running offsets to.
    pub totals: [V; RUNNING_LANES],
    /// The strings seen, input then output: 1 then the digest, or 9 zeros.
    pub strings: [[V; 1 + RATE]; 2],
    /// `seal(BATCH, P)` of the pending state, 0 when none.
    pub pending: Digest<V>,
    /// The batch transcript: its `absorbed` count, then its 16 lanes.
    pub sponge: [V; 1 + WIDTH],
}

/// Where `g_s`'s position lies in `B`'s lanes.
pub const G_S_AT: usize = HEAD_LANES + 12 + 1 + WIDTH;
/// The lanes of `B` before `glob`: the stage, `a`, `b`, `s`, `identity`, `kt`.
const HEAD_LANES: usize = 4 + 2 * RATE;
/// The lanes between `glob` and the products: `g_a`, `g_s`, `w_a`, `w_s`.
const WALK_LANES: usize = 2 * (1 + WIDTH) + 2 * RATE;
/// The lanes past the products.
const TAIL_LANES: usize = RATE + RUNNING_LANES + 2 * (1 + RATE) + RATE + 1 + WIDTH;

impl<V: Copy> Batch<V> {
    pub const LANES: usize = HEAD_LANES + 12 + WALK_LANES + 4 + TAIL_LANES;

    /// Its lanes as a seal absorbs them.
    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out = base(&[self.stage, self.a, self.b, self.s]);
        out.extend(base(&self.identity));
        out.extend(base(&self.kt));
        out.extend(ext(&self.glob));
        out.extend(base(&self.g_a));
        out.extend(base(&self.g_s));
        out.extend(base(&self.w_a));
        out.extend(base(&self.w_s));
        out.extend(ext(&self.products));
        out.extend(base(&self.claims));
        out.extend(base(&self.totals));
        out.extend(base(&self.strings[0]));
        out.extend(base(&self.strings[1]));
        out.extend(base(&self.pending));
        out.extend(base(&self.sponge));
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    /// The blob whose lanes lie at `dp + at`, each read once. Its seal is
    /// the caller's to check.
    pub fn load<B: Builder<V = V>>(b: &mut B, at: u32) -> Batch<V> {
        let mut cur = Cursor(at);
        let head = b.load(cur.take(HEAD_LANES), HEAD_LANES);
        let glob = b.load_ext(cur.take(12), 6);
        let walk = b.load(cur.take(WALK_LANES), WALK_LANES);
        let products = b.load_ext(cur.take(4), 2);
        let tail = b.load(cur.take(TAIL_LANES), TAIL_LANES);
        Batch::assemble(&head, &glob, &walk, &products, &tail)
    }

    /// [`Batch::load`], held to `sealed = seal(BATCH, ·)` of its lanes: the
    /// lanes absorbed into the seal where they lie, as the ledger's record
    /// is (`docs/spec/recursion.md` §6.4 item 5), each word touched once and
    /// no op to move a value back to the sponge. A seal not `sealed` is
    /// refused as `class`.
    pub fn load_held<B: Builder<V = V>>(
        b: &mut B,
        at: u32,
        sealed: &Digest<V>,
        class: Class,
    ) -> Batch<V> {
        let mut sp = b.fresh();
        b.absorb(
            &mut sp,
            &[
                Lane::Const(Fp::from_u64(tags::NODE_SEAL)),
                Lane::Const(Fp::from_u64(1 + Self::LANES as u64)),
                Lane::Const(Fp::from_u64(seal::BATCH)),
            ],
        );
        let mut cur = Cursor(at);
        let head = b.absorb_load(&mut sp, cur.take(HEAD_LANES), HEAD_LANES);
        let glob = b.absorb_load_ext(&mut sp, cur.take(12), 6);
        let walk = b.absorb_load(&mut sp, cur.take(WALK_LANES), WALK_LANES);
        let products = b.absorb_load_ext(&mut sp, cur.take(4), 2);
        let tail = b.absorb_load(&mut sp, cur.take(TAIL_LANES), TAIL_LANES);
        let digest = b.digest(sp);
        b.assert_all_eq(&digest, sealed, class);
        Batch::assemble(&head, &glob, &walk, &products, &tail)
    }

    fn assemble(head: &[V], glob: &[V], walk: &[V], products: &[V], tail: &[V]) -> Batch<V> {
        let d = |xs: &[V]| -> Digest<V> { core::array::from_fn(|j| xs[j]) };
        let s = |xs: &[V]| -> [V; 1 + RATE] { core::array::from_fn(|j| xs[j]) };
        let g = |xs: &[V]| -> [V; 1 + WIDTH] { core::array::from_fn(|j| xs[j]) };
        let totals = RATE;
        let strings = totals + RUNNING_LANES;
        let pending = strings + 2 * (1 + RATE);
        let sponge = pending + RATE;
        Batch {
            stage: head[0],
            a: head[1],
            b: head[2],
            s: head[3],
            identity: d(&head[4..]),
            kt: d(&head[4 + RATE..]),
            glob: core::array::from_fn(|j| glob[j]),
            g_a: g(walk),
            g_s: g(&walk[1 + WIDTH..]),
            w_a: d(&walk[2 * (1 + WIDTH)..]),
            w_s: d(&walk[2 * (1 + WIDTH) + RATE..]),
            products: [products[0], products[1]],
            claims: d(tail),
            totals: core::array::from_fn(|j| tail[totals + j]),
            strings: [s(&tail[strings..]), s(&tail[strings + 1 + RATE..])],
            pending: d(&tail[pending..]),
            sponge: core::array::from_fn(|j| tail[sponge + j]),
        }
    }
}

impl Batch<Fp2> {
    /// The blob of these lanes, as the native back end holds a blob.
    pub fn from_lanes(lanes: &[Fp]) -> Batch<Fp2> {
        assert_eq!(
            lanes.len(),
            Self::LANES,
            "a batch blob is {} lanes",
            Self::LANES
        );
        let base = |xs: &[Fp]| -> Vec<Fp2> { xs.iter().map(|&x| Fp2::from(x)).collect() };
        let ext =
            |xs: &[Fp]| -> Vec<Fp2> { xs.chunks(2).map(|c| Fp2 { c0: c[0], c1: c[1] }).collect() };
        let (head, rest) = lanes.split_at(HEAD_LANES);
        let (glob, rest) = rest.split_at(12);
        let (walk, rest) = rest.split_at(WALK_LANES);
        let (products, tail) = rest.split_at(4);
        Batch::assemble(
            &base(head),
            &ext(glob),
            &base(walk),
            &ext(products),
            &base(tail),
        )
    }
}

/// The pending blob `P` of a public window's walk, sealed in `B.pending`
/// with the kind `BATCH`: which string, the window claim `(u, v)`, the sum so
/// far, the next word's index and the string's sponge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pending<V> {
    pub string: V,
    pub u: [V; PUBLIC_VARS],
    pub v: V,
    pub sum: V,
    pub next: V,
    pub sponge: [V; 1 + WIDTH],
}

impl<V: Copy> Pending<V> {
    pub const LANES: usize = 1 + 2 * (PUBLIC_VARS + 2) + 1 + 1 + WIDTH;

    pub fn lanes(&self) -> Vec<Lane<V>> {
        let mut out = vec![Lane::Base(self.string)];
        out.extend(ext(&self.u));
        out.extend(ext(&[self.v, self.sum]));
        out.push(Lane::Base(self.next));
        out.extend(base(&self.sponge));
        debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), Self::LANES);
        out
    }

    pub fn load<B: Builder<V = V>>(b: &mut B, at: u32) -> Pending<V> {
        let mut cur = Cursor(at);
        let string = b.load(cur.take(1), 1)[0];
        let e = b.load_ext(cur.take(2 * (PUBLIC_VARS + 2)), PUBLIC_VARS + 2);
        let tail = b.load(cur.take(1 + 1 + WIDTH), 1 + 1 + WIDTH);
        Pending::assemble(string, &e, &tail)
    }

    fn assemble(string: V, e: &[V], tail: &[V]) -> Pending<V> {
        Pending {
            string,
            u: core::array::from_fn(|j| e[j]),
            v: e[PUBLIC_VARS],
            sum: e[PUBLIC_VARS + 1],
            next: tail[0],
            sponge: core::array::from_fn(|j| tail[1 + j]),
        }
    }
}

impl Pending<Fp2> {
    pub fn from_lanes(lanes: &[Fp]) -> Pending<Fp2> {
        assert_eq!(
            lanes.len(),
            Self::LANES,
            "a pending blob is {} lanes",
            Self::LANES
        );
        let e: Vec<Fp2> = lanes[1..1 + 2 * (PUBLIC_VARS + 2)]
            .chunks(2)
            .map(|c| Fp2 { c0: c[0], c1: c[1] })
            .collect();
        let tail: Vec<Fp2> = lanes[1 + 2 * (PUBLIC_VARS + 2)..]
            .iter()
            .map(|&x| Fp2::from(x))
            .collect();
        Pending::assemble(Fp2::from(lanes[0]), &e, &tail)
    }
}

fn base<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Base(x)).collect()
}

fn ext<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Ext(x)).collect()
}

// -- the shape of a shard's data ----------------------------------------------------

/// A shard proof of one circuit, lane for lane: what the program reads and
/// the plan lays out (`docs/spec/proof.md` §9's `ShardProof`, its shape the
/// circuit's, step 6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The `M` commitment's lanes, `ℓ_M`: its slices times their length, 0
    /// for a shape with no root level, as `verifier_core::key_entry` has it.
    pub memory_lanes: usize,
    /// The `W` commitment's lanes: its slices times their length, 0 for no
    /// witness column.
    pub witness_lanes: usize,
    /// The output map's entries.
    pub outputs: usize,
    /// Transition `k`'s rounds: layer `k + 1`'s variables.
    pub rounds: Vec<usize>,
    /// Transition `k`'s claims: layer `k`'s width, twice for a halving list.
    pub claims: Vec<usize>,
}

impl Shape {
    pub fn of(artifact: &CircuitArtifact) -> Shape {
        let columns = committed_groups(artifact)[1];
        let witness_lanes = match columns {
            0 => 0,
            c => {
                let (slices, len) = opening_shape(artifact).commitment_shape(c);
                slices * len
            }
        };
        let opening = opening_shape(artifact);
        let memory_lanes = opening.root().map_or(0, |_| {
            let (slices, len) = opening.commitment_shape(committed_groups(artifact)[0]);
            slices * len
        });
        let depth = artifact.depth();
        Shape {
            memory_lanes,
            witness_lanes,
            outputs: artifact.outputs.len(),
            rounds: (0..depth)
                .map(|k| artifact.layer_vars(k + 1) as usize)
                .collect(),
            claims: (0..depth)
                .map(|k| {
                    let w = artifact.layer_width(k) as usize;
                    if artifact.layers[k].halving {
                        2 * w
                    } else {
                        w
                    }
                })
                .collect(),
        }
    }
}

/// Whether `f`'s shards are windows: the five families `shard_window` names.
pub fn is_window(f: u32) -> bool {
    matches!(
        f,
        family::INIT_TEARDOWN
            | family::ZERO_WINDOWS
            | family::PUBLIC_INPUT
            | family::PUBLIC_OUTPUT
            | family::ADVICE_WINDOWS
    )
}

/// A public window's string, its value column's slot (`M[2] init_value` for
/// the input, `M[1] teardown_value` for the output) and its class; `None`
/// for every other family.
pub fn public(f: u32) -> Option<(u64, usize, Class)> {
    match f {
        family::PUBLIC_INPUT => Some((INPUT_STRING, 2, INPUT)),
        family::PUBLIC_OUTPUT => Some((OUTPUT_STRING, 1, OUTPUT)),
        _ => None,
    }
}

// -- literals and challenges as values ------------------------------------------------

/// Literal coefficients as `CONST` ops, each made once a program.
pub struct Literals<V>(BTreeMap<u64, V>);

impl<V: Copy> Literals<V> {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Literals<V> {
        Literals(BTreeMap::new())
    }

    /// The base value `x`.
    pub fn get<B: Builder<V = V>>(&mut self, b: &mut B, x: Fp) -> V {
        *self
            .0
            .entry(x.to_u64())
            .or_insert_with(|| b.constant(Fp2::from(x)))
    }

    pub fn one<B: Builder<V = V>>(&mut self, b: &mut B) -> V {
        self.get(b, Fp::ONE)
    }
}

/// The external challenges as values, by slot (`gkr_verify::ExternalChallenges`).
#[derive(Clone, Debug)]
pub struct Challenges<V>(pub BTreeMap<u32, V>);

impl<V: Copy> Challenges<V> {
    pub fn get(&self, s: u32) -> V {
        *self
            .0
            .get(&s)
            .expect("every slot a gate names has a value or a refusal")
    }
}

/// The slots a shard of `c` draws, `verifier_core::shard_challenges` over
/// values: slots 1 to 4 from `glob`; for a window family the derived slot 5
/// at `window` (`gkr_verify::window_challenges`, which keeps no slot 14),
/// else slot 14; then `g`, `β^1 … β^6` and, for a circuit reading the
/// decoder, its neutral slot (`gkr_verify::insert_lookup_challenges`).
pub fn challenges<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    c: &FamilyCircuit,
    glob: &[B::V; 6],
    window: Option<B::V>,
    g: B::V,
    beta: B::V,
) -> Challenges<B::V> {
    let mut m = BTreeMap::new();
    let memory = [
        slot::MEM_GAMMA,
        slot::MEM_ALPHA_ADDR,
        slot::MEM_ALPHA_TS,
        slot::MEM_ALPHA_VAL,
    ];
    for (j, s) in memory.into_iter().enumerate() {
        m.insert(s, glob[j]);
    }
    match window {
        Some(w) => {
            // γ_M + RAM + α_addr·(4·2^h·window): the integer below 2^64, its
            // residue the field product's.
            let k = lit.get(b, Fp::from_u64(4u64 << c.artifact.trace_vars));
            let first = b.mul(k, w);
            let ram = lit.get(b, Fp::from_u64(address_space::RAM.into()));
            let g_ram = b.add(glob[0], ram);
            let constant = b.muladd(glob[1], first, g_ram);
            m.insert(slot::MEM_WINDOW_CONSTANT, constant);
        }
        None => {
            m.insert(slot::MEM_ALPHA_HI, glob[4]);
        }
    }
    m.insert(slot::LOOKUP_G, g);
    let mut power = beta;
    for (i, s) in slot::LOOKUP_BETA_POWERS.iter().enumerate() {
        m.insert(*s, power);
        if i + 1 < slot::LOOKUP_BETA_POWERS.len() {
            power = b.mul(power, beta);
        }
    }
    let width = c
        .artifact
        .lookups
        .iter()
        .find(|l| l.channel == lookup_channel::DECODER)
        .map_or(0, |l| l.tuple.len());
    if width > 0 {
        let one = lit.one(b);
        let (mut sum, mut pw) = (one, one);
        for _ in 1..width {
            pw = b.mul(pw, beta);
            sum = b.add(sum, pw);
        }
        let neutral = b.sub(g, sum);
        m.insert(slot::LOOKUP_DECODER_NEUTRAL, neutral);
    }
    Challenges(m)
}

/// The first slot a gate of `artifact` names that `ch` lacks:
/// `gkr_verify::check_challenges`, decided once a program.
pub fn missing_slot<V>(artifact: &CircuitArtifact, ch: &Challenges<V>) -> Option<u32> {
    artifact.layers.iter().find_map(|list| {
        list.cached
            .iter()
            .map(|e| &e.gate)
            .chain(list.producing.iter().map(|e| &e.gate))
            .chain(list.enforcing.iter().map(|e| &e.gate))
            .flat_map(|g| g.coefficients())
            .find_map(|c| match c {
                Coeff::Challenge(s) if !ch.0.contains_key(&s) => Some(s),
                _ => None,
            })
    })
}

// -- the gate kernel over a builder -----------------------------------------------------

fn coefficient<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    c: Coeff,
    ch: &Challenges<B::V>,
) -> B::V {
    match c {
        Coeff::Literal(x) => lit.get(b, x),
        Coeff::Challenge(s) => ch.get(s),
    }
}

/// `acc + c·v`, a unit literal by an `ADD` or `SUB`.
fn add_scaled<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    acc: B::V,
    c: Coeff,
    v: B::V,
    ch: &Challenges<B::V>,
) -> B::V {
    match c {
        Coeff::Literal(x) if x == Fp::ONE => b.add(acc, v),
        Coeff::Literal(x) if x == -Fp::ONE => b.sub(acc, v),
        _ => {
            let k = coefficient(b, lit, c, ch);
            b.muladd(k, v, acc)
        }
    }
}

fn affine<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    terms: &[(Coeff, PolyAddress)],
    constant: Coeff,
    vals: &[B::V],
    ch: &Challenges<B::V>,
) -> B::V {
    let mut acc = coefficient(b, lit, constant, ch);
    for ((k, _), &v) in terms.iter().zip(vals) {
        acc = add_scaled(b, lit, acc, *k, v, ch);
    }
    acc
}

/// `gkr_verify::eval_gate` as builder ops: one value per operand in
/// `GateDef::operands` order, a halving shape's each at child 0 then child 1.
pub fn gate<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    gate: &GateDef,
    vals: &[B::V],
    ch: &Challenges<B::V>,
) -> B::V {
    match gate {
        GateDef::Linear { terms, constant } => affine(b, lit, terms, *constant, vals, ch),
        GateDef::Product { coeff, .. } => {
            let p = b.mul(vals[0], vals[1]);
            match coeff {
                Coeff::Literal(x) if *x == Fp::ONE => p,
                _ => {
                    let k = coefficient(b, lit, *coeff, ch);
                    b.mul(k, p)
                }
            }
        }
        GateDef::MaskIntoIdentity { .. } => {
            let one = lit.one(b);
            let rest = b.sub(one, vals[1]);
            b.muladd(vals[0], vals[1], rest)
        }
        GateDef::AffineProduct {
            left,
            left_constant,
            right,
            right_constant,
        } => {
            let t = left.len();
            let l = affine(b, lit, left, *left_constant, &vals[..t], ch);
            let r = affine(b, lit, right, *right_constant, &vals[t..], ch);
            b.mul(l, r)
        }
        GateDef::TreeProduct { .. } => b.mul(vals[0], vals[1]),
        // p(·,0)·q(·,1) + p(·,1)·q(·,0), the values p0, p1, q0, q1.
        GateDef::TreeCross { .. } => {
            let cross = b.mul(vals[1], vals[2]);
            b.muladd(vals[0], vals[3], cross)
        }
        GateDef::Quadratic {
            constant,
            linear,
            products,
        } => {
            let t = linear.len();
            let mut acc = affine(b, lit, linear, *constant, &vals[..t], ch);
            for ((k, _, _), yz) in products.iter().zip(vals[t..].chunks_exact(2)) {
                let p = b.mul(yz[0], yz[1]);
                acc = add_scaled(b, lit, acc, *k, p, ch);
            }
            acc
        }
    }
}

/// Where a column operand of list `k` sits in layer `k`'s value order.
fn column(artifact: &CircuitArtifact, op: &PolyAddress) -> usize {
    let (m, w) = (artifact.memory.len(), artifact.witness.len());
    match *op {
        PolyAddress::Memory(i) => i as usize,
        PolyAddress::Witness(i) => m + i as usize,
        PolyAddress::Setup(i) => m + w + i as usize,
        PolyAddress::Inner { offset, .. } => offset as usize,
        other => panic!("a validated artifact's gate list reads no {other} as a column"),
    }
}

/// Transition `k`'s summand `S_k` at one point as builder ops,
/// `gkr_verify::summand`: every producing then enforcing gate weighted by
/// `weights`, cached entries evaluated first and substituted. `lower` holds
/// layer `k`'s values (child 0 for a halving list), `upper` child 1's,
/// `virtuals` one value per `artifact.virtuals` entry.
#[allow(clippy::too_many_arguments)]
pub fn summand<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    artifact: &CircuitArtifact,
    k: usize,
    weights: &[B::V],
    lower: &[B::V],
    upper: &[B::V],
    virtuals: &[B::V],
    ch: &Challenges<B::V>,
) -> B::V {
    let list = &artifact.layers[k];
    let mut terms: Vec<B::V> = Vec::new();
    if list.halving {
        for entry in &list.producing {
            let mut vals = Vec::new();
            for op in entry.gate.operands() {
                let x = column(artifact, &op);
                vals.extend([lower[x], upper[x]]);
            }
            terms.push(gate(b, lit, &entry.gate, &vals, ch));
        }
    } else {
        let mut cached: Vec<B::V> = Vec::with_capacity(list.cached.len());
        let resolve = |op: PolyAddress, cached: &[B::V]| match op {
            PolyAddress::Virtual(kind) => {
                virtuals[artifact
                    .virtuals
                    .iter()
                    .position(|(v, _)| *v == kind)
                    .expect("a validated artifact lists every virtual table it reads")]
            }
            PolyAddress::Cached { offset, .. } => cached[offset as usize],
            other => lower[column(artifact, &other)],
        };
        for e in &list.cached {
            let vals: Vec<B::V> = e
                .gate
                .operands()
                .into_iter()
                .map(|op| resolve(op, &cached))
                .collect();
            let v = gate(b, lit, &e.gate, &vals, ch);
            cached.push(v);
        }
        let gates = list
            .producing
            .iter()
            .map(|e| &e.gate)
            .chain(list.enforcing.iter().map(|e| &e.gate));
        for g in gates {
            let vals: Vec<B::V> = g
                .operands()
                .into_iter()
                .map(|op| resolve(op, &cached))
                .collect();
            terms.push(gate(b, lit, g, &vals, ch));
        }
    }
    let mut acc: Option<B::V> = None;
    for (t, &w) in terms.iter().zip(weights) {
        acc = Some(match acc {
            None => b.mul(*t, w),
            Some(a) => b.muladd(*t, w, a),
        });
    }
    acc.unwrap_or_else(|| b.zero())
}

/// `Σ_j 2^j·y_j` over `ys`, by Horner from the highest.
fn binary<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, ys: &[B::V]) -> B::V {
    let two = lit.get(b, Fp::from_u64(2));
    let mut acc = b.zero();
    for &y in ys.iter().rev() {
        acc = b.muladd(acc, two, y);
    }
    acc
}

/// A virtual table's closed form at `point`, `gkr_verify::virtual_at_point`.
pub fn virtual_at<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    kind: VirtualKind,
    point: &[B::V],
) -> B::V {
    match kind {
        VirtualKind::RowIndex => binary(b, lit, point),
        VirtualKind::RamLive => {
            let one = lit.one(b);
            let mut acc = one;
            for &y in &point[point.len().min(RAM_LIVE_BIT as usize)..] {
                let t = b.sub(one, y);
                acc = b.mul(acc, t);
            }
            b.sub(one, acc)
        }
        VirtualKind::Range19 => binary(b, lit, &point[..point.len().min(19)]),
        VirtualKind::Range16 => binary(b, lit, &point[..point.len().min(16)]),
    }
}

/// `eq(p, r) = Π_j (p_j·r_j + (1 − p_j)(1 − r_j))`, `poly::eq_eval`, as
/// `(2p_j − 1)·r_j + (1 − p_j)` a coordinate.
pub fn eq<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, p: &[B::V], r: &[B::V]) -> B::V {
    assert_eq!(p.len(), r.len(), "eq over two points of one dimension");
    let one = lit.one(b);
    let mut acc = one;
    for (&pj, &rj) in p.iter().zip(r) {
        let twice = b.add(pj, pj);
        let slope = b.sub(twice, one);
        let rest = b.sub(one, pj);
        let e = b.muladd(slope, rj, rest);
        acc = b.mul(acc, e);
    }
    acc
}

/// `λ^0 … λ^{n−1}`.
fn powers<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, lambda: B::V, n: usize) -> Vec<B::V> {
    let mut out = Vec::with_capacity(n);
    let mut acc = lit.one(b);
    for j in 0..n {
        out.push(acc);
        if j + 1 < n {
            acc = b.mul(acc, lambda);
        }
    }
    out
}

// -- the GKR pass ---------------------------------------------------------------------------

/// What the pass leaves: the outputs, in output-map order, and the base
/// claims, layer 0's values in layout order at one point `u`.
pub struct Pass<V> {
    pub outputs: Vec<V>,
    pub point: Vec<V>,
    pub values: Vec<V>,
}

/// The backward pass, `gkr_verify::verify` (`docs/spec/gkr.md` §5.2) over
/// the sponge `sp`, the proof read at `cur`: O1 the outputs, then for each
/// transition from the top L1 `λ`, L2's rounds (each `g(0) + g(1)` the claim,
/// then `ρ_i`), L3's claims, the final check `claim = eq(p, ρ)·S_k`, and L4's
/// line for a halving list. Every check of transition `k` refuses as
/// `Constraint { layer: k }`; a circuit naming a slot `ch` lacks is refused
/// first, as `Malformed`.
pub fn gkr<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    artifact: &CircuitArtifact,
    ch: &Challenges<B::V>,
    sp: &mut B::Sponge,
    cur: &mut Cursor,
) -> Pass<B::V> {
    let mut ch = ch.clone();
    if let Some(s) = missing_slot(artifact, &ch) {
        // verify refuses every proof of such a circuit before its transcript:
        // so does the program, and the slot's stand-in is never trusted.
        let one = lit.one(b);
        b.assert_zero(one, SLOT);
        let z = b.zero();
        ch.0.insert(s, z);
        while let Some(s) = missing_slot(artifact, &ch) {
            ch.0.insert(s, z);
        }
    }
    let n_out = artifact.outputs.len();
    let outputs = b.append_load_ext(sp, tags::GKR_OUTPUTS, cur.take(2 * n_out), n_out);
    let zero = b.zero();
    let mut values = vec![zero; n_out];
    for (&v, out) in outputs.iter().zip(&artifact.outputs) {
        if let PolyAddress::Inner { offset, .. } = *out {
            values[offset as usize] = v;
        }
    }
    let mut point: Vec<B::V> = Vec::new();
    for k in (0..artifact.depth()).rev() {
        let class = constraint(k);
        let list = &artifact.layers[k];

        // L1.
        let lambda = b.challenge(sp, tags::GKR_BATCH);
        let weights = powers(b, lit, lambda, list.producing.len() + list.enforcing.len());
        let mut claim = b.zero();
        for (&v, &w) in values.iter().zip(&weights) {
            claim = b.muladd(v, w, claim);
        }

        // L2: g(0) + g(1) = 2·g_0 + g_1 + g_2 + g_3.
        let mut rho = Vec::new();
        for _ in 0..artifact.layer_vars(k + 1) {
            let g = b.append_load_ext(sp, tags::SUMCHECK_ROUND, cur.take(8), 4);
            let twice = b.add(g[0], g[0]);
            let s1 = b.add(twice, g[1]);
            let s2 = b.add(s1, g[2]);
            let sum = b.add(s2, g[3]);
            b.assert_eq(sum, claim, class);
            let r = b.challenge(sp, tags::SUMCHECK_CHALLENGE);
            let h3 = b.muladd(g[3], r, g[2]);
            let h2 = b.muladd(h3, r, g[1]);
            claim = b.muladd(h2, r, g[0]);
            rho.push(r);
        }

        // L3 and the final check.
        let n = if list.halving {
            2 * artifact.layer_width(k) as usize
        } else {
            artifact.layer_width(k) as usize
        };
        let evals = b.append_load_ext(sp, tags::GKR_LAYER_CLAIMS, cur.take(2 * n), n);
        let s = if list.halving {
            let lower: Vec<B::V> = evals.iter().step_by(2).copied().collect();
            let upper: Vec<B::V> = evals.iter().skip(1).step_by(2).copied().collect();
            summand(b, lit, artifact, k, &weights, &lower, &upper, &[], &ch)
        } else {
            let mut virtuals: Vec<B::V> = Vec::with_capacity(artifact.virtuals.len());
            for (kind, _) in &artifact.virtuals {
                virtuals.push(virtual_at(b, lit, *kind, &rho));
            }
            summand(b, lit, artifact, k, &weights, &evals, &[], &virtuals, &ch)
        };
        let e = eq(b, lit, &point, &rho);
        let rhs = b.mul(e, s);
        b.assert_eq(claim, rhs, class);

        // L4.
        if list.halving {
            let tau = b.challenge(sp, tags::GKR_CHILD);
            let mut next = Vec::with_capacity(evals.len() / 2);
            for pair in evals.chunks(2) {
                let d = b.sub(pair[1], pair[0]);
                next.push(b.muladd(tau, d, pair[0]));
            }
            values = next;
            point = rho;
            point.push(tau);
        } else {
            values = evals;
            point = rho;
        }
    }
    Pass {
        outputs,
        point,
        values,
    }
}

// -- SHARD -----------------------------------------------------------------------------------

/// What a `SHARD` or `WORDS` call leaves: `R′`, whose seal it stored, the
/// batch blob `R′.batch` seals, and the pending blob `B′.pending` seals while
/// a walk runs. The plan lays them out for the next call.
#[derive(Clone, Debug)]
pub struct Left<V> {
    pub record: Record<V>,
    pub batch: Vec<Lane<V>>,
    pub pending: Option<Vec<Lane<V>>>,
    /// The cursor's lanes past a `SHARD`, which ride beside `B` under `w_s`.
    pub cursor: Option<Vec<V>>,
}

/// The values a `SHARD` call computed, beside what it left: the shard digest
/// (S5), its claims, its roots and `d_W`, as `ColumnClaims` holds them; and
/// a public window's walk blob, whose seal `SHARD_END` leaves pending, for
/// the plan to lay out before its `WORDS`.
#[derive(Clone, Debug)]
pub struct Shard<V> {
    pub left: Left<V>,
    pub digest: Digest<V>,
    pub point: Vec<V>,
    pub values: Vec<V>,
    pub roots: [V; 2],
    pub d_w: Digest<V>,
    pub walk: Option<Vec<Lane<V>>>,
}

/// `start ≤ end ≤ 2^38`, both lanes below `2^39`: step 4.
fn time_window<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, start: B::V, end: B::V) {
    b.bound(start, 39, TIME_WINDOW);
    b.bound(end, 39, TIME_WINDOW);
    let clock = lit.get(b, Fp::from_u64(1 << TS_BITS));
    let room = b.sub(clock, end);
    b.bound(room, 39, TIME_WINDOW);
    let span = b.sub(end, start);
    b.bound(span, 39, TIME_WINDOW);
}

/// The batch blob and `R`, held to `Σ` and to each other, the blob's stage
/// `stage`.
fn resume_batch<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    stage: u64,
) -> (Record<B::V>, B::V, Batch<B::V>) {
    let e = enter(b, ledger);
    assert_is(b, e.record.phase, phase::BATCH, ORDER);
    let batch = Batch::load_held(b, BATCH_AT, &e.record.batch, BLOB);
    assert_is(b, batch.stage, stage, ORDER);
    (e.record, e.anchor, batch)
}

/// Seals `batch` into `R′.batch` and leaves the ledger.
fn finish<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    mut record: Record<B::V>,
    anchor: B::V,
    batch: &Batch<B::V>,
    pending: Option<Vec<Lane<B::V>>>,
) -> Left<B::V> {
    let lanes = batch.lanes();
    record.batch = seal_lanes(b, seal::BATCH, &lanes);
    leave(b, ledger, &record, anchor);
    Left {
        record,
        batch: lanes,
        pending,
        cursor: None,
    }
}

/// The sponge carried in `lanes` (its position, then 16 lanes), resumed at
/// `at`, which the blob must hold.
pub fn resume<B: Builder>(b: &mut B, lanes: &[B::V; 1 + WIDTH], at: u8) -> B::Sponge {
    assert_is(b, lanes[0], at.into(), ORDER);
    b.restore(&Saved {
        lanes: core::array::from_fn(|j| lanes[1 + j]),
        absorbed: at,
        squeezed: RATE as u8,
    })
}

/// `sp` carried as a blob's lanes: its position, then its 16 lanes.
pub fn park<B: Builder>(b: &mut B, sp: B::Sponge) -> [B::V; 1 + WIDTH] {
    let saved = b.save(sp);
    assert_eq!(
        saved.squeezed, RATE as u8,
        "a carried sponge is between absorbs"
    );
    let p = b.base(saved.absorbed.into());
    core::array::from_fn(|j| if j == 0 { p } else { saved.lanes[j - 1] })
}

/// The window `shard_window` gives shard `index` of `f` at `2^h` rows for
/// a window family but `ZERO_WINDOWS`, whose ids the cursor holds; `None`
/// for a family whose rows are not a window.
fn window<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    f: u32,
    h: u32,
    index: B::V,
) -> Option<B::V> {
    let constant = |b: &mut B, lit: &mut Literals<B::V>, x: u32| lit.get(b, Fp::from_u64(x.into()));
    match f {
        family::INIT_TEARDOWN => Some(b.zero()),
        family::PUBLIC_INPUT => Some(constant(b, lit, family::PUBLIC_INPUT_WINDOW)),
        family::PUBLIC_OUTPUT => Some(constant(b, lit, family::PUBLIC_OUTPUT_WINDOW)),
        family::ADVICE_WINDOWS => {
            let first = constant(b, lit, advice_first_window(1 << h));
            Some(b.add(first, index))
        }
        _ => None,
    }
}

/// Where a `STATEMENT` call's data and a `SHARD` call's cursor lie past `B`
/// and its pending state.
const STATEMENT_DATA_AT: u32 = SHARD_DATA_AT;
const CURSOR_AT: u32 = PENDING_AT + LANE_BYTES * POSITION_LANES as u32;
const SHARD_PROOF_AT: u32 = CURSOR_AT + LANE_BYTES * CURSOR_LANES as u32;

/// `STATEMENT(ℓ, g)`: G6a of the position `s < b` into the global sponge
/// carried in `B.g_s`, resumed at its position `g` (§4.3 item 2, §3.5): the
/// message `SHARD_POSITION [f_s, w_s]` of the position's family and window
/// from the data, then its memory commitment of `ℓ` lanes, whose digest
/// `d_M` it takes. Its data: `R`, `B`, then `f_s`, `w_s` and the
/// commitment's lanes. In the stage `SHARDS` with no walk pending; it
/// leaves `[f_s, w_s, ℓ, d_M]` pending for the position's `SHARD`, the stage
/// `POSITION`.
pub fn statement<B: Builder>(b: &mut B, ledger: &Ledger, ell: usize, g: u8) -> Left<B::V> {
    let (record, anchor, mut batch) = resume_batch(b, ledger, stage::SHARDS);
    for x in batch.pending {
        b.assert_zero(x, ORDER);
    }
    // s < b.
    let one = b.one();
    let left = b.sub(batch.b, batch.s);
    let left = b.sub(left, one);
    b.bound(left, 32, ORDER);

    let mut cur = Cursor(STATEMENT_DATA_AT);
    let mut sp = resume(b, &batch.g_s, g);
    let fw = b.append_load(&mut sp, tags::SHARD_POSITION, cur.take(2), 2);
    let lanes = b.append_load(&mut sp, tags::MEMORY_COMMITMENT, cur.take(ell), ell);
    batch.g_s = park(b, sp);
    let mut dsp = b.fresh();
    b.append_scalars(&mut dsp, tags::MEMORY_COMMITMENT, &lanes);
    let d_m = b.digest(dsp);

    let ell_v = b.base(ell as u64);
    let mut p = base(&[fw[0], fw[1], ell_v]);
    p.extend(base(&d_m));
    batch.pending = seal_lanes(b, seal::BATCH, &p);
    batch.stage = b.base(stage::POSITION);
    finish(b, ledger, record, anchor, &batch, Some(p))
}

/// `SHARD(f, h)`: the position's shard, of the circuit `c` (its family and
/// height), one program a `(f, h)` (§4.3 item 2, §6.4 item 1).
///
/// In the stage `POSITION`, its pending state `[f_s, w_s, ℓ, d_M]` held to
/// `B.pending`: `f_s = f` and `ℓ = ℓ_M`, the circuit's `M` lanes. The
/// cursor's lanes beside it, held to `B.w_s`, give the shard's index, its
/// family's count, which advances; `w_s` is held to its window — for
/// `ZERO_WINDOWS` an id above the cursor's last and at most `2^29/h − 1`,
/// which becomes the last, for another window family `shard_window`'s, for
/// any other family 0 — and the key entry `(f, h, ℓ_M, d_S)`, `d_S` from the
/// data, to `B.kt` by its path. Then steps 4, 5, S1–S3, the GKR pass, S5,
/// step 9; the roots into the products, and `seal(LINK, χ ++ [s, κ, d_M,
/// d_W, d_S, u, values])` into the claim chain, `κ` the kind of `(f, h)`,
/// four constant lanes, and its kind's part of the layout's totals. S5's
/// digest is left to [`shard_end`], the stage `SHARD_END`'s pending state
/// the digest and the seal of a public window's walk, 0 for none: its claim
/// `(u, v)` pending for [`words`], its string's sponge begun with `len` and
/// its sum `len·eq(u, 0)`.
pub fn shard<B: Builder>(b: &mut B, ledger: &Ledger, c: &FamilyCircuit) -> Shard<B::V> {
    let artifact = &c.artifact;
    let (f, h) = (c.family, artifact.trace_vars);
    let shape = Shape::of(artifact);
    let mut lit = Literals::new();

    let (record, anchor, mut batch) = resume_batch(b, ledger, stage::POSITION);
    let p = b.load(Cursor(PENDING_AT).take(POSITION_LANES), POSITION_LANES);
    let held = seal_lanes(b, seal::BATCH, &base(&p));
    b.assert_all_eq(&held, &batch.pending, BLOB);
    let (f_s, w_s, ell) = (p[0], p[1], p[2]);
    let d_m: Digest<B::V> = core::array::from_fn(|j| p[3 + j]);
    assert_is(b, f_s, f.into(), FAMILY);
    assert_is(b, ell, shape.memory_lanes as u64, MEMORY_SHAPE);

    // The cursor: the shard's index, its window, the count past it.
    let mut cursor = b.load(Cursor(CURSOR_AT).take(CURSOR_LANES), CURSOR_LANES);
    let held = seal_lanes(b, seal::CURSOR, &base(&cursor));
    b.assert_all_eq(&held, &batch.w_s, BLOB);
    let index = cursor[f as usize];
    let one = lit.one(b);
    cursor[f as usize] = b.add(index, one);
    let window = match f {
        family::ZERO_WINDOWS => {
            let last = cursor[CURSOR_LANES - 1];
            let above = b.sub(w_s, last);
            let above = b.sub(above, one);
            b.bound(above, 32, WINDOW);
            let most = lit.get(b, Fp::from_u64((1u64 << 29 >> h) - 1));
            let room = b.sub(most, w_s);
            b.bound(room, 32, WINDOW);
            cursor[CURSOR_LANES - 1] = w_s;
            Some(w_s)
        }
        _ => {
            let w = window(b, &mut lit, f, h, index);
            let expected = w.unwrap_or_else(|| b.zero());
            b.assert_eq(w_s, expected, WINDOW);
            w
        }
    };
    batch.w_s = seal_lanes(b, seal::CURSOR, &base(&cursor));

    // The key entry, held to kt by its path: `f`'s bits turn it.
    let mut cur = Cursor(SHARD_PROOF_AT);
    let d_s = b.load(cur.take(RATE), RATE);
    let mut entry = vec![
        Lane::Const(Fp::from_u64(f.into())),
        Lane::Const(Fp::from_u64(1u64 << h)),
        Lane::Const(Fp::from_u64(shape.memory_lanes as u64)),
    ];
    entry.extend(base(&d_s));
    let mut node = seal_lanes(b, seal::KEY, &entry);
    for depth in 0..KEY_DEPTH {
        let sibling = b.load(cur.take(RATE), RATE);
        let pair: Vec<B::V> = match (f >> depth) & 1 {
            0 => node.iter().chain(&sibling).copied().collect(),
            _ => sibling.iter().chain(&node).copied().collect(),
        };
        node = seal_lanes(b, seal::KEY, &base(&pair));
    }
    b.assert_all_eq(&node, &batch.kt, KEY);

    let seeded = b.load_ext(cur.take(2), 1)[0];

    // S1, S2 and step 4, step 5.
    let mut sp = b.fresh();
    b.begin(&mut sp, tags::SHARD_SEED, Lane::Const(Fp::from_u64(4)));
    b.absorb(
        &mut sp,
        &[
            Lane::Ext(batch.glob[5]),
            Lane::Const(Fp::from_u64(f.into())),
            Lane::Base(index),
        ],
    );
    let ts = b.append_load(&mut sp, tags::SHARD_TS_WINDOW, cur.take(2), 2);
    time_window(b, &mut lit, ts[0], ts[1]);
    b.assert_eq(seeded, batch.glob[5], SEED);

    // S2a, and the commitment's digest d_W from the same lanes.
    let n = shape.witness_lanes;
    let w = b.append_load(&mut sp, tags::WITNESS_COMMITMENT, cur.take(n), n);
    let mut dsp = b.fresh();
    b.append_scalars(&mut dsp, tags::WITNESS_COMMITMENT, &w);
    let d_w = b.digest(dsp);

    // S3, the slots, the GKR pass (step 7).
    let g = b.challenge(&mut sp, tags::LOOKUP_CHALLENGE);
    let beta = b.challenge(&mut sp, tags::LOOKUP_CHALLENGE);
    let ch = challenges(b, &mut lit, c, &batch.glob, window, g, beta);
    let pass = gkr(b, &mut lit, artifact, &ch, &mut sp, &mut cur);

    // S5, which `SHARD_END` absorbs as the batch's O2.
    let digest = b.digest(sp);

    // Step 9.
    for (j, spec) in c.channels.iter().enumerate() {
        let class = VerifyError::Lookup {
            channel: spec.channel,
        };
        b.assert_zero(pass.outputs[2 + 2 * j], class);
        b.inv(pass.outputs[3 + 2 * j], class);
    }

    // The products (10a at closing).
    let roots = [pass.outputs[READ_ROOT], pass.outputs[WRITE_ROOT]];
    let zero = b.zero();
    batch.products = [
        b.mul(batch.products[0], roots[0]),
        b.mul(batch.products[1], roots[1]),
    ];

    // The claim chain's link, the shard's kind in it.
    let mut link = base(&batch.claims);
    link.push(Lane::Base(batch.s));
    link.extend(Kind::of(artifact).lanes().map(Lane::Const));
    link.extend(base(&d_m));
    link.extend(base(&d_w));
    link.extend(base(&d_s));
    link.extend(ext(&pass.point));
    link.extend(ext(&pass.values));
    batch.claims = seal_lanes(b, seal::LINK, &link);

    // Its kind's part of the layout's totals (§5.1 item 1): a kind no root
    // level covers has no opening, which the plan refuses before any call.
    if let Some(ka) = KindAt::of(&Kind::of(artifact)) {
        let (_, next) = Running::of_lanes(&batch.totals).place(b, &ka, generic::OFFSET);
        batch.totals = next.lanes();
    }

    // A public window's walk, begun: its seal pending after `SHARD_END`.
    let walk = public(f).map(|(string, slot, _)| {
        assert_eq!(
            pass.point.len(),
            PUBLIC_VARS,
            "a public window is PUBLIC_WINDOW_HEIGHT rows"
        );
        let v = if artifact.committed().get(slot) == Some(&PolyAddress::Memory(slot as u32)) {
            pass.values[slot]
        } else {
            let one = lit.one(b);
            b.assert_zero(one, NO_VALUE);
            zero
        };
        let len = b.load(cur.take(1), 1)[0];
        let tag = match string {
            INPUT_STRING => tags::PUBLIC_INPUT_STREAM,
            _ => tags::PUBLIC_OUTPUT_STREAM,
        };
        let mut ssp = b.fresh();
        b.begin(&mut ssp, tag, Lane::Base(len));
        let sponge = park(b, ssp);
        let one = lit.one(b);
        let mut e0 = one;
        for &uj in &pass.point {
            let t = b.sub(one, uj);
            e0 = b.mul(e0, t);
        }
        let sum = b.mul(len, e0);
        let p = Pending {
            string: lit.get(b, Fp::from_u64(string)),
            u: core::array::from_fn(|j| pass.point[j]),
            v,
            sum,
            next: one,
            sponge,
        };
        p.lanes()
    });
    let walk_seal = match &walk {
        Some(lanes) => seal_lanes(b, seal::BATCH, lanes),
        None => [zero; RATE],
    };

    // SHARD_END's pending state: the digest, then the walk's seal.
    let mut end = digest.to_vec();
    end.extend_from_slice(&walk_seal);
    batch.pending = b.seal(tags::NODE_SEAL, seal::BATCH, &end);
    batch.stage = lit.get(b, Fp::from_u64(stage::SHARD_END));
    let next = b.add(batch.s, one);
    batch.s = next;
    let mut left = finish(b, ledger, record, anchor, &batch, Some(base(&end)));
    left.cursor = Some(cursor);
    Shard {
        left,
        digest,
        point: pass.point,
        values: pass.values,
        roots,
        d_w,
        walk,
    }
}

/// `SHARD_END(at)`: the last `SHARD`'s O2, the batch sponge at `at`, one
/// program of each position (§4.3 item 2, §6.4 item 1).
///
/// In the stage `SHARD_END`, its pending state held to `B.pending`: the
/// digest is absorbed as `SHARD_DIGEST` in the batch transcript resumed at
/// `at`, which the blob must hold, and the walk's seal becomes `B.pending`,
/// the stage `SHARDS` again.
pub fn shard_end<B: Builder>(b: &mut B, ledger: &Ledger, at: u8) -> Left<B::V> {
    let (record, anchor, mut batch) = resume_batch(b, ledger, stage::SHARD_END);
    let end = b.load(Cursor(PENDING_AT).take(END_LANES), END_LANES);
    let held = b.seal(tags::NODE_SEAL, seal::BATCH, &end);
    b.assert_all_eq(&held, &batch.pending, BLOB);
    let mut bsp = resume(b, &batch.sponge, at);
    b.append_scalars(&mut bsp, tags::SHARD_DIGEST, &end[..RATE]);
    batch.sponge = park(b, bsp);
    batch.pending = core::array::from_fn(|j| end[RATE + j]);
    batch.stage = b.base(stage::SHARDS);
    finish(b, ledger, record, anchor, &batch, None)
}

// -- WORDS -------------------------------------------------------------------------------------

/// The words a last piece of `r` lanes covers, `r < 8`: `⌈7r/4⌉`.
pub fn last_words(r: usize) -> usize {
    assert!(r < 8, "a last piece is below 8 lanes");
    7 * (r / 4) + [0, 2, 4, 6][r % 4]
}

/// The words `n` lanes cover: `7n/4` for a bulk piece, a multiple of 8.
pub fn piece_words(n: usize, last: bool) -> usize {
    if last {
        last_words(n)
    } else {
        assert!(
            n >= 8 && n.is_power_of_two() && n <= 256,
            "a bulk piece is 8·2^j lanes, at most 256"
        );
        7 * n / 4
    }
}

/// `2^bits` as a literal.
fn pow2<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, bits: u32) -> B::V {
    lit.get(b, Fp::from_u64(1 << bits))
}

/// The string's 7-byte lanes of `ws`, a run of the window's payload words
/// from a 28-byte boundary: 7 words make 4 lanes, and a last run of 2, 4 or 6
/// words makes 1, 2 or 3, the bytes past it 0. Each word is held below
/// `2^32` and each part of one split across two lanes to its bytes, so the
/// lanes are the words' one packing.
pub(crate) fn pack<B: Builder>(
    b: &mut B,
    lit: &mut Literals<B::V>,
    ws: &[B::V],
    class: Class,
) -> Vec<B::V> {
    let mut out = Vec::new();
    for g in ws.chunks(7) {
        let len = g.len();
        assert!(
            matches!(len, 2 | 4 | 6 | 7),
            "a run is whole groups and one last part"
        );
        // w1, w3, w5, w7 whole in a lane; w2 split at 24, w4 at 16, w6 at 8.
        for j in (0..len).step_by(2) {
            b.range(g[j], 32, class);
        }
        let k32 = pow2(b, lit, 32);
        let (x2, y2) = if len == 2 {
            (b.range(g[1], 24, class), b.zero())
        } else {
            let y2 = b.split(g[1], 24, class);
            b.bound(y2, 8, class);
            (b.low(g[1], y2, 24), y2)
        };
        out.push(b.muladd(x2, k32, g[0]));
        if len == 2 {
            continue;
        }
        let k8 = pow2(b, lit, 8);
        let k40 = pow2(b, lit, 40);
        let (x4, y4) = if len == 4 {
            (b.range(g[3], 16, class), b.zero())
        } else {
            let y4 = b.split(g[3], 16, class);
            b.range(y4, 16, class);
            (b.low(g[3], y4, 16), y4)
        };
        let c1 = b.muladd(g[2], k8, y2);
        out.push(b.muladd(x4, k40, c1));
        if len == 4 {
            continue;
        }
        let k16 = pow2(b, lit, 16);
        let k48 = pow2(b, lit, 48);
        let (x6, y6) = if len == 6 {
            (b.bound(g[5], 8, class), b.zero())
        } else {
            b.range(g[5], 32, class);
            let t = b.mul(g[5], k8);
            let y6 = b.split(t, 16, class);
            b.range(y6, 24, class);
            let m8 = lit.get(b, -Fp::from_u64(1 << 8));
            (b.muladd(y6, m8, g[5]), y6)
        };
        let c2 = b.muladd(g[4], k16, y4);
        out.push(b.muladd(x6, k48, c2));
        if len == 6 {
            continue;
        }
        let k24 = pow2(b, lit, 24);
        out.push(b.muladd(g[6], k24, y6));
    }
    out
}

/// The `eq` table over `us`, entry `t` the product over `j` of `u_j` where
/// bit `j` of `t` is 1 and `1 − u_j` where it is 0.
fn eq_table<B: Builder>(b: &mut B, lit: &mut Literals<B::V>, us: &[B::V]) -> Vec<B::V> {
    let one = lit.one(b);
    let mut table = vec![one];
    for &u in us {
        let c = b.sub(one, u);
        let mut next = Vec::with_capacity(2 * table.len());
        for &e in &table {
            next.push(b.mul(e, c));
        }
        for &e in &table {
            next.push(b.mul(e, u));
        }
        table = next;
    }
    table
}

/// `WORDS(string, n, last)`: a piece of a public window's walk (§4.3 item
/// 2), `n` of the string's 7-byte lanes from the window's words in the data.
///
/// The words are packed into the lanes `append_bytes` absorbs and absorbed
/// into the string's sponge, and each word `w_i` adds `w_i·eq(u, i)` to the
/// sum, its weight `E_hi[i >> 6]·E_lo[i & 63]`. The last piece takes the
/// string's digest, holds the sum to the claim `v` (step 10c), and records
/// the digest as the batch's string; any other leaves the walk pending.
pub fn words<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    string: u64,
    n: usize,
    last: bool,
) -> Left<B::V> {
    let class = match string {
        INPUT_STRING => INPUT,
        OUTPUT_STRING => OUTPUT,
        _ => panic!("a public window's string is its input or its output"),
    };
    let count = piece_words(n, last);
    let mut lit = Literals::new();

    let (record, anchor, mut batch) = resume_batch(b, ledger, stage::SHARDS);
    let p = Pending::load(b, PENDING_AT);
    let sealed = seal_lanes(b, seal::BATCH, &p.lanes());
    b.assert_all_eq(&sealed, &batch.pending, BLOB);
    assert_is(b, p.string, string, ORDER);
    let mut sp = resume(b, &p.sponge, STRING_AT);

    // The weights' two tables, then each word's.
    let half = PUBLIC_VARS / 2;
    let lo = eq_table(b, &mut lit, &p.u[..half]);
    let hi = eq_table(b, &mut lit, &p.u[half..]);
    let lo = b.block(&lo);
    let hi = b.block(&hi);
    let ws = b.load(Cursor(WORDS_DATA_AT).take(count), count);
    let scale = pow2(b, &mut lit, 10);
    let down = lit.get(b, -Fp::from_u64(64));
    let mut sum = p.sum;
    for (t, &w) in ws.iter().enumerate() {
        let i = match t {
            0 => p.next,
            _ => {
                let t = lit.get(b, Fp::from_u64(t as u64));
                b.add(p.next, t)
            }
        };
        let scaled = b.mul(i, scale);
        let high = b.split(scaled, 16, class);
        let low = b.muladd(high, down, i);
        let e_hi = b.read(&hi, high, class);
        let e_lo = b.read(&lo, low, class);
        let e = b.mul(e_hi, e_lo);
        sum = b.muladd(w, e, sum);
    }

    // The lanes, absorbed.
    let lanes = pack(b, &mut lit, &ws, class);
    assert_eq!(lanes.len(), n, "a piece's words pack into its lanes");
    b.absorb(&mut sp, &base(&lanes));

    let pending = if last {
        let digest = b.digest(sp);
        b.assert_eq(sum, p.v, class);
        let one = lit.one(b);
        let mut seen = [one; 1 + RATE];
        seen[1..].copy_from_slice(&digest);
        batch.strings[string as usize] = seen;
        let z = b.zero();
        batch.pending = [z; RATE];
        None
    } else {
        let more = lit.get(b, Fp::from_u64(count as u64));
        let next = b.add(p.next, more);
        let sponge = park(b, sp);
        let q = Pending {
            next,
            sum,
            sponge,
            ..p
        };
        let lanes = q.lanes();
        batch.pending = seal_lanes(b, seal::BATCH, &lanes);
        Some(lanes)
    };
    finish(b, ledger, record, anchor, &batch, pending)
}
