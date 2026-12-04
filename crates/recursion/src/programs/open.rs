//! `OPEN(k, kind)`, `docs/spec/recursion.md` §4.2: what closing holds a
//! block context's merged segment to (`docs/spec/proof.md` §10.3), computed
//! from the statement's header and its key alone — never a position's
//! messages or a string, which enter as the digests the segment carries:
//!
//! ```text
//! HEADER(k, kind, m)   steps 0–3 the header decides; identity messages 1–3; G1–G3;
//!                      the header chain over each family's (f, h, count); the segment's
//!                      strings' digests and g_b copied into the walk
//! IDENTITY(f, h)*      one a config family: message 4, d_S, the key chain, the circuit chain
//! ADMIT(kind, m)       message 5 from the circuit chain; identity; admitted or not
//! KEY                  the key's 64 slots: kt, their root; w_n, the final cursor's seal
//! GLOBAL               io from the strings' digests; G5, G6: g_0
//! BOUNDARY(g)          G7 from the segment's g_b, G8–G9: glob, handed on
//! OPEN_END(k)          10b's ranges; factors; the statement's values into ctx_k
//! ```
//!
//! While the step runs, `R.batch` seals its **walk blob** ([`walk`]): the
//! stage, which orders the programs, the seal of the **work blob**
//! ([`lanes`]: the counters, the chains, the values already known), the
//! hand-off `BOUNDARY` seals, the identity's and the global sponges carried
//! between calls, and what `HEADER` copied of the context. Only `HEADER(k)`
//! and `OPEN_END(k)` read `ctx_k`: every other program asserts the phase
//! `OPEN_0` or `OPEN_1`, one walk for both contexts. `BOUNDARY`, which
//! absorbs where the statement's positions left the global sponge, reads and
//! writes the walk blob alone; every other is a **body**, which reads the
//! work blob beside the walk blob and reseals it.
//!
//! A child node's block (`NODE`, into `ctx0` only) runs the same steps but
//! two: `HEADER(0, NODE, m)` reads the child's layer for G1, which a base
//! block has 0, and `ADMIT(NODE, m)` finds the identity in the admitted
//! list rather than outside it. Its input and journal are `TAKE`'s
//! (`node::take`).

pub mod run;

use constants::memory::HALT_PC;
use constants::recursion::{phase, seal, FAM_MAX};
use constants::transcript_tags as tags;
use constants::{address_space, family, guest_memory, PROTOCOL_VERSION};
use field::{Fp, Fp2};
use transcript::{Digest as LaneDigest, RATE, WIDTH};
use verifier_core::node::closing;
use verifier_core::{
    committed_groups, opening_shape, FamilyCircuit, VerifyError, KEY_DEPTH, KEY_SLOTS,
    MAX_STATEMENT_ROWS,
};

use super::frame::{
    assert_is, enter, held, leave, link, seal_frame, seal_lanes, zeros, Context, Cursor, Digest,
    Record, BASE, BLOB, NODE, NODE_FAM, NODE_LANES, ORDER,
};
use crate::builder::{At, Builder, Class, Lane, Ledger, Saved, LANE_BYTES};

// -- classes ----------------------------------------------------------------

/// Step 0. The node's class names no status: an assertion's class is a
/// constant of the program, and the status is the advice's.
const NONZERO_EXIT: Class = VerifyError::NonzeroExit { status: u32::MAX };
const ASCENDING: Class = VerifyError::Statement("the config's families are not ascending");
const WINDOW_FAMILIES: Class =
    VerifyError::Statement("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS are in every VmConfig");
const WINDOW_HEIGHT: Class =
    VerifyError::Statement("the window families' heights are not the window height");
const PUBLIC_HEIGHT: Class =
    VerifyError::Statement("a public window family is not at the public window height");
const RAM_ZERO: Class =
    VerifyError::Statement("the window height does not cover the public windows");
const INIT_COUNT: Class = VerifyError::Statement("INIT_TEARDOWN proves exactly one shard");
const INPUT_COUNT: Class = VerifyError::Statement("PUBLIC_INPUT proves exactly one shard");
const OUTPUT_COUNT: Class = VerifyError::Statement("PUBLIC_OUTPUT proves exactly one shard");
const ADVICE_FIT: Class =
    VerifyError::Statement("the advice windows do not fit below the top of the address space");
const COUNT: Class = VerifyError::Statement("a shard count is not a u32");
const TOTAL: Class = VerifyError::Statement("the counts' total is not below 2^32");
const ROWS: Class = VerifyError::Statement("the statement has more than 2^32 rows");
const ADMITTED: Class = VerifyError::Statement("the identity is an admitted one");
const WALK: Class = VerifyError::Statement("the key's entries are not its config's families");
const TIMESTAMP: Class = VerifyError::MemoryArgument("a boundary timestamp is not below 2^38");
const EXIT_LOW: Class = VerifyError::MemoryArgument("x10's final low word is not the exit status");

/// `ADMIT(NODE, m)`: the child's identity is not one the node admits.
pub const NOT_ADMITTED: Class = VerifyError::Statement("a child's identity is not an admitted one");

/// The walk blob's stage, its first lane.
pub mod stage {
    /// From `HEADER`: `IDENTITY`, then `ADMIT`.
    pub const IDENTITY: u64 = 1;
    /// From `ADMIT`: `KEY`.
    pub const KEY: u64 = 2;
    /// From `KEY`: `GLOBAL`.
    pub const GLOBAL: u64 = 3;
    /// From `GLOBAL`: `BOUNDARY`.
    pub const BOUNDARY: u64 = 4;
    /// From `BOUNDARY`: `OPEN_END`.
    pub const BOUNDED: u64 = 5;
}

/// The walk blob's lanes (`docs/spec/recursion.md` §4.2): the stage; the
/// work blob's seal; the hand-off's seal; the identity's and the global
/// sponges carried, each its position then its 16 lanes; the segment's
/// strings, each a flag and its digest; and the segment's `g_b`, its
/// position then its 16 lanes.
pub mod walk {
    use transcript::{RATE, WIDTH};
    pub const STAGE: usize = 0;
    pub const WORK: usize = 1;
    pub const HAND: usize = WORK + RATE;
    pub const SP_A: usize = HAND + RATE;
    pub const SP_G: usize = SP_A + 1 + WIDTH;
    pub const STRINGS: usize = SP_G + 1 + WIDTH;
    pub const G_B: usize = STRINGS + 2 * (1 + RATE);
    pub const COUNT: usize = G_B + 1 + WIDTH;
}

/// The work blob's lanes: the context's kind and layer, the entry pc, the
/// positions `n`; the header chain, produced by `HEADER` and consumed by
/// `IDENTITY`; the key chain `IDENTITY` produces and `KEY` consumes; the
/// circuit chain; and the values the steps find: `identity`, `kt`, `w_n`,
/// `io` and `g_0`.
pub mod lanes {
    use transcript::{RATE, WIDTH};
    pub const KIND: usize = 0;
    pub const LAYER: usize = 1;
    pub const ENTRY: usize = 2;
    pub const N: usize = 3;
    pub const HEAD_P: usize = 4;
    pub const HEAD_C: usize = HEAD_P + RATE;
    pub const KEYS_P: usize = HEAD_C + RATE;
    pub const CIRC: usize = KEYS_P + RATE;
    pub const IDENTITY: usize = CIRC + RATE;
    pub const KT: usize = IDENTITY + RATE;
    pub const W_N: usize = KT + RATE;
    pub const IO: usize = W_N + RATE;
    pub const G0: usize = IO + RATE;
    pub const COUNT: usize = G0 + 1 + WIDTH;
}
use lanes as w;

/// The walk blob's lanes.
pub const WALK_LANES: usize = walk::COUNT;
/// The work blob's lanes.
pub const WORK_LANES: usize = w::COUNT;
/// The boundary's scalars, `boundary_scalars`'.
pub const BOUNDARY_LANES: usize = 95;
/// The hand-off `BOUNDARY` seals: the boundary's scalars, then `glob`'s six
/// values, two lanes each.
pub const HAND_LANES: usize = BOUNDARY_LANES + 12;
/// A key slot's advice: its flag, then `(h, ℓ_M, d_S)` and its count.
pub const SLOT_LANES: usize = 3 + RATE + 1;
/// `KEY`'s data past the blobs: the 64 slots, then `z_n`.
pub const KEY_LANES: usize = KEY_SLOTS * SLOT_LANES + 1;

/// Where the walk blob lies past `R`, and the work blob and the hand-off past
/// it.
const WALK_AT: u32 = LANE_BYTES * Record::<()>::LANES as u32;
const PAST_WALK: u32 = WALK_AT + LANE_BYTES * WALK_LANES as u32;
const PAST_WORK: u32 = PAST_WALK + LANE_BYTES * WORK_LANES as u32;

/// A blob as values, read and written by lane index.
#[derive(Clone, Debug)]
pub struct Lanes<V>(pub Vec<V>);

impl<V: Copy> Lanes<V> {
    fn get(&self, at: usize) -> V {
        self.0[at]
    }

    fn set(&mut self, at: usize, v: V) {
        self.0[at] = v;
    }

    fn digest(&self, at: usize) -> Digest<V> {
        core::array::from_fn(|j| self.0[at + j])
    }

    fn set_digest(&mut self, at: usize, d: &Digest<V>) {
        for (j, &x) in d.iter().enumerate() {
            self.0[at + j] = x;
        }
    }
}

/// A carried sponge's position in the walk blob `walk`, a native run's
/// lanes: what the plan names a walk program's variant by.
pub fn position(walk: &[Fp], slot: usize) -> u8 {
    u8::try_from(walk[slot].to_u64()).expect("a sponge position is below 9")
}

/// What a class's table holds of a family's circuit at a height
/// (`docs/spec/recursion.md` §6.4): the lanes of its setup and memory
/// commitments, whose shapes are the circuit's, and its circuit digest,
/// `verifier_core::circuit_digest`. `IDENTITY(f, h)` and `POSITION(f, h)` take
/// it as constants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub family: u32,
    pub height: u32,
    pub setup_lanes: usize,
    pub memory_lanes: usize,
    pub digest: LaneDigest,
}

impl Circuit {
    /// The table's entry for `circuit`, whose trace height is its artifact's.
    pub fn of(circuit: &FamilyCircuit) -> Circuit {
        let artifact = &circuit.artifact;
        let shape = opening_shape(artifact);
        let [memory, _, setup] = committed_groups(artifact);
        let lanes = |columns: usize| match columns {
            0 => 0,
            c => {
                let (slices, len) = shape.commitment_shape(c);
                slices * len
            }
        };
        Circuit {
            family: circuit.family,
            height: 1 << artifact.trace_vars,
            setup_lanes: lanes(setup),
            memory_lanes: lanes(memory),
            digest: verifier_core::circuit_digest(circuit),
        }
    }
}

/// The program's place in the ledger: its addresses and the context `k` it
/// opens. Only `HEADER` and `OPEN_END` read `k`; every other program takes
/// the ledger alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub ledger: Ledger,
    pub ctx: usize,
}

impl Frame {
    fn opening(&self) -> u64 {
        assert!(self.ctx < 2, "a node has two block contexts");
        phase::OPEN_0 + self.ctx as u64
    }
}

/// What an `OPEN` program leaves: `R′`; the walk blob `R′.batch` seals,
/// empty once `OPEN_END` cleared it; the work blob, where the program
/// rewrote it; the hand-off `BOUNDARY` sealed in the walk blob, whose lanes
/// ride beside it; and the context `OPEN_END` sealed into `ctx_k`. The plan
/// lays them out for the next call; the native run reads them here.
#[derive(Clone, Debug)]
pub struct Left<V> {
    pub record: Record<V>,
    pub walk: Vec<Lane<V>>,
    pub work: Option<Vec<Lane<V>>>,
    pub hand: Option<Vec<Lane<V>>>,
    pub context: Option<Vec<Lane<V>>>,
}

// -- the shared prologue and epilogue -------------------------------------------

/// A call of `OPEN` past `HEADER`: `R`, the anchor, the walk blob and, for a
/// body, the work blob.
struct Call<V> {
    record: Record<V>,
    anchor: V,
    walk: Lanes<V>,
    work: Option<Lanes<V>>,
}

impl<V> Call<V> {
    /// A body's two blobs.
    fn parts(&mut self) -> (&mut Lanes<V>, &mut Lanes<V>) {
        let work = self.work.as_mut().expect("a body reads the work blob");
        (&mut self.walk, work)
    }
}

/// Holds `R.phase` an `OPEN` phase, `OPEN_0` or `OPEN_1`: the walk names no
/// context (`docs/spec/recursion.md` §4.2).
fn opening<B: Builder>(b: &mut B, phase: B::V) {
    let (p0, p1) = (b.base(phase::OPEN_0), b.base(phase::OPEN_1));
    let d0 = b.sub(phase, p0);
    let d1 = b.sub(phase, p1);
    let z = b.mul(d0, d1);
    b.assert_zero(z, ORDER);
}

/// Enters the ledger in an `OPEN` phase and reads the walk blob `R.batch`
/// seals, at stage `stage`.
fn resume_walk<B: Builder>(b: &mut B, ledger: &Ledger, stage: u64) -> Call<B::V> {
    let e = enter(b, ledger);
    opening(b, e.record.phase);
    let walk = Lanes(held(b, WALK_AT, WALK_LANES, seal::CONTEXT, &e.record.batch));
    assert_is(b, walk.get(walk::STAGE), stage, ORDER);
    Call {
        record: e.record,
        anchor: e.anchor,
        walk,
        work: None,
    }
}

/// [`resume_walk`], then the work blob the walk blob seals: a body's entry.
fn resume_body<B: Builder>(b: &mut B, ledger: &Ledger, stage: u64) -> Call<B::V> {
    let mut call = resume_walk(b, ledger, stage);
    let sealed = call.walk.digest(walk::WORK);
    let work = held(b, PAST_WALK, WORK_LANES, seal::CONTEXT, &sealed);
    call.work = Some(Lanes(work));
    call
}

/// Seals the work blob, where the call holds one, into the walk blob, the
/// walk blob into `R.batch`, and leaves the ledger.
fn finish<B: Builder>(b: &mut B, ledger: &Ledger, call: Call<B::V>) -> Left<B::V> {
    let Call {
        mut record,
        anchor,
        mut walk,
        work,
    } = call;
    let work = work.map(|work| {
        let sealed = b.seal(tags::NODE_SEAL, seal::CONTEXT, &work.0);
        walk.set_digest(walk::WORK, &sealed);
        base_lanes(&work.0)
    });
    record.batch = b.seal(tags::NODE_SEAL, seal::CONTEXT, &walk.0);
    leave(b, ledger, &record, anchor);
    Left {
        record,
        walk: base_lanes(&walk.0),
        work,
        hand: None,
        context: None,
    }
}

fn set_stage<B: Builder>(b: &mut B, walk: &mut Lanes<B::V>, s: u64) {
    let v = b.base(s);
    walk.set(walk::STAGE, v);
}

/// The sponge carried at `slot`, resumed at `absorbed`, which its blob holds.
fn resume<B: Builder>(b: &mut B, walk: &Lanes<B::V>, slot: usize, absorbed: u8) -> B::Sponge {
    assert_is(b, walk.get(slot), absorbed.into(), ORDER);
    let lanes: [B::V; WIDTH] = core::array::from_fn(|j| walk.get(slot + 1 + j));
    b.restore(&Saved {
        lanes,
        absorbed,
        squeezed: RATE as u8,
    })
}

/// `sp`'s state as a segment carries one: its position, then its 16 lanes.
fn state<B: Builder>(b: &mut B, sp: B::Sponge) -> [B::V; 1 + WIDTH] {
    let saved = b.save(sp);
    assert_eq!(
        saved.squeezed, RATE as u8,
        "a carried sponge is between absorbs"
    );
    let p = b.base(saved.absorbed.into());
    core::array::from_fn(|j| if j == 0 { p } else { saved.lanes[j - 1] })
}

/// Carries `sp` at `slot`: its position, then its lanes.
fn park<B: Builder>(b: &mut B, walk: &mut Lanes<B::V>, slot: usize, sp: B::Sponge) {
    for (j, x) in state(b, sp).into_iter().enumerate() {
        walk.set(slot + j, x);
    }
}

/// Clears the sponge slot `slot`: its sponge has ended.
fn clear<B: Builder>(b: &mut B, walk: &mut Lanes<B::V>, slot: usize) {
    let z = b.zero();
    for j in 0..=WIDTH {
        walk.set(slot + j, z);
    }
}

fn base_lanes<V: Copy>(xs: &[V]) -> Vec<Lane<V>> {
    xs.iter().map(|&x| Lane::Base(x)).collect()
}

/// `x − 1`, held at least 1 (and below `2^32 + 1`).
fn decrement<B: Builder>(b: &mut B, x: B::V, class: Class) -> B::V {
    let one = b.one();
    let y = b.sub(x, one);
    b.bound(y, 32, class)
}

/// The context `ctx_k` at `dp + at`, held to `R.ctx_k`.
fn context_held<B: Builder>(b: &mut B, record: &Record<B::V>, k: usize, at: u32) -> Context<B::V> {
    let ctx = Context::load(b, at);
    let sealed = seal_lanes(b, seal::CONTEXT, &ctx.lanes());
    b.assert_all_eq(&sealed, &record.ctx[k], BLOB);
    ctx
}

// -- HEADER ---------------------------------------------------------------------

/// `HEADER(k, kind, m)` over `m` config families. Its data: `ctx_k`'s
/// lanes, then
///
/// ```text
/// exit_status, j0 (INIT_TEARDOWN's index in the config), f[m], h[m],
/// bytecode_size_words, entry_pc, count[m], and a NODE's layer
/// ```
///
/// In phase `IDLE`, `R.batch` 0, `ctx_k` holding a merged segment of
/// `kind`, not opened. Steps 0 and 2 the header decides, the counts' total
/// and the statement's rows (§4.2 item 1); identity messages 1–3; G1–G3; the
/// header chain over each `(f, h, count)`; the segment's strings' digests
/// and `g_b` copied into the walk. It enters `OPEN_k`, the walk blob in
/// `R.batch`. A `NODE`'s layer, which G1 absorbs where a base block has 0,
/// is the context's; `TAKE` holds it to the child's input.
pub fn header<B: Builder>(b: &mut B, fr: &Frame, kind: u64, m: usize) -> Left<B::V> {
    assert!(
        (kind == BASE && fr.ctx == 1) || (kind == NODE && fr.ctx == 0),
        "a base block opens into ctx1, a child's into ctx0"
    );
    let e = enter(b, &fr.ledger);
    assert_is(b, e.record.phase, phase::IDLE, ORDER);
    for &x in &e.record.batch {
        b.assert_zero(x, ORDER);
    }
    let ctx = context_held(b, &e.record, fr.ctx, WALK_AT);
    assert_is(b, ctx.kind, kind, ORDER);
    b.assert_zero(ctx.opened, ORDER);
    let mut cur = Cursor(WALK_AT + LANE_BYTES * Context::<()>::LANES as u32);
    // Step 0, before anything the statement says is checked.
    let exit = b.load(cur.take(1), 1)[0];
    b.assert_zero(exit, NONZERO_EXIT);
    let j0 = b.hint(cur.take(1), 1)[0];
    let fs = b.load(cur.take(m), m);
    let hs = b.load(cur.take(m), m);
    let bcs = b.load(cur.take(1), 1)[0];
    let entry = b.load(cur.take(1), 1)[0];
    let cs = b.load(cur.take(m), m);
    let layer = match kind {
        BASE => b.zero(),
        _ => b.load(cur.take(1), 1)[0],
    };

    // The config's families ascending, so that statement order is one.
    b.bound(fs[0], 16, ASCENDING);
    for j in 1..m {
        let d = b.sub(fs[j], fs[j - 1]);
        decrement(b, d, ASCENDING);
    }

    // Step 2: the window families at j0 … j0 + 4, at their heights.
    let (bf, bh, bc) = (b.block(&fs), b.block(&hs), b.block(&cs));
    let at = |b: &mut B, t: u64| {
        let k = b.base(t);
        b.add(j0, k)
    };
    for t in 0..5 {
        let i = at(b, t);
        let f = b.read(&bf, i, WINDOW_FAMILIES);
        assert_is(b, f, u64::from(family::INIT_TEARDOWN) + t, WINDOW_FAMILIES);
    }
    let hw = b.read(&bh, j0, WINDOW_HEIGHT);
    b.bound(hw, 23, WINDOW_HEIGHT);
    for t in [1, 4] {
        let i = at(b, t);
        let h = b.read(&bh, i, WINDOW_HEIGHT);
        b.assert_eq(h, hw, WINDOW_HEIGHT);
    }
    for t in [2, 3] {
        let i = at(b, t);
        let h = b.read(&bh, i, PUBLIC_HEIGHT);
        assert_is(b, h, family::PUBLIC_WINDOW_HEIGHT.into(), PUBLIC_HEIGHT);
    }
    // 4·h covers both public windows: 4·h − their end is not negative.
    let public_end = u64::from(guest_memory::PUBLIC_OUTPUT_ORIGIN)
        + u64::from(guest_memory::PUBLIC_WINDOW_BYTES);
    let four = b.base(4);
    let end = b.base(public_end);
    let span = b.mul(four, hw);
    let room = b.sub(span, end);
    b.bound(room, 25, RAM_ZERO);

    // The counts: u32s, their total below 2^32, the window families'.
    let mut n = b.zero();
    for &c in &cs {
        b.bound(c, 32, COUNT);
        n = b.add(n, c);
    }
    b.bound(n, 32, TOTAL);
    // The statement's rows, Σ count·h, at most 2^32 (proof.md §1.1). Each h
    // is the one IDENTITY(f, h) takes from the header chain, at most 2^22,
    // so the sum is exact, below 2^60, and the cap less it is below 2^33
    // exactly where the cap holds.
    let mut rows = b.zero();
    for (&c, &h) in cs.iter().zip(&hs) {
        rows = b.muladd(c, h, rows);
    }
    let cap = b.base(MAX_STATEMENT_ROWS);
    let room = b.sub(cap, rows);
    b.bound(room, 33, ROWS);
    let c_init = b.read(&bc, j0, INIT_COUNT);
    assert_is(b, c_init, 1, INIT_COUNT);
    let i = at(b, 2);
    let c_in = b.read(&bc, i, INPUT_COUNT);
    assert_is(b, c_in, 1, INPUT_COUNT);
    let i = at(b, 3);
    let c_out = b.read(&bc, i, OUTPUT_COUNT);
    assert_is(b, c_out, 1, OUTPUT_COUNT);
    // The advice windows, 2^29/h on from ADVICE_ORIGIN = 2^31, fit below
    // 2^30/h: c·h ≤ 2^29.
    const _: () = assert!(guest_memory::ADVICE_ORIGIN == 1 << 31);
    let i = at(b, 4);
    let c_adv = b.read(&bc, i, ADVICE_FIT);
    let used = b.mul(c_adv, hw);
    let top = b.base(1 << 29);
    let fit = b.sub(top, used);
    b.bound(fit, 30, ADVICE_FIT);

    // The header chain: each family's (f, h, count), in config order.
    let mut head = zeros(b);
    for j in 0..m {
        head = link(b, seal::LIST, &head, &[fs[j], hs[j], cs[j]]);
    }

    // Identity messages 1–3 and G1–G3.
    let mut config = fs.clone();
    config.extend_from_slice(&hs);
    config.push(bcs);
    let mut id = b.fresh();
    let cv = b.base(family::CODE_VERSION.into());
    b.append_scalars(&mut id, tags::PROGRAM_IDENTITY, &[cv]);
    b.append_scalars(&mut id, tags::VM_CONFIG, &config);
    b.append_scalars(&mut id, tags::PROGRAM_ENTRY, &[entry]);
    let mut g = b.fresh();
    let version = b.base(PROTOCOL_VERSION.into());
    b.append_scalars(&mut g, tags::PROTOCOL_SUITE, &[version, layer]);
    b.append_scalars(&mut g, tags::VM_CONFIG, &config);
    b.append_scalars(&mut g, tags::SHARD_COUNTS, &cs);

    let z = b.zero();
    let mut work = Lanes(vec![z; WORK_LANES]);
    let k = b.base(kind);
    work.set(w::KIND, k);
    work.set(w::LAYER, layer);
    work.set(w::ENTRY, entry);
    work.set(w::N, n);
    work.set_digest(w::HEAD_P, &head);
    let mut walk = Lanes(vec![z; WALK_LANES]);
    set_stage(b, &mut walk, stage::IDENTITY);
    park(b, &mut walk, walk::SP_A, id);
    park(b, &mut walk, walk::SP_G, g);
    for (j, string) in ctx.seg.strings.iter().enumerate() {
        for (l, &x) in string.iter().enumerate() {
            walk.set(walk::STRINGS + j * (1 + RATE) + l, x);
        }
    }
    for (j, &x) in ctx.seg.g_b.iter().enumerate() {
        walk.set(walk::G_B + j, x);
    }

    let mut record = e.record;
    record.phase = b.base(fr.opening());
    let call = Call {
        record,
        anchor: e.anchor,
        walk,
        work: Some(work),
    };
    finish(b, &fr.ledger, call)
}

// -- IDENTITY -------------------------------------------------------------------

/// `IDENTITY(f, h)`, a body, the identity sponge at `at`. Its data: the
/// family's count, then its setup commitment's lanes.
///
/// Consumes the family's header entry `(f, h, count)`; absorbs its setup
/// commitment into the identity sponge (message 4) and takes its digest
/// `d_S`; extends the key chain with `(f, h, ℓ_M, d_S, count)`, `ℓ_M` its
/// memory commitment's lanes, and the circuit chain with its circuit
/// digest, both constants of the program.
pub fn identity<B: Builder>(b: &mut B, ledger: &Ledger, c: &Circuit, at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, stage::IDENTITY);
    let (walk, work) = call.parts();
    let mut cur = Cursor(PAST_WORK);
    let count = b.load(cur.take(1), 1)[0];
    let f = b.base(c.family.into());
    let h = b.base(c.height.into());
    let head = link(b, seal::LIST, &work.digest(w::HEAD_C), &[f, h, count]);
    work.set_digest(w::HEAD_C, &head);

    let mut id = resume(b, walk, walk::SP_A, at);
    let payload = b.append_load(
        &mut id,
        tags::SETUP_COMMITMENT,
        cur.take(c.setup_lanes),
        c.setup_lanes,
    );
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::SETUP_COMMITMENT, &payload);
    let d_s = b.digest(sp);
    let l = b.base(c.memory_lanes as u64);
    let mut entry = vec![f, h, l];
    entry.extend_from_slice(&d_s);
    entry.push(count);
    let keys = link(b, seal::LIST, &work.digest(w::KEYS_P), &entry);
    work.set_digest(w::KEYS_P, &keys);
    let digest: Vec<B::V> = c.digest.iter().map(|x| b.base(x.to_u64())).collect();
    let circ = link(b, seal::LIST, &work.digest(w::CIRC), &digest);
    work.set_digest(w::CIRC, &circ);
    park(b, walk, walk::SP_A, id);
    finish(b, ledger, call)
}

// -- ADMIT ----------------------------------------------------------------------

/// Where the identity sponge stands at `ADMIT` of a config of `m` families
/// (`docs/spec/recursion.md` §6.4): `HEADER(m)` absorbs `2m + 9` lanes and
/// each `IDENTITY` its setup commitment's `2 + lanes`, a multiple of
/// [`RATE`] wherever [`setup_aligned`] holds, so `4m + 9` lanes past a
/// multiple of [`RATE`], at its absorb position, 1 to [`RATE`].
pub fn admit_position(m: usize) -> u8 {
    ((4 * m + 8) % RATE + 1) as u8
}

/// Whether `circuit`'s setup commitment is a multiple of [`RATE`] lanes, so
/// its `IDENTITY` moves the identity sponge by 2 and [`admit_position`]
/// holds for every config it is in. Every registered circuit's is.
pub fn setup_aligned(circuit: &Circuit) -> bool {
    circuit.setup_lanes.is_multiple_of(RATE)
}

/// `ADMIT(kind, m)`, a body, the identity sponge at `at`. Its data: the node
/// blob, then the admitted list (`count` and 16 identities), a lane index a
/// slot (`BASE`) or the slot it is at (`NODE`), and the `m` circuit
/// digests.
///
/// Every header entry consumed (the header chain's two ends equal). It
/// absorbs the circuit digests as message 5, held to the circuit chain the
/// `IDENTITY` calls extended with their constants, and takes `identity =
/// digest()`; holds the admitted list to the node blob's `fam`; and asserts
/// `identity` none of its 16 slots (`BASE`: at the lane the advice names a
/// slot, the difference has an inverse) or the slot the advice names, below
/// `count` (`NODE`, [`NOT_ADMITTED`]).
pub fn admit<B: Builder>(b: &mut B, ledger: &Ledger, kind: u64, m: usize, at: u8) -> Left<B::V> {
    assert!(kind == BASE || kind == NODE, "a context is BASE or NODE");
    let mut call = resume_body(b, ledger, stage::IDENTITY);
    let sealed = call.record.node;
    let mut cur = Cursor(PAST_WORK);
    let node = held(b, cur.offset(), NODE_LANES, seal::NODE, &sealed);
    cur.take(NODE_LANES);
    let fam = &node[NODE_FAM..NODE_FAM + RATE];
    let list = b.load(cur.take(1 + RATE * FAM_MAX), 1 + RATE * FAM_MAX);
    let nh = match kind {
        BASE => FAM_MAX,
        _ => 1,
    };
    let hints = b.hint(cur.take(nh), nh);
    let digests = b.load(cur.take(RATE * m), RATE * m);
    let (walk, work) = call.parts();
    assert_is(b, work.get(w::KIND), kind, ORDER);
    b.assert_all_eq(&work.digest(w::HEAD_P), &work.digest(w::HEAD_C), WALK);

    let mut id = resume(b, walk, walk::SP_A, at);
    let mut circ = zeros(b);
    for d in digests.chunks(RATE) {
        circ = link(b, seal::LIST, &circ, d);
        b.append_scalars(&mut id, tags::CIRCUIT_DIGEST, d);
    }
    b.assert_all_eq(&circ, &work.digest(w::CIRC), ORDER);
    let identity = b.digest(id);

    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::ADMITTED, &list);
    let admitted = b.digest(sp);
    b.assert_all_eq(&admitted, fam, BLOB);
    if kind == BASE {
        for (slot, &hint) in hints.iter().enumerate() {
            let diffs: Vec<B::V> = (0..RATE)
                .map(|l| b.sub(identity[l], list[1 + RATE * slot + l]))
                .collect();
            let block = b.block(&diffs);
            let d = b.read(&block, hint, ADMITTED);
            b.inv(d, ADMITTED);
        }
    } else {
        // The identity at slot `hints[0]`, below `count`.
        let index = hints[0];
        for (l, &x) in identity.iter().enumerate() {
            let column: Vec<B::V> = (0..FAM_MAX).map(|j| list[1 + RATE * j + l]).collect();
            let block = b.block(&column);
            let y = b.read(&block, index, NOT_ADMITTED);
            b.assert_eq(y, x, NOT_ADMITTED);
        }
        let one = b.one();
        let room = b.sub(list[0], index);
        let room = b.sub(room, one);
        b.bound(room, 4, NOT_ADMITTED);
    }
    work.set_digest(w::IDENTITY, &identity);
    clear(b, walk, walk::SP_A);
    set_stage(b, walk, stage::KEY);
    finish(b, ledger, call)
}

// -- KEY ------------------------------------------------------------------------

/// `KEY`, a body. Its data: the key's 64 slots, each a flag and `(h, ℓ_M,
/// d_S, count)`, then `z_n`, the last `ZERO_WINDOWS` id, which the host
/// takes from the block's closing inputs.
///
/// Each flag is 0 or 1. A slot flagged holds its family's entry at its id:
/// its leaf `seal(KEY, [f, h, ℓ_M, d_S])` and its link of the key chain,
/// `(f, h, ℓ_M, d_S, count)`; any other slot is empty, its leaf 0. The
/// entries, in slot order, are the key chain `IDENTITY` built in config
/// order ([`WALK`]), so exactly the config's families are flagged, each at
/// its id. `kt` is the slots' root, every inner node `seal(KEY, [left,
/// right])` (`verifier_core::key_root`); `w_n` the final cursor's seal, each
/// family id's count where its slot is flagged and 0 at every other, then
/// `z_n`.
pub fn key<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let mut call = resume_body(b, ledger, stage::KEY);
    let (walk, work) = call.parts();
    let mut cur = Cursor(PAST_WORK);
    let one = b.one();
    let mut leaves = Vec::with_capacity(KEY_SLOTS);
    let mut chain = zeros(b);
    let mut cursor = Vec::with_capacity(family::COUNT as usize + 1);
    for slot in 0..KEY_SLOTS {
        let xs = b.load(cur.take(SLOT_LANES), SLOT_LANES);
        let e = xs[0];
        let e1 = b.sub(e, one);
        let bit = b.mul(e, e1);
        b.assert_zero(bit, WALK);
        let mut entry = vec![b.base(slot as u64)];
        entry.extend_from_slice(&xs[1..3 + RATE]);
        let leaf = b.seal(tags::NODE_SEAL, seal::KEY, &entry);
        leaves.push(leaf.map(|x| b.mul(e, x)));
        let count = xs[3 + RATE];
        entry.push(count);
        let next = link(b, seal::LIST, &chain, &entry);
        chain = core::array::from_fn(|j| {
            let d = b.sub(next[j], chain[j]);
            b.muladd(e, d, chain[j])
        });
        if slot < family::COUNT as usize {
            cursor.push(b.mul(e, count));
        }
    }
    let z_n = b.load(cur.take(1), 1)[0];
    b.assert_all_eq(&chain, &work.digest(w::KEYS_P), WALK);
    let mut level = leaves;
    for _ in 0..KEY_DEPTH {
        level = level
            .chunks(2)
            .map(|pair| {
                let mut lanes = pair[0].to_vec();
                lanes.extend_from_slice(&pair[1]);
                b.seal(tags::NODE_SEAL, seal::KEY, &lanes)
            })
            .collect();
    }
    work.set_digest(w::KT, &level[0]);
    cursor.push(z_n);
    let w_n = b.seal(tags::NODE_SEAL, seal::CURSOR, &cursor);
    work.set_digest(w::W_N, &w_n);
    set_stage(b, walk, stage::GLOBAL);
    finish(b, ledger, call)
}

// -- GLOBAL ---------------------------------------------------------------------

/// `GLOBAL`, a body, the global sponge at `g_at`. Its data: none past the
/// blobs.
///
/// `io = io_digest_of(d_in, d_out)` from the strings' digests the segment
/// carries, a string it lacks refused (C4, [`closing::INPUT`],
/// [`closing::OUTPUT`]); then G5, `identity`, and G6, `io`: `g_0`, the
/// global sponge where position 0's messages begin. The global sponge ends
/// here; `BOUNDARY` resumes it from the segment's `g_b`.
pub fn global<B: Builder>(b: &mut B, ledger: &Ledger, g_at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, stage::GLOBAL);
    let (walk, work) = call.parts();
    let mut message = Vec::with_capacity(2 * RATE);
    for (j, class) in [closing::INPUT, closing::OUTPUT].into_iter().enumerate() {
        let at = walk::STRINGS + j * (1 + RATE);
        assert_is(b, walk.get(at), 1, class);
        message.extend((0..RATE).map(|l| walk.get(at + 1 + l)));
    }
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::PUBLIC_INPUTS, &message);
    let io = b.digest(sp);
    let mut g = resume(b, walk, walk::SP_G, g_at);
    b.append_scalars(&mut g, tags::PROGRAM_IDENTITY, &work.digest(w::IDENTITY));
    b.append_scalars(&mut g, tags::PUBLIC_INPUTS, &io);
    for (j, x) in state(b, g).into_iter().enumerate() {
        work.set(w::G0 + j, x);
    }
    work.set_digest(w::IO, &io);
    clear(b, walk, walk::SP_G);
    set_stage(b, walk, stage::BOUNDARY);
    finish(b, ledger, call)
}

// -- BOUNDARY and OPEN_END ------------------------------------------------------------

/// `T(AS, addr, ts, val, hi) = γ_M + AS + α_addr·addr + α_ts·ts + α_val·val
/// + α_hi·hi` (`docs/spec/memory.md` §1), `mem` the five memory challenges in
/// G8's order; a pc tuple has no `hi`.
fn tuple<B: Builder>(
    b: &mut B,
    mem: &[B::V; 5],
    space: u8,
    addr: B::V,
    ts: B::V,
    val: B::V,
    hi: Option<B::V>,
) -> B::V {
    let tag = b.base(space.into());
    let mut t = b.add(mem[0], tag);
    t = b.muladd(mem[1], addr, t);
    t = b.muladd(mem[2], ts, t);
    t = b.muladd(mem[3], val, t);
    if let Some(hi) = hi {
        t = b.muladd(mem[4], hi, t);
    }
    t
}

/// `(W_b, R_b)` of `docs/spec/memory.md` §4.2 over the boundary's 95 scalars.
fn factors<B: Builder>(b: &mut B, mem: &[B::V; 5], entry: B::V, bnd: &[B::V]) -> (B::V, B::V) {
    let z = b.zero();
    let halt = b.base(HALT_PC.into());
    let mut write = tuple(b, mem, address_space::PC, z, z, entry, None);
    let mut read = tuple(b, mem, address_space::PC, z, bnd[32], halt, None);
    for r in 0..32 {
        let addr = b.base(r as u64);
        let t = tuple(b, mem, address_space::REG, addr, z, z, Some(z));
        write = b.mul(write, t);
        let (val, hi) = match r {
            0 => (z, z),
            r => (bnd[33 + r - 1], bnd[64 + r - 1]),
        };
        let t = tuple(b, mem, address_space::REG, addr, bnd[r], val, Some(hi));
        read = b.mul(read, t);
    }
    (write, read)
}

/// The hand-off's lanes: the boundary's scalars, then `glob`, the five
/// memory challenges and the digest, two lanes each.
fn hand_lanes<V: Copy>(bnd: &[V], glob: &[V; 6]) -> Vec<Lane<V>> {
    let mut out = base_lanes(bnd);
    out.extend(glob.iter().map(|&x| Lane::Ext(x)));
    debug_assert_eq!(out.iter().map(Lane::width).sum::<usize>(), HAND_LANES);
    out
}

/// `BOUNDARY(g)`, the walk blob alone, the segment's `g_b` at its position
/// `g`. Its data: the boundary's 95 scalars.
///
/// G7 absorbs the boundary into the global sponge from where the
/// statement's positions left it; G8 and G9 draw the five memory challenges
/// and the digest, `glob`. The hand-off seals the boundary and `glob`, whose
/// lanes ride beside the walk blob into `OPEN_END`.
pub fn boundary<B: Builder>(b: &mut B, ledger: &Ledger, g_at: u8) -> Left<B::V> {
    let mut call = resume_walk(b, ledger, stage::BOUNDARY);
    let walk = &mut call.walk;
    let mut g = resume(b, walk, walk::G_B, g_at);
    let bnd = b.append_load(
        &mut g,
        tags::MEMORY_BOUNDARY,
        Cursor(PAST_WALK).take(BOUNDARY_LANES),
        BOUNDARY_LANES,
    );
    let mut drawn = Vec::with_capacity(6);
    for _ in 0..5 {
        drawn.push(b.challenge(&mut g, tags::MEMORY_CHALLENGE));
    }
    drawn.push(b.challenge(&mut g, tags::GLOBAL_STATE_DIGEST));
    let glob: [B::V; 6] = core::array::from_fn(|j| drawn[j]);
    let hand = hand_lanes(&bnd, &glob);
    let sealed = seal_lanes(b, seal::CONTEXT, &hand);
    walk.set_digest(walk::HAND, &sealed);
    set_stage(b, walk, stage::BOUNDED);
    let mut left = finish(b, ledger, call);
    left.hand = Some(hand);
    left
}

/// The hand-off at `dp + at`, absorbed into its seal where it lies and held
/// to `sealed`: the boundary's scalars, and `glob`'s six values.
fn hand_held<B: Builder>(b: &mut B, at: u32, sealed: &Digest<B::V>) -> (Vec<B::V>, [B::V; 6]) {
    let mut sp = b.fresh();
    b.absorb(&mut sp, &seal_frame(seal::CONTEXT, HAND_LANES));
    let bnd = b.absorb_load(&mut sp, At::Dp(at), BOUNDARY_LANES);
    let at = at + LANE_BYTES * BOUNDARY_LANES as u32;
    let glob = b.absorb_load_ext(&mut sp, At::Dp(at), 6);
    let s = b.digest(sp);
    b.assert_all_eq(&s, sealed, BLOB);
    (bnd, core::array::from_fn(|j| glob[j]))
}

/// `OPEN_END(k)`, in the phase `OPEN_k`, after `BOUNDARY`. Its data: the
/// work blob, the hand-off, then `ctx_k`'s lanes.
///
/// The boundary's timestamps are below `2^38` and its `x10` low word is 0
/// (10b); `factors` the boundary's. The statement's values — `identity`,
/// `kt`, `g_0`, `n`, `w_n`, `io`, `glob`, `factors` — and a `NODE`'s layer
/// are sealed into `ctx_k`, opened; `R.batch` is cleared, and the phase is
/// `IDLE`.
pub fn open_end<B: Builder>(b: &mut B, fr: &Frame) -> Left<B::V> {
    let e = enter(b, &fr.ledger);
    assert_is(b, e.record.phase, fr.opening(), ORDER);
    let walk = Lanes(held(b, WALK_AT, WALK_LANES, seal::CONTEXT, &e.record.batch));
    assert_is(b, walk.get(walk::STAGE), stage::BOUNDED, ORDER);
    let work = Lanes(held(
        b,
        PAST_WALK,
        WORK_LANES,
        seal::CONTEXT,
        &walk.digest(walk::WORK),
    ));
    let (bnd, glob) = hand_held(b, PAST_WORK, &walk.digest(walk::HAND));
    let at = PAST_WORK + LANE_BYTES * HAND_LANES as u32;
    let mut ctx = context_held(b, &e.record, fr.ctx, at);
    b.assert_zero(ctx.opened, ORDER);

    for &t in &bnd[..33] {
        b.bound(t, 38, TIMESTAMP);
    }
    b.assert_zero(bnd[33 + 9], EXIT_LOW);
    let mem: [B::V; 5] = core::array::from_fn(|j| glob[j]);
    let (w_b, r_b) = factors(b, &mem, work.get(w::ENTRY), &bnd);

    ctx.layer = work.get(w::LAYER);
    ctx.opened = b.one();
    ctx.identity = work.digest(w::IDENTITY);
    ctx.kt = work.digest(w::KT);
    ctx.g_0 = core::array::from_fn(|j| work.get(w::G0 + j));
    ctx.n = work.get(w::N);
    ctx.w_n = work.digest(w::W_N);
    ctx.io = work.digest(w::IO);
    ctx.glob = glob;
    ctx.factors = [w_b, r_b];
    let lanes = ctx.lanes();
    let mut record = e.record;
    record.phase = b.base(phase::IDLE);
    record.ctx[fr.ctx] = seal_lanes(b, seal::CONTEXT, &lanes);
    record.batch = zeros(b);
    leave(b, &fr.ledger, &record, e.anchor);
    Left {
        record,
        walk: Vec::new(),
        work: None,
        hand: None,
        context: Some(lanes),
    }
}

/// The lanes of `bytes` as `append_bytes` absorbs them
/// (`docs/spec/transcript.md` §3): 7 bytes a lane, little-endian, the last
/// zero-padded.
pub fn byte_lanes(bytes: &[u8]) -> Vec<Fp> {
    bytes
        .chunks(7)
        .map(|chunk| {
            let mut le = [0u8; 8];
            le[..chunk.len()].copy_from_slice(chunk);
            Fp::from_u64(u64::from_le_bytes(le))
        })
        .collect()
}

/// An `Fp2` value's lanes, `c0` then `c1`.
pub fn ext_lanes(x: Fp2) -> [Fp; 2] {
    [x.c0, x.c1]
}
