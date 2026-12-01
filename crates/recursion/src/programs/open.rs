//! `OPEN(k, BASE)`, `docs/spec/recursion.md` §4.2: a statement and its key,
//! read from the advice, opened into the block context `ctx_k` as
//! `derive_global_phase` derives it (`docs/spec/proof.md` §6 steps 0–3,
//! G1–G9), with the identity recomputed (`docs/spec/program.md` §8) and the
//! record chain `h_star` built (§10.1).
//!
//! The step is a fixed sequence of phase programs, each a function here:
//!
//! ```text
//! HEADER(m)            the header's checks; identity messages 1–3; G1–G3, G4's frame;
//!                      the header chain over each family's (f, h, count)
//! WINDOW(n)*           the window ids: G4, the window rules, the header chain
//! IDENTITY(f, h)*      one a config family: message 4, d_S, the key table, the circuit chain
//! ADMIT(m)             message 5 from the circuit chain; identity; not admitted
//! STRING(…)*           input and output: io, d_in, d_out
//! GLOBAL               G5, G6
//! FAMILY(f), POSITION(f, h)*   the statement walk: G6a, the records, h_star
//! STATEMENT_END        the chains; G7–G9, glob; 10b's ranges; factors
//! ```
//!
//! While the step runs, `ctx_k` seals the context's **opening form**, the
//! [`Work`] blob: its stage, which orders the walks, its counters, its chains
//! and the sponges carried between calls. A walk program resumes a sponge at
//! the position its blob holds, a parameter of the program it asserts; the
//! plan picks each call's variant ([`run`]). `STATEMENT_END` replaces the work
//! blob with §4.1's [`Context`].
//!
//! A child node's block (`NODE`, into `ctx0` only) runs the same steps but
//! three: `HEADER(m, NODE)` reads the child's layer for G1 and holds the
//! strings' lengths a node input's and a node journal's; `ADMIT(m, NODE)`
//! finds the identity in the admitted list; and its input is one call,
//! [`child_input`], which parses it: its layer from 1 to below the node's,
//! its list the node's `fam`.

pub mod run;

use constants::memory::HALT_PC;
use constants::recursion::{phase, seal, FAM_MAX, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};
use constants::transcript_tags as tags;
use constants::{address_space, family, guest_memory, PROTOCOL_VERSION};
use field::{Fp, Fp2};
use transcript::{Digest as LaneDigest, RATE, WIDTH};
use verifier_core::{
    advice_first_window, committed_groups, opening_shape, FamilyCircuit, VerifyError,
};

use super::frame::{
    assert_is, blob, enter, leave, link, seal_lanes, zeros, Context, Cursor, Digest, Out, Record,
    BASE, NODE, NODE_FAM, NODE_LANES, ORDER,
};
use super::shard::{pack, Literals};
use crate::builder::{Builder, Class, Lane, Ledger, Saved, LANE_BYTES};

// -- classes ----------------------------------------------------------------

/// Step 0. The node's class names no status: an assertion's class is a
/// constant of the program, and the status is the advice's.
const NONZERO_EXIT: Class = VerifyError::NonzeroExit { status: u32::MAX };
const ASCENDING: Class = VerifyError::Statement("the config's families are not ascending");
const WINDOW_FAMILIES: Class =
    VerifyError::Statement("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS are in every VmConfig");
const WINDOW_HEIGHT: Class =
    VerifyError::Statement("INIT_TEARDOWN, ZERO_WINDOWS and ADVICE_WINDOWS have one height");
const PUBLIC_HEIGHT: Class =
    VerifyError::Statement("the public value families are at family::PUBLIC_WINDOW_HEIGHT");
const RAM_ZERO: Class =
    VerifyError::Statement("the window height puts a public window outside RAM window 0");
const INIT_COUNT: Class = VerifyError::Statement("INIT_TEARDOWN proves exactly one shard");
const INPUT_COUNT: Class = VerifyError::Statement("PUBLIC_INPUT proves exactly one shard");
const OUTPUT_COUNT: Class = VerifyError::Statement("PUBLIC_OUTPUT proves exactly one shard");
const ADVICE_FIT: Class =
    VerifyError::Statement("the advice windows do not fit below the top of the address space");
const COUNT: Class = VerifyError::Statement("a shard count is not a u32");
const TOTAL: Class = VerifyError::Statement("the counts' total is not below 2^32");
const INPUT_LEN: Class = VerifyError::Statement("the public input is longer than its window");
const OUTPUT_LEN: Class = VerifyError::Statement("the public output is longer than its window");
const WINDOW_COUNT: Class =
    VerifyError::Statement("the window list has one id per ZERO_WINDOWS shard");
const WINDOW_ORDER: Class = VerifyError::Statement("the window ids are strictly increasing");
const WINDOW_RANGE: Class = VerifyError::Statement("every window id is in [1, 2^29 / h - 1]");
const ADMITTED: Class = VerifyError::Statement("the identity is an admitted one");
const FAMILY_ORDER: Class =
    VerifyError::Statement("a family out of statement order in the statement walk");
const COUNT_UNUSED: Class =
    VerifyError::Statement("a family's count not used up in the statement walk");
const COUNT_PAST: Class = VerifyError::Statement("a shard past its family's count");
const WALK: Class =
    VerifyError::Statement("the statement walk is not the statement's shards and families");
const TIMESTAMP: Class = VerifyError::MemoryArgument("a boundary timestamp is not below 2^38");
const EXIT_LOW: Class = VerifyError::MemoryArgument("x10's final low word is not the exit status");

/// `ADMIT(m, NODE)`: a child's identity is not one the node admits
/// (`docs/spec/recursion.md` §1.4).
pub const NOT_ADMITTED: Class = VerifyError::Statement("a child's identity is not an admitted one");
/// `HEADER(m, NODE)`: a child's strings are not a node input and journal.
pub const CHILD_STRINGS: Class =
    VerifyError::Statement("a child's strings are not a node input and a node journal");
/// `STRING(input, NODE)`: a word of the child's input not below `2^32`.
pub const CHILD_INPUT: Class = VerifyError::Statement("a child's public input is not a node input");
/// `STRING(input, NODE)`: the child's layer not the header's, or not from 1
/// to below the node's.
pub const CHILD_LAYER: Class =
    VerifyError::Statement("a child's layer is not from 1 to below the node's");
/// `STRING(input, NODE)`: the child admits another list than the node.
pub const CHILD_FAM: Class = VerifyError::Statement("a child's admitted list is not the node's");

/// A child's public input as words: a `NodeInput`'s 1,032 bytes.
pub const INPUT_WORDS: usize = NODE_INPUT_BYTES / 4;

// -- the work blob ------------------------------------------------------------

/// The stage of `OPEN`, the work blob's first lane: which walk runs.
pub mod stage {
    /// After `HEADER`: the window walk.
    pub const WINDOWS: u64 = 1;
    /// From the first `IDENTITY`.
    pub const IDENTITY: u64 = 2;
    /// After `ADMIT`: the input's pieces.
    pub const INPUT: u64 = 3;
    /// After the input's last piece: the output's.
    pub const OUTPUT: u64 = 4;
    /// After the output's last piece.
    pub const GLOBAL: u64 = 5;
    /// After `GLOBAL`: the statement walk.
    pub const WALK: u64 = 6;
    /// After `ADMIT` of a `NODE`: the child's input, one call.
    pub const CHILD_INPUT: u64 = 7;
}

/// The work blob's lanes: scalars, then digests, then the carried sponges,
/// each its `absorbed` count then its 16 lanes.
pub mod lanes {
    use transcript::RATE;

    pub const STAGE: usize = 0;
    pub const KIND: usize = 1;
    pub const LAYER: usize = 2;
    /// The key's entry pc, which `factors` reads.
    pub const ENTRY: usize = 3;
    /// The counts' total.
    pub const N: usize = 4;
    /// The window families' one height.
    pub const HW: usize = 5;
    /// `ZERO_WINDOWS`' count: the windows'.
    pub const NZERO: usize = 6;
    pub const LEN_IN: usize = 7;
    pub const LEN_OUT: usize = 8;
    /// Windows the window walk has still to absorb.
    pub const W_LEFT: usize = 9;
    /// The last window absorbed, 0 before the first.
    pub const W_LAST: usize = 10;
    /// The statement walk's next position.
    pub const POS: usize = 11;
    /// The current family's next shard index.
    pub const INDEX: usize = 12;
    /// The current family's shards left.
    pub const REMAINING: usize = 13;
    /// The last family's statement rank, 0 before the first.
    pub const RANK: usize = 14;
    pub const CUR_F: usize = 15;
    pub const CUR_H: usize = 16;
    pub const CUR_DS: usize = 17;
    /// `INIT_TEARDOWN`'s and `ZERO_WINDOWS`' `d_S`, which statement order
    /// reads first and the key table does not hold.
    pub const DS_INIT: usize = CUR_DS + RATE;
    pub const DS_ZERO: usize = DS_INIT + RATE;
    pub const IO: usize = DS_ZERO + RATE;
    pub const D_IN: usize = IO + RATE;
    pub const D_OUT: usize = D_IN + RATE;
    pub const IDENTITY: usize = D_OUT + RATE;
    pub const H_STAR: usize = IDENTITY + RATE;
    /// The header chain, produced and consumed.
    pub const HEAD_P: usize = H_STAR + RATE;
    pub const HEAD_C: usize = HEAD_P + RATE;
    /// The key table chain, produced and consumed.
    pub const KEYS_P: usize = HEAD_C + RATE;
    pub const KEYS_C: usize = KEYS_P + RATE;
    /// The circuit digests' chain.
    pub const CIRC: usize = KEYS_C + RATE;
    /// The identity sponge, then the input's and `io`'s.
    pub const SP_A: usize = CIRC + RATE;
    /// `d_out`'s sponge.
    pub const SP_C: usize = SP_A + 17;
    /// The global sponge.
    pub const SP_G: usize = SP_C + 17;
    pub const COUNT: usize = SP_G + 17;
}

use lanes as w;

/// The work blob's lane count.
pub const WORK_LANES: usize = w::COUNT;

/// Where a call's blob and data lie past `R`: the work blob, then the call's
/// own lanes.
const WORK_AT: u32 = LANE_BYTES * Record::<()>::LANES as u32;
const DATA_AT: u32 = WORK_AT + LANE_BYTES * WORK_LANES as u32;

/// The work blob as values.
#[derive(Clone, Debug)]
pub struct Work<V>(pub Vec<V>);

impl<V: Copy> Work<V> {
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
        self.0[at..at + RATE].copy_from_slice(d);
    }
}

/// The `absorbed` count of the sponge carried at `slot` of a work blob's
/// lanes: what the plan reads to pick a walk program's variant.
pub fn position(work: &[Fp], slot: usize) -> u8 {
    u8::try_from(work[slot].to_u64()).expect("a carried position is at most 8")
}

// -- the table's view of a circuit --------------------------------------------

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

/// A family's rank in statement order (`docs/spec/proof.md` §1.2):
/// `INIT_TEARDOWN`, `ZERO_WINDOWS`, then every other family ascending. Ranks
/// start at 1, so the walk's first family follows rank 0.
pub fn rank(f: u32) -> u64 {
    match f {
        family::INIT_TEARDOWN => 1,
        family::ZERO_WINDOWS => 2,
        f => u64::from(f) + 3,
    }
}

// The window families are consecutive ids, so `HEADER` finds them at one
// index the advice gives.
const _: () = assert!(
    family::ZERO_WINDOWS == family::INIT_TEARDOWN + 1
        && family::PUBLIC_INPUT == family::INIT_TEARDOWN + 2
        && family::PUBLIC_OUTPUT == family::INIT_TEARDOWN + 3
        && family::ADVICE_WINDOWS == family::INIT_TEARDOWN + 4
);

/// The program's place in the ledger: its addresses and the context `k` it
/// opens.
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

// -- the shared prologue and epilogue -------------------------------------------

/// A call of `OPEN` past `HEADER`: `R`, the anchor, the work blob.
struct Call<V> {
    record: Record<V>,
    anchor: V,
    work: Work<V>,
}

/// Enters the ledger in phase `OPEN_k`, reads the work blob `ctx_k` seals and
/// holds its stage `stage`.
fn resume_call<B: Builder>(b: &mut B, fr: &Frame, stage: Option<u64>) -> Call<B::V> {
    let e = enter(b, &fr.ledger);
    assert_is(b, e.record.phase, fr.opening(), ORDER);
    let lanes = blob(b, WORK_AT, WORK_LANES, seal::CONTEXT, &e.record.ctx[fr.ctx]);
    let work = Work(lanes);
    if let Some(s) = stage {
        assert_is(b, work.get(w::STAGE), s, ORDER);
    }
    Call {
        record: e.record,
        anchor: e.anchor,
        work,
    }
}

/// Seals the work blob into `ctx_k` and leaves the ledger.
fn finish<B: Builder>(b: &mut B, fr: &Frame, call: Call<B::V>) -> Out<B::V> {
    let Call {
        mut record,
        anchor,
        work,
    } = call;
    record.ctx[fr.ctx] = b.seal(tags::NODE_SEAL, seal::CONTEXT, &work.0);
    leave(b, &fr.ledger, &record, anchor);
    Out {
        record,
        blob: work.0.iter().map(|&v| Lane::Base(v)).collect(),
    }
}

fn set_stage<B: Builder>(b: &mut B, work: &mut Work<B::V>, s: u64) {
    let v = b.base(s);
    work.set(w::STAGE, v);
}

/// The sponge carried at `slot`, resumed at `absorbed`, which its blob holds.
fn resume<B: Builder>(b: &mut B, work: &Work<B::V>, slot: usize, absorbed: u8) -> B::Sponge {
    assert_is(b, work.get(slot), absorbed.into(), ORDER);
    let lanes: [B::V; WIDTH] = core::array::from_fn(|j| work.get(slot + 1 + j));
    b.restore(&Saved {
        lanes,
        absorbed,
        squeezed: RATE as u8,
    })
}

/// Carries `sp` at `slot`: its position, then its lanes.
fn park<B: Builder>(b: &mut B, work: &mut Work<B::V>, slot: usize, sp: B::Sponge) {
    let saved = b.save(sp);
    assert_eq!(
        saved.squeezed, RATE as u8,
        "a carried sponge is between absorbs"
    );
    let p = b.base(saved.absorbed.into());
    work.set(slot, p);
    for (j, &x) in saved.lanes.iter().enumerate() {
        work.set(slot + 1 + j, x);
    }
}

/// Clears the sponge slot `slot`: its sponge has ended.
fn clear<B: Builder>(b: &mut B, work: &mut Work<B::V>, slot: usize) {
    let z = b.zero();
    for j in 0..=WIDTH {
        work.set(slot + j, z);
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

// -- HEADER ---------------------------------------------------------------------

/// `HEADER(m)` of a `BASE` statement over `m` config families. Its data:
///
/// ```text
/// exit_status, j0 (INIT_TEARDOWN's index in the config), f[m], h[m],
/// bytecode_size_words, entry_pc, count[m], len_in, len_out
/// ```
///
/// Steps 0 and 2 and the counts' total (§4.2 item 1); identity messages 1–3;
/// G1–G3 and G4's frame; the header chain over each `(f, h, count)`. `ctx_k`
/// must be closed and the phase `IDLE`.
///
/// A `NODE`'s data is a `BASE`'s then the child's layer, which G1 absorbs
/// where a base block has 0 and the context keeps; its strings' lengths are
/// held to a node input's and a node journal's ([`CHILD_STRINGS`]).
/// [`child_input`] holds the layer to the input's.
pub fn header<B: Builder>(b: &mut B, fr: &Frame, kind: u64, m: usize) -> Out<B::V> {
    assert!(
        kind == BASE || (kind == NODE && fr.ctx == 0),
        "a child's block opens into ctx0"
    );
    let e = enter(b, &fr.ledger);
    assert_is(b, e.record.phase, phase::IDLE, ORDER);
    for &x in &e.record.ctx[fr.ctx] {
        b.assert_zero(x, ORDER);
    }
    let mut cur = Cursor(WORK_AT);
    // Step 0, before anything the statement says is checked.
    let exit = b.load(cur.take(1), 1)[0];
    b.assert_zero(exit, NONZERO_EXIT);
    let j0 = b.hint(cur.take(1), 1)[0];
    let fs = b.load(cur.take(m), m);
    let hs = b.load(cur.take(m), m);
    let bcs = b.load(cur.take(1), 1)[0];
    let entry = b.load(cur.take(1), 1)[0];
    let cs = b.load(cur.take(m), m);
    let lens = b.load(cur.take(2), 2);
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
    let c_init = b.read(&bc, j0, INIT_COUNT);
    assert_is(b, c_init, 1, INIT_COUNT);
    let i = at(b, 1);
    let nzero = b.read(&bc, i, WINDOW_COUNT);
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

    // The public strings fit their windows.
    let payload = b.base(guest_memory::PUBLIC_PAYLOAD_BYTES.into());
    for (&len, class) in lens.iter().zip([INPUT_LEN, OUTPUT_LEN]) {
        b.bound(len, 14, class);
        let room = b.sub(payload, len);
        b.bound(room, 14, class);
    }
    if kind == NODE {
        assert_is(b, lens[0], NODE_INPUT_BYTES as u64, CHILD_STRINGS);
        assert_is(b, lens[1], NODE_JOURNAL_BYTES as u64, CHILD_STRINGS);
    }

    // The header chain: each family's (f, h, count), in config order.
    let mut head = zeros(b);
    for j in 0..m {
        head = link(b, seal::LIST, &head, &[fs[j], hs[j], cs[j]]);
    }

    // Identity messages 1–3 and G1–G3, then G4's frame.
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
    b.begin(&mut g, tags::MEMORY_WINDOWS, Lane::Base(nzero));

    let z = b.zero();
    let mut work = Work(vec![z; WORK_LANES]);
    set_stage(b, &mut work, stage::WINDOWS);
    let k = b.base(kind);
    work.set(w::KIND, k);
    work.set(w::LAYER, layer);
    work.set(w::ENTRY, entry);
    work.set(w::N, n);
    work.set(w::HW, hw);
    work.set(w::NZERO, nzero);
    work.set(w::LEN_IN, lens[0]);
    work.set(w::LEN_OUT, lens[1]);
    work.set(w::W_LEFT, nzero);
    work.set_digest(w::HEAD_P, &head);
    park(b, &mut work, w::SP_A, id);
    park(b, &mut work, w::SP_G, g);

    let mut record = e.record;
    record.phase = b.base(fr.opening());
    let call = Call {
        record,
        anchor: e.anchor,
        work,
    };
    finish(b, fr, call)
}

// -- WINDOW ---------------------------------------------------------------------

/// `WINDOW(n)`, a piece of the window walk: `n` window ids, the global sponge
/// at `g_at`. Each id is one of the `count(ZERO_WINDOWS)` the header named,
/// strictly above the last, below `2^29/h`; G4 absorbs it and the header
/// chain extends with it.
pub fn window<B: Builder>(b: &mut B, fr: &Frame, n: usize, g_at: u8) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::WINDOWS));
    let ids = b.load(Cursor(DATA_AT).take(n), n);
    let mut g = resume(b, &call.work, w::SP_G, g_at);
    let work = &mut call.work;
    let hw = work.get(w::HW);
    let mut left = work.get(w::W_LEFT);
    let mut last = work.get(w::W_LAST);
    let mut head = work.digest(w::HEAD_P);
    for &id in &ids {
        left = decrement(b, left, WINDOW_COUNT);
        let step = b.sub(id, last);
        decrement(b, step, WINDOW_ORDER);
        let words = b.mul(id, hw);
        b.bound(words, 29, WINDOW_RANGE);
        head = link(b, seal::LIST, &head, &[id]);
        last = id;
    }
    b.absorb(&mut g, &base_lanes(&ids));
    work.set(w::W_LEFT, left);
    work.set(w::W_LAST, last);
    work.set_digest(w::HEAD_P, &head);
    park(b, work, w::SP_G, g);
    finish(b, fr, call)
}

// -- IDENTITY and ADMIT ---------------------------------------------------------

/// `IDENTITY(f, h)`, the next config family's call, the identity sponge at
/// `at`. Its data: the family's count, then its setup commitment's payloads.
///
/// It consumes the family's header entry `(f, h, count)`; absorbs the setup
/// commitment as message 4 and takes its digest `d_S`; keeps `d_S` for
/// `INIT_TEARDOWN` and `ZERO_WINDOWS` and extends the key table with
/// `(f, h, d_S, count)` for every other family; and extends the circuit chain
/// with the family's circuit digest, a constant.
pub fn identity<B: Builder>(b: &mut B, fr: &Frame, c: &Circuit, at: u8) -> Out<B::V> {
    let mut call = resume_call(b, fr, None);
    let work = &mut call.work;
    // The first call ends the window walk, which must have absorbed every id.
    let s = work.get(w::STAGE);
    let (s1, s2) = (b.base(stage::WINDOWS), b.base(stage::IDENTITY));
    let (d1, d2) = (b.sub(s, s1), b.sub(s, s2));
    let either = b.mul(d1, d2);
    b.assert_zero(either, ORDER);
    b.assert_zero(work.get(w::W_LEFT), WINDOW_COUNT);
    work.set(w::STAGE, s2);

    let mut cur = Cursor(DATA_AT);
    let count = b.load(cur.take(1), 1)[0];
    let f = b.base(c.family.into());
    let h = b.base(c.height.into());
    let head = link(b, seal::LIST, &work.digest(w::HEAD_C), &[f, h, count]);
    work.set_digest(w::HEAD_C, &head);

    let mut id = resume(b, work, w::SP_A, at);
    let payload = b.append_load(
        &mut id,
        tags::SETUP_COMMITMENT,
        cur.take(c.setup_lanes),
        c.setup_lanes,
    );
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::SETUP_COMMITMENT, &payload);
    let d_s = b.digest(sp);
    match c.family {
        family::INIT_TEARDOWN => work.set_digest(w::DS_INIT, &d_s),
        family::ZERO_WINDOWS => work.set_digest(w::DS_ZERO, &d_s),
        _ => {
            let mut entry = vec![f, h];
            entry.extend_from_slice(&d_s);
            entry.push(count);
            let keys = link(b, seal::KEY, &work.digest(w::KEYS_P), &entry);
            work.set_digest(w::KEYS_P, &keys);
        }
    }
    let digest: Vec<B::V> = c.digest.iter().map(|x| b.base(x.to_u64())).collect();
    let circ = link(b, seal::LIST, &work.digest(w::CIRC), &digest);
    work.set_digest(w::CIRC, &circ);
    park(b, work, w::SP_A, id);
    finish(b, fr, call)
}

/// `ADMIT(m)` of a `BASE` statement over `m` config families, the identity
/// sponge at `at`. Its data: the node blob, then the admitted list (`count`
/// and 16 identities), a lane index a slot, and the `m` circuit digests.
///
/// It absorbs the circuit digests as message 5, held to the circuit chain the
/// `IDENTITY` calls extended with their constants, and takes
/// `identity = digest()`; holds the admitted list to the node blob's `fam`;
/// and asserts `identity` none of its 16 slots: at the lane the advice names
/// a slot, the difference has an inverse. It then begins the strings' sponges.
///
/// `ADMIT(m, NODE)`, of a context `HEADER` opened as `NODE`, reads one hint
/// for the 16, the slot the identity is at, and asserts each of its lanes
/// the slot's and the slot below `count` ([`NOT_ADMITTED`]); the input is
/// then [`child_input`]'s.
pub fn admit<B: Builder>(b: &mut B, fr: &Frame, kind: u64, m: usize, at: u8) -> Out<B::V> {
    assert!(kind == BASE || kind == NODE, "a context is BASE or NODE");
    let mut call = resume_call(b, fr, Some(stage::IDENTITY));
    assert_is(b, call.work.get(w::KIND), kind, ORDER);
    let mut cur = Cursor(DATA_AT);
    let node = blob(
        b,
        cur.offset(),
        super::frame::NODE_LANES,
        seal::NODE,
        &call.record.node,
    );
    cur.take(super::frame::NODE_LANES);
    let fam = &node[super::frame::NODE_FAM..super::frame::NODE_FAM + RATE];
    let list = b.load(cur.take(1 + 8 * 16), 1 + 8 * 16);
    let nh = match kind {
        BASE => FAM_MAX,
        _ => 1,
    };
    let hints = b.hint(cur.take(nh), nh);
    let digests = b.load(cur.take(RATE * m), RATE * m);
    let work = &mut call.work;

    let mut id = resume(b, work, w::SP_A, at);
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
    b.assert_all_eq(&admitted, fam, super::frame::BLOB);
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

    let mut input = b.fresh();
    b.begin(
        &mut input,
        tags::PUBLIC_INPUT_STREAM,
        Lane::Base(work.get(w::LEN_IN)),
    );
    park(b, work, w::SP_A, input);
    let mut output = b.fresh();
    b.begin(
        &mut output,
        tags::PUBLIC_OUTPUT_STREAM,
        Lane::Base(work.get(w::LEN_OUT)),
    );
    park(b, work, w::SP_C, output);
    let next = match kind {
        BASE => stage::INPUT,
        _ => stage::CHILD_INPUT,
    };
    set_stage(b, work, next);
    finish(b, fr, call)
}

// -- STRING ---------------------------------------------------------------------

/// A piece of the input: `n` lanes of 7 bytes, absorbed where they lie into
/// the input's sponge at `at`. The last piece takes `d_in` and begins the
/// output's message in the same sponge, which becomes `io`'s.
pub fn string_in<B: Builder>(b: &mut B, fr: &Frame, n: usize, at: u8, last: bool) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::INPUT));
    let work = &mut call.work;
    let mut sp = resume(b, work, w::SP_A, at);
    b.absorb_ram(&mut sp, Cursor(DATA_AT).take(n), n);
    if last {
        input_ended(b, work, sp);
    } else {
        park(b, work, w::SP_A, sp);
    }
    finish(b, fr, call)
}

/// The input's sponge `sp` past its last lane: `d_in` taken, and the
/// output's message begun in the same sponge, which becomes `io`'s.
fn input_ended<B: Builder>(b: &mut B, work: &mut Work<B::V>, sp: B::Sponge) {
    let saved = b.save(sp);
    let ended = b.restore(&saved);
    let d_in = b.digest(ended);
    let mut io = b.restore(&saved);
    b.begin(
        &mut io,
        tags::PUBLIC_OUTPUT_STREAM,
        Lane::Base(work.get(w::LEN_OUT)),
    );
    work.set_digest(w::D_IN, &d_in);
    park(b, work, w::SP_A, io);
    set_stage(b, work, stage::OUTPUT);
}

/// `STRING(input, NODE)`, a child's whole input, the input's sponge at
/// `at`. Its data: the node blob, then the child's public input as its 258
/// words (`docs/spec/recursion.md` §1.1: the layer, the 16 identities' lanes
/// a pair of words each, the count).
///
/// The words, each below `2^32`, packed into the input's lanes as `WORDS`
/// packs a window's (36 runs of 7 words and a last of 6, whose last word,
/// the count, is below `2^8`: the 148th lane, its high bytes, is 0) and
/// absorbed ([`CHILD_INPUT`]); `d_in` taken and the output begun, as the
/// last piece of a `BASE`'s input. Its layer is the header's, from 1 to
/// below the node's ([`CHILD_LAYER`]), and the `ADMITTED` digest of its count
/// and identities the node blob's `fam` ([`CHILD_FAM`]): the child admits
/// the node's list, at a lower layer.
///
/// A pair of words above `p` makes a lane another field element than the
/// bytes say, but no node reads one: its `START` loads canonical lanes.
pub fn child_input<B: Builder>(b: &mut B, fr: &Frame, at: u8) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::CHILD_INPUT));
    let mut cur = Cursor(DATA_AT);
    let node = blob(b, cur.offset(), NODE_LANES, seal::NODE, &call.record.node);
    cur.take(NODE_LANES);
    let ws = b.load(cur.take(INPUT_WORDS), INPUT_WORDS);
    let work = &mut call.work;

    // The lanes, absorbed: the packed words', then the count's high bytes.
    let mut lit = Literals::new();
    let lanes = pack(b, &mut lit, &ws, CHILD_INPUT);
    let mut lanes = base_lanes(&lanes);
    lanes.push(Lane::Const(Fp::ZERO));
    debug_assert_eq!(lanes.len(), NODE_INPUT_BYTES.div_ceil(7));
    let mut sp = resume(b, work, w::SP_A, at);
    b.absorb(&mut sp, &lanes);

    // The layer: the header's, from 1 to ℓ − 1.
    let layer = ws[0];
    b.assert_eq(layer, work.get(w::LAYER), CHILD_LAYER);
    b.inv(layer, CHILD_LAYER);
    let one = b.one();
    let below = b.sub(node[0], layer);
    let below = b.sub(below, one);
    b.bound(below, 8, CHILD_LAYER);

    // The list: fam over its count and identities, the node's.
    let k32 = b.base(1 << 32);
    let mut message = vec![ws[INPUT_WORDS - 1]];
    for j in 0..RATE * FAM_MAX {
        message.push(b.muladd(ws[2 + 2 * j], k32, ws[1 + 2 * j]));
    }
    let mut fs = b.fresh();
    b.append_scalars(&mut fs, tags::ADMITTED, &message);
    let fam = b.digest(fs);
    b.assert_all_eq(&fam, &node[NODE_FAM..NODE_FAM + RATE], CHILD_FAM);

    input_ended(b, work, sp);
    finish(b, fr, call)
}

/// A piece of the output: `n` lanes of 7 bytes into `io`'s sponge at `at` and
/// `d_out`'s at `out_at`. The last piece takes both digests.
pub fn string_out<B: Builder>(
    b: &mut B,
    fr: &Frame,
    n: usize,
    at: u8,
    out_at: u8,
    last: bool,
) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::OUTPUT));
    let work = &mut call.work;
    let mut io = resume(b, work, w::SP_A, at);
    let mut out = resume(b, work, w::SP_C, out_at);
    let lanes = b.absorb_load(&mut io, Cursor(DATA_AT).take(n), n);
    b.absorb(&mut out, &base_lanes(&lanes));
    if last {
        let io = b.digest(io);
        let d_out = b.digest(out);
        work.set_digest(w::IO, &io);
        work.set_digest(w::D_OUT, &d_out);
        clear(b, work, w::SP_A);
        clear(b, work, w::SP_C);
        set_stage(b, work, stage::GLOBAL);
    } else {
        park(b, work, w::SP_A, io);
        park(b, work, w::SP_C, out);
    }
    finish(b, fr, call)
}

// -- GLOBAL ---------------------------------------------------------------------

/// `GLOBAL`, the global sponge at `g_at`: G5, the identity, and G6, `io`.
pub fn global<B: Builder>(b: &mut B, fr: &Frame, g_at: u8) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::GLOBAL));
    let work = &mut call.work;
    let mut g = resume(b, work, w::SP_G, g_at);
    b.append_scalars(&mut g, tags::PROGRAM_IDENTITY, &work.digest(w::IDENTITY));
    b.append_scalars(&mut g, tags::PUBLIC_INPUTS, &work.digest(w::IO));
    park(b, work, w::SP_G, g);
    set_stage(b, work, stage::WALK);
    finish(b, fr, call)
}

// -- the statement walk -----------------------------------------------------------

/// `FAMILY(f)`: the statement walk's next family. The last family's count is
/// used up and `f` follows it in statement order. `INIT_TEARDOWN` and
/// `ZERO_WINDOWS` take the entry the work blob kept; any other family the key
/// table's next, from the data `[h, d_S, count]`.
pub fn family<B: Builder>(b: &mut B, fr: &Frame, f: u32) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::WALK));
    let entry = match f {
        family::INIT_TEARDOWN | family::ZERO_WINDOWS => None,
        _ => Some(b.load(Cursor(DATA_AT).take(RATE + 2), RATE + 2)),
    };
    let work = &mut call.work;
    b.assert_zero(work.get(w::REMAINING), COUNT_UNUSED);
    let r = b.base(rank(f));
    let step = b.sub(r, work.get(w::RANK));
    decrement(b, step, FAMILY_ORDER);
    work.set(w::RANK, r);
    let fv = b.base(f.into());
    let (h, d_s, count) = match (f, entry) {
        (family::INIT_TEARDOWN, _) => (work.get(w::HW), work.digest(w::DS_INIT), b.one()),
        (family::ZERO_WINDOWS, _) => (work.get(w::HW), work.digest(w::DS_ZERO), work.get(w::NZERO)),
        (_, Some(e)) => {
            let mut lanes = vec![fv];
            lanes.extend_from_slice(&e);
            let keys = link(b, seal::KEY, &work.digest(w::KEYS_C), &lanes);
            work.set_digest(w::KEYS_C, &keys);
            (e[0], core::array::from_fn(|j| e[1 + j]), e[1 + RATE])
        }
        (_, None) => unreachable!("every other family reads its entry"),
    };
    work.set(w::CUR_F, fv);
    work.set(w::CUR_H, h);
    work.set_digest(w::CUR_DS, &d_s);
    work.set(w::REMAINING, count);
    let z = b.zero();
    work.set(w::INDEX, z);
    finish(b, fr, call)
}

/// `POSITION(f, h)`: one statement shard of the current family, the global
/// sponge at `g_at`. Its data: the memory commitment's payloads, the two
/// roots, and for `ZERO_WINDOWS` the window id, the header chain's next.
///
/// G6a absorbs the commitment, of the `M` shape of `(f, h)`; `h_star` extends
/// with the position's record (`docs/spec/proof.md` §10.1).
pub fn position_shard<B: Builder>(b: &mut B, fr: &Frame, c: &Circuit, g_at: u8) -> Out<B::V> {
    let mut call = resume_call(b, fr, Some(stage::WALK));
    let mut cur = Cursor(DATA_AT);
    let work = &mut call.work;
    assert_is(b, work.get(w::CUR_F), c.family.into(), ORDER);
    assert_is(b, work.get(w::CUR_H), c.height.into(), ORDER);
    let remaining = decrement(b, work.get(w::REMAINING), COUNT_PAST);

    let mut g = resume(b, work, w::SP_G, g_at);
    let payload = b.append_load(
        &mut g,
        tags::MEMORY_COMMITMENT,
        cur.take(c.memory_lanes),
        c.memory_lanes,
    );
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::MEMORY_COMMITMENT, &payload);
    let d_m = b.digest(sp);
    let roots = b.load(cur.take(4), 4);

    let index = work.get(w::INDEX);
    let window = match c.family {
        family::ZERO_WINDOWS => {
            let id = b.load(cur.take(1), 1)[0];
            let head = link(b, seal::LIST, &work.digest(w::HEAD_C), &[id]);
            work.set_digest(w::HEAD_C, &head);
            id
        }
        family::PUBLIC_INPUT => b.base(family::PUBLIC_INPUT_WINDOW.into()),
        family::PUBLIC_OUTPUT => b.base(family::PUBLIC_OUTPUT_WINDOW.into()),
        family::ADVICE_WINDOWS => {
            let first = b.base(advice_first_window(c.height).into());
            b.add(first, index)
        }
        _ => b.zero(),
    };
    let mut record = vec![
        work.get(w::POS),
        b.base(c.family.into()),
        b.base(c.height.trailing_zeros().into()),
        index,
        window,
    ];
    record.extend_from_slice(&d_m);
    record.extend_from_slice(&work.digest(w::CUR_DS));
    record.extend_from_slice(&roots);
    let mut message = work.digest(w::H_STAR).to_vec();
    message.extend_from_slice(&record);
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::SHARD_RECORD, &message);
    let h_star = b.digest(sp);

    work.set_digest(w::H_STAR, &h_star);
    let one = b.one();
    let pos = b.add(work.get(w::POS), one);
    work.set(w::POS, pos);
    let next = b.add(index, one);
    work.set(w::INDEX, next);
    work.set(w::REMAINING, remaining);
    park(b, work, w::SP_G, g);
    finish(b, fr, call)
}

// -- STATEMENT_END -----------------------------------------------------------------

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

/// `STATEMENT_END`, the global sponge at `g_at`. Its data: the boundary's 95
/// scalars.
///
/// The walk covered `n` positions and every family, and the chains are
/// equal; G7 absorbs the boundary, whose timestamps are below `2^38` and
/// whose `x10` low word is 0 (10b); G8 and G9 are `glob`; `factors` the
/// boundary's. The work blob becomes §4.1's context, its cursor at `(0, h_0)`
/// and its products 1, and the phase `IDLE`.
pub fn statement_end<B: Builder>(b: &mut B, fr: &Frame, g_at: u8) -> Out<B::V> {
    let call = resume_call(b, fr, Some(stage::WALK));
    let work = &call.work;
    b.assert_zero(work.get(w::REMAINING), COUNT_UNUSED);
    b.assert_eq(work.get(w::POS), work.get(w::N), WALK);
    b.assert_all_eq(&work.digest(w::HEAD_P), &work.digest(w::HEAD_C), WALK);
    b.assert_all_eq(&work.digest(w::KEYS_P), &work.digest(w::KEYS_C), WALK);

    let mut g = resume(b, work, w::SP_G, g_at);
    let bnd = b.append_load(&mut g, tags::MEMORY_BOUNDARY, Cursor(DATA_AT).take(95), 95);
    for &t in &bnd[..33] {
        b.bound(t, 38, TIMESTAMP);
    }
    b.assert_zero(bnd[33 + 9], EXIT_LOW);
    let mem: [B::V; 5] = core::array::from_fn(|_| b.challenge(&mut g, tags::MEMORY_CHALLENGE));
    let digest = b.challenge(&mut g, tags::GLOBAL_STATE_DIGEST);
    let (w_b, r_b) = factors(b, &mem, work.get(w::ENTRY), &bnd);

    let (z, one) = (b.zero(), b.one());
    let context = Context {
        kind: work.get(w::KIND),
        layer: work.get(w::LAYER),
        identity: work.digest(w::IDENTITY),
        io: work.digest(w::IO),
        glob: [mem[0], mem[1], mem[2], mem[3], mem[4], digest],
        n: work.get(w::N),
        h_star: work.digest(w::H_STAR),
        next: z,
        chain: [z; RATE],
        products: [one, one],
        factors: [w_b, r_b],
        d_in: work.digest(w::D_IN),
        d_out: work.digest(w::D_OUT),
        seen: [z, z],
        child: [z; RATE],
    };
    let lanes = context.lanes();
    let mut record = call.record;
    record.phase = b.base(phase::IDLE);
    record.ctx[fr.ctx] = seal_lanes(b, seal::CONTEXT, &lanes);
    leave(b, &fr.ledger, &record, call.anchor);
    Out {
        record,
        blob: lanes,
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
