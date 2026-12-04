//! `OPEN(k, BASE)`, `docs/spec/recursion.md` §4.2: a statement and its key,
//! read from the advice, opened into the block context `ctx_k` as
//! `derive_global_phase` derives it (`docs/spec/proof.md` §6 steps 0–3,
//! G1–G9), with the identity recomputed (`docs/spec/program.md` §8) and the
//! record chain `h_star` built (§10.1).
//!
//! The step is a fixed sequence of phase programs, each a function here:
//!
//! ```text
//! HEADER(k, m)         the header's checks; identity messages 1–3; G1–G3, G4's frame;
//!                      the header chain over each family's (f, h, count)
//! WINDOW(n)*           the window ids: G4, the window rules, the header chain
//! IDENTITY(f, h)*      one a config family: message 4, d_S, the key table, the circuit chain
//! ADMIT(m)             message 5 from the circuit chain; identity; not admitted
//! STRING(…)*           input and output: io's, d_in's and d_out's sponges; d_in
//! GLOBAL               io and d_out; G5, G6
//! FAMILY, then COMMITMENT(ℓ) and POSITION a shard
//!                      the statement walk: G6a, d_M, the records, h_star; FAMILY(f) for
//!                      INIT_TEARDOWN and ZERO_WINDOWS, POSITION(f, h) for a window family
//! BOUNDARY             G7–G9: the boundary, glob
//! STATEMENT_END(k)     the chains; 10b's ranges; factors; the context into ctx_k
//! ```
//!
//! While the step runs, `R.batch` seals its **walk blob** ([`walk`]): the
//! stage, which orders the walks, the seal of the **work blob** ([`lanes`]:
//! the counters, the chains, the fields already known), a hand-off, and two
//! slots for the sponges carried between calls, the global one parked in the
//! work blob while the strings run. `ctx_k` stays closed until
//! `STATEMENT_END(k)` seals §4.1's [`Context`] into it, so only `HEADER(k)`
//! and `STATEMENT_END(k)` name a context: every other program asserts the
//! phase `OPEN_0` or `OPEN_1`, one walk for both contexts. Nor does the
//! statement walk name a family the key table holds: [`family`] and
//! [`position_shard`] are one program each for all of them, which take the
//! family's constants from its key table entry.
//!
//! A program that absorbs where the statement moves a sponge reads and
//! writes the walk blob alone (§6.4 item 4): the input's bulk pieces, the
//! output's pieces, [`commitment`] and [`boundary`]. Every other is a
//! **body**: it reads the work blob beside the walk blob and reseals it into
//! it. A walk program resumes a sponge at the position the walk blob holds,
//! a parameter of the program it asserts; the plan picks each call's variant
//! ([`run`]). A digest needs no position, so [`global`] digests `io`'s and
//! `d_out`'s sponges where the output's last piece left them.
//!
//! A child node's block (`NODE`, into `ctx0` only) runs the same steps but
//! three: `HEADER(m, NODE)` reads the child's layer for G1 and holds the
//! strings' lengths a node input's and a node journal's; `ADMIT(m, NODE)`
//! finds the identity in the admitted list; and its input is one call,
//! [`child_input`], which parses it: its layer from 1 to below the node's,
//! its list the node's `fam`.

pub mod run;

use constants::memory::HALT_PC;
use constants::recursion::{phase, seal, FAM_MAX, NODE_INPUT_BYTES};
use constants::transcript_tags as tags;
use constants::{address_space, family, guest_memory, PROTOCOL_VERSION};
use field::{Fp, Fp2};
use transcript::{Digest as LaneDigest, RATE, WIDTH};
use verifier_core::node::legacy::NODE_JOURNAL_BYTES;
use verifier_core::{
    advice_first_window, committed_groups, opening_shape, FamilyCircuit, VerifyError,
    MAX_STATEMENT_ROWS,
};

use super::frame::{
    assert_is, enter, held, leave, link, seal_frame, seal_lanes, zeros, Context, Cursor, Digest,
    Record, BASE, BLOB, NODE, NODE_FAM, NODE_LANES, ORDER,
};
use super::shard::{pack, Literals};
use crate::builder::{At, Builder, Class, Lane, Ledger, Saved, LANE_BYTES};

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
/// Step 3's refusal of a statement of more than `MAX_STATEMENT_ROWS` rows
/// (`docs/spec/proof.md` §1.1), word for word.
const ROWS: Class = VerifyError::Statement("the statement has more than 2^32 rows");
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

// -- the blobs ------------------------------------------------------------------

/// The stage of `OPEN`, the walk blob's first lane: which walk runs.
pub mod stage {
    /// After `HEADER`: the window walk.
    pub const WINDOWS: u64 = 1;
    /// From the first `IDENTITY`.
    pub const IDENTITY: u64 = 2;
    /// After `ADMIT`: the input's pieces.
    pub const INPUT: u64 = 3;
    /// After the input's last piece: the output's.
    pub const OUTPUT: u64 = 4;
    /// After the output's last piece: `io`'s and `d_out`'s sponges at their
    /// ends, which `GLOBAL` digests.
    pub const GLOBAL: u64 = 5;
    /// After `GLOBAL`: the statement walk.
    pub const WALK: u64 = 6;
    /// After `ADMIT` of a `NODE`: the child's input, one call.
    pub const CHILD_INPUT: u64 = 7;
    /// After `BOUNDARY`: the hand-off seals the boundary and `glob`.
    pub const BOUNDED: u64 = 8;

    /// After `COMMITMENT` of a memory commitment of `lanes` lanes: its `d_M`
    /// in the hand-off, which `POSITION(f, h)` takes where `lanes` is its
    /// family's `M` shape. Above every other stage.
    pub const fn committed(lanes: usize) -> u64 {
        16 + lanes as u64
    }
}

/// The walk blob's lanes (`docs/spec/recursion.md` §4.2): the stage, the
/// work blob's seal, the hand-off, then two slots for the carried sponges,
/// each its `absorbed` count then its 16 lanes: `A` (the identity's, then
/// the input's and `io`'s) and `G` (the global one). While the strings run,
/// from `ADMIT` to `GLOBAL`, `C` (`d_out`'s) takes `G`'s slot and `G` is
/// parked in the work blob ([`lanes::PARK`]).
pub mod walk {
    use transcript::{RATE, WIDTH};

    pub const STAGE: usize = 0;
    /// `seal(CONTEXT, W)` of the work blob.
    pub const WORK: usize = 1;
    /// `d_M` after `COMMITMENT`; the seal of the boundary and `glob` after
    /// `BOUNDARY`; 0 otherwise.
    pub const HAND: usize = WORK + RATE;
    pub const SP_A: usize = HAND + RATE;
    pub const SP_G: usize = SP_A + 1 + WIDTH;
    /// `C`'s slot, `G`'s while `G` is parked.
    pub const SP_C: usize = SP_G;
    pub const COUNT: usize = SP_G + 1 + WIDTH;
}

/// The work blob's lanes: scalars, then digests, then the three fields over
/// which `G` is parked while the strings run.
pub mod lanes {
    use transcript::{RATE, WIDTH};

    pub const KIND: usize = 0;
    pub const LAYER: usize = 1;
    /// The key's entry pc, which `factors` reads.
    pub const ENTRY: usize = 2;
    /// The counts' total.
    pub const N: usize = 3;
    /// The window families' one height.
    pub const HW: usize = 4;
    /// `ZERO_WINDOWS`' count: the windows'.
    pub const NZERO: usize = 5;
    pub const LEN_IN: usize = 6;
    pub const LEN_OUT: usize = 7;
    /// Windows the window walk has still to absorb.
    pub const W_LEFT: usize = 8;
    /// The statement walk's next position.
    pub const POS: usize = 9;
    /// The current family's next shard index.
    pub const INDEX: usize = 10;
    /// The current family's shards left.
    pub const REMAINING: usize = 11;
    /// The last family's statement rank, 0 before the first.
    pub const RANK: usize = 12;
    pub const CUR_F: usize = 13;
    pub const CUR_H: usize = 14;
    /// The current family's `log h` and the lanes of its memory
    /// commitments, from its key table entry: what the one `POSITION` of
    /// the families the key table holds takes for its constants.
    pub const CUR_V: usize = 15;
    pub const CUR_L: usize = 16;
    pub const CUR_DS: usize = 17;
    /// `INIT_TEARDOWN`'s and `ZERO_WINDOWS`' `d_S`, which statement order
    /// reads first and the key table does not hold.
    pub const DS_INIT: usize = CUR_DS + RATE;
    pub const DS_ZERO: usize = DS_INIT + RATE;
    pub const D_IN: usize = DS_ZERO + RATE;
    pub const IDENTITY: usize = D_IN + RATE;
    pub const H_STAR: usize = IDENTITY + RATE;
    /// The header chain, produced and consumed.
    pub const HEAD_P: usize = H_STAR + RATE;
    pub const HEAD_C: usize = HEAD_P + RATE;
    /// The key table chain, produced and consumed.
    pub const KEYS_P: usize = HEAD_C + RATE;
    pub const KEYS_C: usize = KEYS_P + RATE;
    /// The circuit digests' chain.
    pub const CIRC: usize = KEYS_C + RATE;
    /// The last window absorbed, 0 before the first.
    pub const W_LAST: usize = CIRC + RATE;
    pub const IO: usize = W_LAST + 1;
    pub const D_OUT: usize = IO + RATE;
    pub const COUNT: usize = D_OUT + RATE;

    /// Where `G` is parked from `ADMIT` to `GLOBAL`, its position then its
    /// 16 lanes (`docs/spec/recursion.md` §4.2): over `W_LAST`, `IO` and
    /// `D_OUT`, which nothing reads then, the window walk being over and
    /// `GLOBAL` writing `io` and `d_out` once it has taken `G` back.
    pub const PARK: usize = W_LAST;
    const _: () = assert!(PARK + 1 + WIDTH == COUNT);
}

use lanes as w;

/// The walk blob's lane count.
pub const WALK_LANES: usize = walk::COUNT;
/// The work blob's lane count.
pub const WORK_LANES: usize = w::COUNT;
/// The boundary's scalars, `BOUNDARY`'s data.
pub const BOUNDARY_LANES: usize = 95;
/// The hand-off `BOUNDARY` seals: the boundary's scalars, then `glob`'s six
/// values, two lanes each.
pub const HAND_LANES: usize = BOUNDARY_LANES + 12;
/// A key table entry, `(f, h, v, ℓ, d_S, count)` (`docs/spec/recursion.md`
/// §4.2 item 3): `FAMILY`'s data.
pub const ENTRY_LANES: usize = 4 + RATE + 1;

/// Whether `f` is a window family (`docs/spec/recursion.md` §4.2 item 6):
/// `INIT_TEARDOWN`, `ZERO_WINDOWS`, `PUBLIC_INPUT`, `PUBLIC_OUTPUT` or
/// `ADVICE_WINDOWS`, whose shards' windows their family fixes. Each has its
/// `POSITION(f, h)`; every other family's shards run one `POSITION`.
pub fn is_window(f: u32) -> bool {
    (family::INIT_TEARDOWN..=family::ADVICE_WINDOWS).contains(&f)
}

/// Whether `f`'s entry is kept in the work blob, not the key table:
/// `INIT_TEARDOWN` and `ZERO_WINDOWS`, which statement order reads first.
/// Each has its `FAMILY(f)`; every other family runs one `FAMILY`.
pub fn is_kept(f: u32) -> bool {
    f == family::INIT_TEARDOWN || f == family::ZERO_WINDOWS
}

/// Whether the walk blob's stage is one the strings run in, from `ADMIT` to
/// `GLOBAL`: `G` parked in the work blob, `C` in its slot.
pub fn parked(walk: &[Fp]) -> bool {
    [
        stage::INPUT,
        stage::OUTPUT,
        stage::GLOBAL,
        stage::CHILD_INPUT,
    ]
    .contains(&walk[walk::STAGE].to_u64())
}

/// Where a call's blobs and data lie past `R`: the walk blob, then a walk
/// blob program's data or a body's work blob, then a body's data.
const WALK_AT: u32 = LANE_BYTES * Record::<()>::LANES as u32;
const PAST_WALK: u32 = WALK_AT + LANE_BYTES * WALK_LANES as u32;
const PAST_WORK: u32 = PAST_WALK + LANE_BYTES * WORK_LANES as u32;

/// A blob's lanes as values.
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
        self.0[at..at + RATE].copy_from_slice(d);
    }
}

/// The `absorbed` count of the sponge carried at `slot` of a walk blob's
/// lanes: what the plan reads to pick a walk program's variant.
pub fn position(walk: &[Fp], slot: usize) -> u8 {
    u8::try_from(walk[slot].to_u64()).expect("a carried position is at most 8")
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
/// `INIT_TEARDOWN`, `ZERO_WINDOWS`, then every other family ascending, at
/// `f + 3`. Ranks start at 1, so the walk's first family follows rank 0.
pub fn rank(f: u32) -> u64 {
    match f {
        family::INIT_TEARDOWN => 1,
        family::ZERO_WINDOWS => 2,
        f => u64::from(f) + KEYED_RANK,
    }
}

/// What a family the key table holds adds to its id for its rank: the one
/// `FAMILY` computes it from the entry's `f`.
const KEYED_RANK: u64 = 3;

// The window families are consecutive ids, so `HEADER` finds them at one
// index the advice gives.
const _: () = assert!(
    family::ZERO_WINDOWS == family::INIT_TEARDOWN + 1
        && family::PUBLIC_INPUT == family::INIT_TEARDOWN + 2
        && family::PUBLIC_OUTPUT == family::INIT_TEARDOWN + 3
        && family::ADVICE_WINDOWS == family::INIT_TEARDOWN + 4
);

/// The program's place in the ledger: its addresses and the context `k` it
/// opens. Only `HEADER` and `STATEMENT_END` read `k`; every other program
/// takes the ledger alone.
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
/// empty once `STATEMENT_END` cleared it; the work blob, where the program
/// rewrote it; the hand-off `BOUNDARY` sealed in the walk blob, whose lanes
/// ride beside it; and the context `STATEMENT_END` sealed into `ctx_k`. The
/// plan lays them out for the next call; the native run reads them here.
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
/// seals, its stage `stage` where given.
fn resume_walk<B: Builder>(b: &mut B, ledger: &Ledger, stage: Option<u64>) -> Call<B::V> {
    let e = enter(b, ledger);
    opening(b, e.record.phase);
    let walk = Lanes(held(b, WALK_AT, WALK_LANES, seal::CONTEXT, &e.record.batch));
    if let Some(s) = stage {
        assert_is(b, walk.get(walk::STAGE), s, ORDER);
    }
    Call {
        record: e.record,
        anchor: e.anchor,
        walk,
        work: None,
    }
}

/// [`resume_walk`], then the work blob the walk blob seals: a body's entry.
fn resume_body<B: Builder>(b: &mut B, ledger: &Ledger, stage: Option<u64>) -> Call<B::V> {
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

/// The sponge carried at `slot`, for its digest alone: its state as it lies,
/// its position read nowhere. A digest permutes the state and squeezes
/// (`docs/spec/transcript.md` §2), where the position names only where the
/// next lane would go (`docs/spec/recursion.md` §3.5).
fn ended<B: Builder>(b: &mut B, walk: &Lanes<B::V>, slot: usize) -> B::Sponge {
    let lanes: [B::V; WIDTH] = core::array::from_fn(|j| walk.get(slot + 1 + j));
    b.restore(&Saved {
        lanes,
        absorbed: RATE as u8,
        squeezed: RATE as u8,
    })
}

/// Carries `sp` at `slot`: its position, then its lanes.
fn park<B: Builder>(b: &mut B, walk: &mut Lanes<B::V>, slot: usize, sp: B::Sponge) {
    let saved = b.save(sp);
    assert_eq!(
        saved.squeezed, RATE as u8,
        "a carried sponge is between absorbs"
    );
    let p = b.base(saved.absorbed.into());
    walk.set(slot, p);
    for (j, &x) in saved.lanes.iter().enumerate() {
        walk.set(slot + 1 + j, x);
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

// -- HEADER ---------------------------------------------------------------------

/// `HEADER(k, m)` of a `BASE` statement over `m` config families. Its data:
///
/// ```text
/// exit_status, j0 (INIT_TEARDOWN's index in the config), f[m], h[m],
/// bytecode_size_words, entry_pc, count[m], len_in, len_out
/// ```
///
/// Steps 0 and 2, the counts' total and the statement's rows (§4.2 item 1);
/// identity messages 1–3; G1–G3 and G4's frame; the header chain over each
/// `(f, h, count)`. `ctx_k`
/// must be closed, `R.batch` 0 and the phase `IDLE`; it enters `OPEN_k`, the
/// walk blob in `R.batch`.
///
/// A `NODE`'s data is a `BASE`'s then the child's layer, which G1 absorbs
/// where a base block has 0 and the context keeps; its strings' lengths are
/// held to a node input's and a node journal's ([`CHILD_STRINGS`]).
/// [`child_input`] holds the layer to the input's.
pub fn header<B: Builder>(b: &mut B, fr: &Frame, kind: u64, m: usize) -> Left<B::V> {
    assert!(
        kind == BASE || (kind == NODE && fr.ctx == 0),
        "a child's block opens into ctx0"
    );
    let e = enter(b, &fr.ledger);
    assert_is(b, e.record.phase, phase::IDLE, ORDER);
    for &x in e.record.ctx[fr.ctx].iter().chain(&e.record.batch) {
        b.assert_zero(x, ORDER);
    }
    let mut cur = Cursor(WALK_AT);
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
    let mut work = Lanes(vec![z; WORK_LANES]);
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
    let mut walk = Lanes(vec![z; WALK_LANES]);
    set_stage(b, &mut walk, stage::WINDOWS);
    park(b, &mut walk, walk::SP_A, id);
    park(b, &mut walk, walk::SP_G, g);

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

// -- WINDOW ---------------------------------------------------------------------

/// `WINDOW(n)`, a piece of the window walk: `n` window ids, the global sponge
/// at `g_at`. Each id is one of the `count(ZERO_WINDOWS)` the header named,
/// strictly above the last, below `2^29/h`; G4 absorbs it and the header
/// chain extends with it.
pub fn window<B: Builder>(b: &mut B, ledger: &Ledger, n: usize, g_at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, Some(stage::WINDOWS));
    let ids = b.load(Cursor(PAST_WORK).take(n), n);
    let (walk, work) = call.parts();
    let mut g = resume(b, walk, walk::SP_G, g_at);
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
    park(b, walk, walk::SP_G, g);
    finish(b, ledger, call)
}

// -- IDENTITY and ADMIT ---------------------------------------------------------

/// `IDENTITY(f, h)`, the next config family's call, the identity sponge at
/// `at`. Its data: the family's count, then its setup commitment's payloads.
///
/// It consumes the family's header entry `(f, h, count)`; absorbs the setup
/// commitment as message 4 and takes its digest `d_S`; keeps `d_S` for
/// `INIT_TEARDOWN` and `ZERO_WINDOWS` and extends the key table with
/// `(f, h, v, ℓ, d_S, count)` for every other family, `v = log h` and `ℓ` its
/// memory commitments' lanes, constants which the one `FAMILY` and
/// `POSITION` of those families take from the entry; and extends the circuit
/// chain with the family's circuit digest, a constant.
pub fn identity<B: Builder>(b: &mut B, ledger: &Ledger, c: &Circuit, at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, None);
    let (walk, work) = call.parts();
    // The first call ends the window walk, which must have absorbed every id.
    let s = walk.get(walk::STAGE);
    let (s1, s2) = (b.base(stage::WINDOWS), b.base(stage::IDENTITY));
    let (d1, d2) = (b.sub(s, s1), b.sub(s, s2));
    let either = b.mul(d1, d2);
    b.assert_zero(either, ORDER);
    b.assert_zero(work.get(w::W_LEFT), WINDOW_COUNT);
    walk.set(walk::STAGE, s2);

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
    match c.family {
        family::INIT_TEARDOWN => work.set_digest(w::DS_INIT, &d_s),
        family::ZERO_WINDOWS => work.set_digest(w::DS_ZERO, &d_s),
        _ => {
            let v = b.base(c.height.trailing_zeros().into());
            let l = b.base(c.memory_lanes as u64);
            let mut entry = vec![f, h, v, l];
            entry.extend_from_slice(&d_s);
            entry.push(count);
            debug_assert_eq!(entry.len(), ENTRY_LANES);
            let keys = link(b, seal::KEY, &work.digest(w::KEYS_P), &entry);
            work.set_digest(w::KEYS_P, &keys);
        }
    }
    let digest: Vec<B::V> = c.digest.iter().map(|x| b.base(x.to_u64())).collect();
    let circ = link(b, seal::LIST, &work.digest(w::CIRC), &digest);
    work.set_digest(w::CIRC, &circ);
    park(b, walk, walk::SP_A, id);
    finish(b, ledger, call)
}

/// `ADMIT(m)` of a `BASE` statement over `m` config families, the identity
/// sponge at `at`. Its data: the node blob, then the admitted list (`count`
/// and 16 identities), a lane index a slot, and the `m` circuit digests.
///
/// It absorbs the circuit digests as message 5, held to the circuit chain the
/// `IDENTITY` calls extended with their constants, and takes
/// `identity = digest()`; holds the admitted list to the node blob's `fam`;
/// and asserts `identity` none of its 16 slots: at the lane the advice names
/// a slot, the difference has an inverse. It then parks `G` in the work blob
/// and begins the strings' sponges, `C` in `G`'s slot.
///
/// `ADMIT(m, NODE)`, of a context `HEADER` opened as `NODE`, reads one hint
/// for the 16, the slot the identity is at, and asserts each of its lanes
/// the slot's and the slot below `count` ([`NOT_ADMITTED`]); the input is
/// then [`child_input`]'s.
pub fn admit<B: Builder>(b: &mut B, ledger: &Ledger, kind: u64, m: usize, at: u8) -> Left<B::V> {
    assert!(kind == BASE || kind == NODE, "a context is BASE or NODE");
    let mut call = resume_body(b, ledger, Some(stage::IDENTITY));
    let sealed = call.record.node;
    let mut cur = Cursor(PAST_WORK);
    let node = held(b, cur.offset(), NODE_LANES, seal::NODE, &sealed);
    cur.take(NODE_LANES);
    let fam = &node[NODE_FAM..NODE_FAM + RATE];
    let list = b.load(cur.take(1 + 8 * 16), 1 + 8 * 16);
    let nh = match kind {
        BASE => FAM_MAX,
        _ => 1,
    };
    let hints = b.hint(cur.take(nh), nh);
    let digests = b.load(cur.take(RATE * m), RATE * m);
    let (walk, work) = call.parts();
    assert_is(b, work.get(w::KIND), kind, ORDER);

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

    // G is parked in the work blob while the strings run, and C takes its
    // slot (`docs/spec/recursion.md` §4.2).
    for j in 0..=WIDTH {
        work.set(w::PARK + j, walk.get(walk::SP_G + j));
    }
    let mut input = b.fresh();
    b.begin(
        &mut input,
        tags::PUBLIC_INPUT_STREAM,
        Lane::Base(work.get(w::LEN_IN)),
    );
    park(b, walk, walk::SP_A, input);
    let mut output = b.fresh();
    b.begin(
        &mut output,
        tags::PUBLIC_OUTPUT_STREAM,
        Lane::Base(work.get(w::LEN_OUT)),
    );
    park(b, walk, walk::SP_C, output);
    let next = match kind {
        BASE => stage::INPUT,
        _ => stage::CHILD_INPUT,
    };
    set_stage(b, walk, next);
    finish(b, ledger, call)
}

// -- STRING ---------------------------------------------------------------------

/// A piece of the input: `n` lanes of 7 bytes, absorbed where they lie into
/// the input's sponge at `at`. A bulk piece reads the walk blob alone. The
/// last piece is a body: it takes `d_in` and begins the output's message in
/// the same sponge, which becomes `io`'s.
pub fn string_in<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    n: usize,
    at: u8,
    last: bool,
) -> Left<B::V> {
    if !last {
        let mut call = resume_walk(b, ledger, Some(stage::INPUT));
        let mut sp = resume(b, &call.walk, walk::SP_A, at);
        b.absorb_ram(&mut sp, Cursor(PAST_WALK).take(n), n);
        park(b, &mut call.walk, walk::SP_A, sp);
        return finish(b, ledger, call);
    }
    let mut call = resume_body(b, ledger, Some(stage::INPUT));
    let (walk, work) = call.parts();
    let mut sp = resume(b, walk, walk::SP_A, at);
    b.absorb_ram(&mut sp, Cursor(PAST_WORK).take(n), n);
    input_ended(b, walk, work, sp);
    finish(b, ledger, call)
}

/// The input's sponge `sp` past its last lane: `d_in` taken, and the
/// output's message begun in the same sponge, which becomes `io`'s.
fn input_ended<B: Builder>(
    b: &mut B,
    walk: &mut Lanes<B::V>,
    work: &mut Lanes<B::V>,
    sp: B::Sponge,
) {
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
    park(b, walk, walk::SP_A, io);
    set_stage(b, walk, stage::OUTPUT);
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
pub fn child_input<B: Builder>(b: &mut B, ledger: &Ledger, at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, Some(stage::CHILD_INPUT));
    let sealed = call.record.node;
    let mut cur = Cursor(PAST_WORK);
    let node = held(b, cur.offset(), NODE_LANES, seal::NODE, &sealed);
    cur.take(NODE_LANES);
    let ws = b.load(cur.take(INPUT_WORDS), INPUT_WORDS);
    let (walk, work) = call.parts();

    // The lanes, absorbed: the packed words', then the count's high bytes.
    let mut lit = Literals::new();
    let lanes = pack(b, &mut lit, &ws, CHILD_INPUT);
    let mut lanes = base_lanes(&lanes);
    lanes.push(Lane::Const(Fp::ZERO));
    debug_assert_eq!(lanes.len(), NODE_INPUT_BYTES.div_ceil(7));
    let mut sp = resume(b, walk, walk::SP_A, at);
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

    input_ended(b, walk, work, sp);
    finish(b, ledger, call)
}

/// A piece of the output, the walk blob alone: `n` lanes of 7 bytes into
/// `io`'s sponge at `at` and `d_out`'s at `out_at`. The last piece leaves
/// both where they end, for [`global`] to digest; an empty last piece
/// touches neither and is at no position.
pub fn string_out<B: Builder>(
    b: &mut B,
    ledger: &Ledger,
    n: usize,
    at: u8,
    out_at: u8,
    last: bool,
) -> Left<B::V> {
    assert!(n > 0 || last, "a bulk piece has lanes");
    let mut call = resume_walk(b, ledger, Some(stage::OUTPUT));
    let walk = &mut call.walk;
    if n > 0 {
        let mut io = resume(b, walk, walk::SP_A, at);
        let mut out = resume(b, walk, walk::SP_C, out_at);
        let lanes = b.absorb_load(&mut io, Cursor(PAST_WALK).take(n), n);
        b.absorb(&mut out, &base_lanes(&lanes));
        park(b, walk, walk::SP_A, io);
        park(b, walk, walk::SP_C, out);
    }
    if last {
        set_stage(b, walk, stage::GLOBAL);
    }
    finish(b, ledger, call)
}

// -- GLOBAL ---------------------------------------------------------------------

/// `GLOBAL`, the global sponge at `g_at`: `io` and `d_out`, the digests of
/// the sponges the output's last piece left, wherever they end; then `G`
/// taken back from the work blob, where it was parked, into its slot, and
/// `io` and `d_out` written over it; then G5, the identity, and G6, `io`.
pub fn global<B: Builder>(b: &mut B, ledger: &Ledger, g_at: u8) -> Left<B::V> {
    let mut call = resume_body(b, ledger, Some(stage::GLOBAL));
    let (walk, work) = call.parts();
    let sp = ended(b, walk, walk::SP_A);
    let io = b.digest(sp);
    let sp = ended(b, walk, walk::SP_C);
    let d_out = b.digest(sp);
    let mut g = resume(b, work, w::PARK, g_at);
    clear(b, work, w::PARK);
    work.set_digest(w::IO, &io);
    work.set_digest(w::D_OUT, &d_out);
    clear(b, walk, walk::SP_A);
    b.append_scalars(&mut g, tags::PROGRAM_IDENTITY, &work.digest(w::IDENTITY));
    b.append_scalars(&mut g, tags::PUBLIC_INPUTS, &io);
    park(b, walk, walk::SP_G, g);
    set_stage(b, walk, stage::WALK);
    finish(b, ledger, call)
}

// -- the statement walk -----------------------------------------------------------

/// The `FAMILY` program family `f`'s call runs (`docs/spec/recursion.md`
/// §4.2 item 6): [`family_kept`] for `INIT_TEARDOWN` and `ZERO_WINDOWS`, and
/// for every other family [`family_keyed`], one program, which reads `f`
/// from its key table entry.
pub fn family<B: Builder>(b: &mut B, ledger: &Ledger, f: u32) -> Left<B::V> {
    match is_kept(f) {
        true => family_kept(b, ledger, f),
        false => family_keyed(b, ledger),
    }
}

/// The checks every `FAMILY` makes as it starts family rank `r`: the last
/// family's count used up, `r` past its rank.
fn next_family<B: Builder>(b: &mut B, work: &mut Lanes<B::V>, r: B::V) {
    b.assert_zero(work.get(w::REMAINING), COUNT_UNUSED);
    let step = b.sub(r, work.get(w::RANK));
    decrement(b, step, FAMILY_ORDER);
    work.set(w::RANK, r);
}

/// `FAMILY(f)` of `INIT_TEARDOWN` or `ZERO_WINDOWS`, the statement walk's next
/// family: the last family's count is used up and `f` follows it in
/// statement order; it takes the entry the work blob kept, at the window
/// families' height, its count 1 or `count(ZERO_WINDOWS)`.
pub fn family_kept<B: Builder>(b: &mut B, ledger: &Ledger, f: u32) -> Left<B::V> {
    assert!(is_kept(f), "FAMILY(f) is INIT_TEARDOWN's or ZERO_WINDOWS'");
    let mut call = resume_body(b, ledger, Some(stage::WALK));
    let (_, work) = call.parts();
    let r = b.base(rank(f));
    next_family(b, work, r);
    let (d_s, count) = match f {
        family::INIT_TEARDOWN => (work.digest(w::DS_INIT), b.one()),
        _ => (work.digest(w::DS_ZERO), work.get(w::NZERO)),
    };
    let fv = b.base(f.into());
    work.set(w::CUR_F, fv);
    work.set(w::CUR_H, work.get(w::HW));
    work.set_digest(w::CUR_DS, &d_s);
    work.set(w::REMAINING, count);
    let z = b.zero();
    work.set(w::INDEX, z);
    finish(b, ledger, call)
}

/// `FAMILY`, one program for every family the key table holds: the
/// statement walk's next family, its data the key table's next entry,
/// `[f, h, v, ℓ, d_S, count]`. The last family's count is used up and `f`,
/// at rank `f + 3`, follows it in statement order. The entry extends the
/// consumed key table chain, which `STATEMENT_END` holds to the one the
/// `IDENTITY` calls produced, so each of its lanes is one `IDENTITY(f, h)`
/// made of its constants, or computed.
pub fn family_keyed<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let mut call = resume_body(b, ledger, Some(stage::WALK));
    let e = b.load(Cursor(PAST_WORK).take(ENTRY_LANES), ENTRY_LANES);
    let (_, work) = call.parts();
    let past = b.base(KEYED_RANK);
    let r = b.add(e[0], past);
    next_family(b, work, r);
    let keys = link(b, seal::KEY, &work.digest(w::KEYS_C), &e);
    work.set_digest(w::KEYS_C, &keys);
    work.set(w::CUR_F, e[0]);
    work.set(w::CUR_H, e[1]);
    work.set(w::CUR_V, e[2]);
    work.set(w::CUR_L, e[3]);
    work.set_digest(w::CUR_DS, &core::array::from_fn(|j| e[4 + j]));
    work.set(w::REMAINING, e[4 + RATE]);
    let z = b.zero();
    work.set(w::INDEX, z);
    finish(b, ledger, call)
}

/// `COMMITMENT(ℓ)`, the walk blob alone, the global sponge at `g_at`: the
/// next statement shard's memory commitment, its `ℓ` lanes the data,
/// absorbed (G6a) and digested into `d_M`, which the hand-off holds for the
/// `POSITION` after it; the stage `COMMITTED(ℓ)` names `ℓ`.
pub fn commitment<B: Builder>(b: &mut B, ledger: &Ledger, lanes: usize, g_at: u8) -> Left<B::V> {
    let mut call = resume_walk(b, ledger, Some(stage::WALK));
    let walk = &mut call.walk;
    let mut g = resume(b, walk, walk::SP_G, g_at);
    let payload = b.append_load(
        &mut g,
        tags::MEMORY_COMMITMENT,
        Cursor(PAST_WALK).take(lanes),
        lanes,
    );
    let mut sp = b.fresh();
    b.append_scalars(&mut sp, tags::MEMORY_COMMITMENT, &payload);
    let d_m = b.digest(sp);
    walk.set_digest(walk::HAND, &d_m);
    park(b, walk, walk::SP_G, g);
    set_stage(b, walk, stage::committed(lanes));
    finish(b, ledger, call)
}

/// The `POSITION` program a shard of `c`'s family runs
/// (`docs/spec/recursion.md` §4.2 item 6): [`position_window`], one a
/// `(f, h)`, for a window family, whose window its family fixes, and for
/// every other family [`position_keyed`], one program, which takes the
/// family's constants from its key table entry.
pub fn position_shard<B: Builder>(b: &mut B, ledger: &Ledger, c: &Circuit) -> Left<B::V> {
    match is_window(c.family) {
        true => position_window(b, ledger, c),
        false => position_keyed(b, ledger),
    }
}

/// What a `POSITION` call starts from: the hand-off's `d_M`, the hand-off
/// cleared and the stage back to the walk's.
fn take_commitment<B: Builder>(b: &mut B, walk: &mut Lanes<B::V>) -> Digest<B::V> {
    let d_m = walk.digest(walk::HAND);
    let z = zeros(b);
    walk.set_digest(walk::HAND, &z);
    set_stage(b, walk, stage::WALK);
    d_m
}

/// A `POSITION` call's shard, `[f, v, window]` its family, `log h` and
/// window, with its `d_M` and roots: `h_star` extended with its record
/// (`docs/spec/proof.md` §10.1), the walk's position and the family's index
/// moved on, `remaining` the family's shards left.
fn shard_record<B: Builder>(
    b: &mut B,
    work: &mut Lanes<B::V>,
    [f, v, window]: [B::V; 3],
    d_m: &Digest<B::V>,
    roots: &[B::V],
    remaining: B::V,
) {
    let index = work.get(w::INDEX);
    let mut record = vec![work.get(w::POS), f, v, index, window];
    record.extend_from_slice(d_m);
    record.extend_from_slice(&work.digest(w::CUR_DS));
    record.extend_from_slice(roots);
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
}

/// `POSITION(f, h)` of a window family: one statement shard of the current
/// family, after the `COMMITMENT` of a commitment of the `M` shape of
/// `(f, h)`, whose `d_M` it takes from the hand-off. Its data: the two
/// roots, and for `ZERO_WINDOWS` the window id, the header chain's next.
/// `h_star` extends with the position's record (`docs/spec/proof.md`
/// §10.1), its window the family's.
pub fn position_window<B: Builder>(b: &mut B, ledger: &Ledger, c: &Circuit) -> Left<B::V> {
    assert!(is_window(c.family), "POSITION(f, h) is a window family's");
    let mut call = resume_body(b, ledger, Some(stage::committed(c.memory_lanes)));
    let mut cur = Cursor(PAST_WORK);
    let (walk, work) = call.parts();
    let d_m = take_commitment(b, walk);
    assert_is(b, work.get(w::CUR_F), c.family.into(), ORDER);
    assert_is(b, work.get(w::CUR_H), c.height.into(), ORDER);
    let remaining = decrement(b, work.get(w::REMAINING), COUNT_PAST);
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
    let f = b.base(c.family.into());
    let v = b.base(c.height.trailing_zeros().into());
    shard_record(b, work, [f, v, window], &d_m, &roots, remaining);
    finish(b, ledger, call)
}

/// `POSITION`, one program for every family but the window families: one
/// statement shard of the current family, after the `COMMITMENT` of a
/// commitment of its `M` shape, `ℓ` lanes, whose `d_M` it takes from the
/// hand-off. Its data: the two roots. The family's id, `v` and `ℓ` are its
/// key table entry's, which `FAMILY` left in the work blob: the stage is
/// `COMMITTED(ℓ)`, the family no window family, whose windows the record
/// would not carry, and the record's window 0 (`docs/spec/proof.md` §10.1).
pub fn position_keyed<B: Builder>(b: &mut B, ledger: &Ledger) -> Left<B::V> {
    let mut call = resume_body(b, ledger, None);
    let mut cur = Cursor(PAST_WORK);
    let (walk, work) = call.parts();
    let committed = b.base(stage::committed(0));
    let s = b.add(work.get(w::CUR_L), committed);
    b.assert_eq(walk.get(walk::STAGE), s, ORDER);
    let d_m = take_commitment(b, walk);
    // No window family: the product of the differences has an inverse.
    let f = work.get(w::CUR_F);
    let mut product = None;
    for t in family::INIT_TEARDOWN..=family::ADVICE_WINDOWS {
        let k = b.base(t.into());
        let d = b.sub(f, k);
        product = Some(match product {
            None => d,
            Some(p) => b.mul(p, d),
        });
    }
    b.inv(product.expect("five window families"), ORDER);
    let remaining = decrement(b, work.get(w::REMAINING), COUNT_PAST);
    let roots = b.load(cur.take(4), 4);
    let window = b.zero();
    let v = work.get(w::CUR_V);
    shard_record(b, work, [f, v, window], &d_m, &roots, remaining);
    finish(b, ledger, call)
}

// -- BOUNDARY and STATEMENT_END -----------------------------------------------------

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

/// `BOUNDARY`, the walk blob alone, the global sponge at `g_at`. Its data:
/// the boundary's 95 scalars.
///
/// G7 absorbs the boundary; G8 and G9 draw the five memory challenges and
/// the digest, `glob`. The global sponge ends, and the hand-off seals the
/// boundary and `glob`, whose lanes ride beside the walk blob into
/// `STATEMENT_END`.
pub fn boundary<B: Builder>(b: &mut B, ledger: &Ledger, g_at: u8) -> Left<B::V> {
    let mut call = resume_walk(b, ledger, Some(stage::WALK));
    let walk = &mut call.walk;
    let mut g = resume(b, walk, walk::SP_G, g_at);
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
    clear(b, walk, walk::SP_G);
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

/// `STATEMENT_END(k)`, in the phase `OPEN_k`, after `BOUNDARY`. Its data: the
/// hand-off, held to the walk blob's.
///
/// The walk covered `n` positions and every family, and the chains are
/// equal; the boundary's timestamps are below `2^38` and its `x10` low word
/// is 0 (10b); `factors` the boundary's. §4.1's context, its cursor at
/// `(0, h_0)` and its products 1, is sealed into `ctx_k`, still closed;
/// `R.batch` is cleared, and the phase is `IDLE`.
pub fn statement_end<B: Builder>(b: &mut B, fr: &Frame) -> Left<B::V> {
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
    for &x in &e.record.ctx[fr.ctx] {
        b.assert_zero(x, ORDER);
    }
    b.assert_zero(work.get(w::REMAINING), COUNT_UNUSED);
    b.assert_eq(work.get(w::POS), work.get(w::N), WALK);
    b.assert_all_eq(&work.digest(w::HEAD_P), &work.digest(w::HEAD_C), WALK);
    b.assert_all_eq(&work.digest(w::KEYS_P), &work.digest(w::KEYS_C), WALK);

    for &t in &bnd[..33] {
        b.bound(t, 38, TIMESTAMP);
    }
    b.assert_zero(bnd[33 + 9], EXIT_LOW);
    let mem: [B::V; 5] = core::array::from_fn(|j| glob[j]);
    let (w_b, r_b) = factors(b, &mem, work.get(w::ENTRY), &bnd);

    let (z, one) = (b.zero(), b.one());
    let context = Context {
        kind: work.get(w::KIND),
        layer: work.get(w::LAYER),
        identity: work.digest(w::IDENTITY),
        io: work.digest(w::IO),
        glob,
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
