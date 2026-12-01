//! The memory argument's circuits, as data: the frame layout every execution
//! family's memory subtree follows, the tuple and leaf gates, the gadgets, the
//! window artifacts, and the construction-time rules a memory artifact is held
//! to beside `validate`.
//!
//! `docs/spec/memory.md` specifies it: §1 the tuple, §2 the frame and its
//! gadgets, §3.3 the window artifacts, §7 the obligations, §8 the rules. Every
//! formula, layout, order and name here is that page's.
//!
//! A family's frame holds only the queries its instructions can make, so `w`
//! below is `frame_queries(family).len()`, never 8.
//!
//! ```text
//! frame      M[0] cycle; M[1 + 5s + f] the query at slot s, field f;
//!            M[1 + 5w + 2r], M[2 + 5w + 2r] the r-th register query's high words;
//!            W[s] <q>_gap_hi; W[w] rd_inv, W[w+1] rd_is_zero,
//!            W[w+2] rd_selected, W[w+3] rd_selected_hi
//! compact    W[2s] <q>_gap_c0, W[2s+1] <q>_gap_c1, the x0 gadget's four at
//!            W[2w .. 2w+4] (FrameForm::Compact, `ADD_SUB_LUI_AUIPC` at 2^16)
//! list 0     L{1}[0..w] read_<q>, then 1s to a power of two; likewise write_<q>;
//!            enforcing: w booleanity, the pc step, two write-backs per
//!            read-only query, 5 x0
//! lists 1-k  L{k+1}[j] = L{k}[2j]·L{k}[2j+1], halving the width to 2
//!
//! windows    M[0] teardown_ts, M[1] teardown_value, V[row];
//!            INIT_TEARDOWN adds S[0] init_value and V[ram_live],
//!            PUBLIC_INPUT and ADVICE_WINDOWS add M[2] init_value
//! list 0     L{1}[0] teardown (read side), L{1}[1] init (write side)
//!
//! both       then trace_vars halving lists; outputs [read_root, write_root]
//! ```

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use constants::{address_space, challenge_slot, family, lookup_channel, memory};
use field::Fp;

use crate::build;
use crate::gadgets;
use crate::lookup;
use crate::{CircuitArtifact, Coeff, GateDef, LookupExpr, PolyAddress, VirtualKind};

// ---------------------------------------------------------------------------
// The frame layout
// ---------------------------------------------------------------------------

/// `M[0]`: the row's cycle. `docs/spec/memory.md` §2.1.
pub const CYCLE: PolyAddress = PolyAddress::Memory(0);

/// A frame query's field: 1 exactly when the row is live and has the query.
pub const FIELD_MASK: u32 = 0;
/// A frame query's field: the address it reads and writes.
pub const FIELD_ADDR: u32 = 1;
/// A frame query's field: the timestamp of the write it reads.
pub const FIELD_READ_TS: u32 = 2;
/// A frame query's field: the value it reads.
pub const FIELD_READ_VALUE: u32 = 3;
/// A frame query's field: the value it writes, at `4·cycle + Δ`. A register
/// query's is its low word, its high word being [`frame_hi`]'s.
pub const FIELD_WRITE_VALUE: u32 = 4;

/// The query table's size: the pc query, then the five roles of
/// `docs/spec/execution-trace.md` §7 in their fixed order. A family's frame
/// holds a *subset* of these — [`frame_queries`] — so this is the table's
/// length, never a frame's width.
///
/// `Row::present` is a `u8` with one bit per role, so it has three spare bits;
/// a ninth role is a schema change.
pub const FRAME_QUERIES: usize = 6;

/// The pc query, which every execution family's frame holds first.
pub const PC: usize = 0;
/// `rs1`; an ecall row's `a7`.
pub const RS1: usize = 1;
/// `rs2`; an ecall row's `a0` — its one argument, the exit status.
pub const RS2: usize = 2;
/// A RAM word at `Δ = 2`: a sub-word load's; `MEM_WORD`'s word at the
/// address, which its stores write; an atomic doubleword's high word.
pub const LOAD: usize = 3;
/// A RAM word at `Δ = 3`: a sub-word store's; `MEM_WORD`'s doubleword high
/// word; an atomic's word at the address.
pub const RAM: usize = 4;

/// Each query's name, which its columns, leaves and obligations are named after.
pub const FRAME_NAMES: [&str; FRAME_QUERIES] = ["pc", "rs1", "rs2", "load", "ram", "rd"];

/// The read-only queries, which write back what they read: `rs1` and `rs2`.
/// A family that reads RAM states what its `load` writes, a doubleword
/// store writing through it (`docs/spec/memory.md` §2.4).
pub const FRAME_READ_ONLY: [usize; 2] = [RS1, RS2];

/// Each query's address space, `constants::address_space`.
pub const FRAME_SPACE: [u8; FRAME_QUERIES] = [
    address_space::PC,
    address_space::REG,
    address_space::REG,
    address_space::RAM,
    address_space::RAM,
    address_space::REG,
];

/// Whether query `q` takes a memory event in address space `space` at in-cycle
/// slot `delta`: the query names that space ([`FRAME_SPACE`]) and that slot
/// ([`FRAME_DELTA`]). This is the one routing rule: `trace`'s frame builder and
/// every test read it rather than the tables.
pub fn frame_query_takes(q: usize, space: u8, delta: u64) -> bool {
    FRAME_DELTA[q] == delta && FRAME_SPACE[q] == space
}

/// Each query's in-cycle slot `Δ`: its write is at `4·cycle + Δ`.
pub const FRAME_DELTA: [u64; FRAME_QUERIES] = [0, 1, 2, 2, 3, 3];

/// Each query's least advance: how many timestamps, at least, its write
/// follows the write it reads. 1, a read strictly preceding its write, for
/// every query but the pc, whose read is the previous row's pc write: its
/// `TS_STEP` puts all four of a row's timestamps after the previous row's, so
/// consecutive rows never interleave. `docs/spec/memory.md` §2.4, §9.
pub const FRAME_MIN_ADVANCE: [u64; FRAME_QUERIES] = [memory::TS_STEP, 1, 1, 1, 1, 1];

/// `M[1 + 5·slot + field]`: one field of the query at `slot` — its position in
/// the family's query list, not its id in [`FRAME_NAMES`]. The two agree only
/// for a family holding every query, and none does.
pub fn frame(slot: usize, field: u32) -> PolyAddress {
    PolyAddress::Memory(1 + 5 * slot as u32 + field)
}

/// The high word of the register query at slot `at` of `queries`: its read,
/// or with `write` its write, `M[1 + 5w + 2r + write]` for the `r`-th register
/// query of the frame. A register is 64 bits as two words; `frame(at,
/// FIELD_READ_VALUE)` and `frame(at, FIELD_WRITE_VALUE)` are the low ones.
/// `docs/spec/memory.md` §2.1.
///
/// Panics if the query at `at` is not a register query.
pub fn frame_hi(queries: &[usize], at: usize, write: bool) -> PolyAddress {
    assert_eq!(
        FRAME_SPACE[queries[at]],
        address_space::REG,
        "frame_hi: {} is not a register query, so it has no high word",
        FRAME_NAMES[queries[at]]
    );
    let rank = queries[..at]
        .iter()
        .filter(|&&q| FRAME_SPACE[q] == address_space::REG)
        .count();
    PolyAddress::Memory(1 + 5 * queries.len() as u32 + 2 * rank as u32 + write as u32)
}

/// How a frame bounds its timestamp gaps, `docs/spec/memory.md` §2.4. Every
/// execution family's circuit carries one form: the registry chooses it
/// (`crate::frame_form`), and every builder of a frame's columns is told it,
/// never left to infer it from a height.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FrameForm {
    /// Two 19-bit `TIMESTAMP` chunks a gap: `W[s] <q>_gap_hi`, and the
    /// obligations `gap_hi_<q>` and `gap_lo_<q>`.
    #[default]
    Standard,
    /// Two `RANGE16` chunks a gap, the top one also scaled: `W[2s]
    /// <q>_gap_c0` and `W[2s + 1] <q>_gap_c1`, and the four obligations
    /// `gap_c0_<q>`, `gap_c1_<q>`, `gap_top_<q>` and `gap_lo_<q>`, where
    /// `TIMESTAMP`'s table, `2^19` rows, does not fit. `ADD_SUB_LUI_AUIPC`'s
    /// at `constants::family::ADD_SUB_COMPACT_HEIGHT`, and no other circuit's.
    Compact,
}

impl FrameForm {
    /// The frame's gap columns over `width` queries, `W[0 .. gap_columns)`:
    /// `w`, or `2w` in the compact frame. The x0 gadget's four follow them.
    pub fn gap_columns(self, width: usize) -> usize {
        match self {
            FrameForm::Standard => width,
            FrameForm::Compact => 2 * width,
        }
    }

    /// The gap obligations each query carries: 2, or 4 in the compact frame.
    pub fn gap_obligations(self) -> usize {
        match self {
            FrameForm::Standard => 2,
            FrameForm::Compact => 4,
        }
    }

    /// The channel the frame's gap obligations are on.
    pub fn gap_channel(self) -> u32 {
        match self {
            FrameForm::Standard => lookup_channel::TIMESTAMP,
            FrameForm::Compact => lookup_channel::RANGE16,
        }
    }
}

/// `W[slot]`: the high chunk of a query's timestamp gap, `gap >> 19`.
pub fn gap_hi(slot: usize) -> PolyAddress {
    PolyAddress::Witness(slot as u32)
}

/// `W[2·slot]`: the compact frame's low chunk of a query's timestamp gap,
/// `⌊gap/2^16⌋ mod 2^16`.
pub fn gap_c0(slot: usize) -> PolyAddress {
    PolyAddress::Witness(2 * slot as u32)
}

/// `W[2·slot + 1]`: the compact frame's top chunk of a query's timestamp
/// gap, `⌊gap/2^32⌋`, below `2^6`.
pub fn gap_c1(slot: usize) -> PolyAddress {
    PolyAddress::Witness(2 * slot as u32 + 1)
}

/// `W[width]`: the inverse of `rd`'s address, 0 where it has none. The x0
/// gadget's three witness columns follow a frame's `width` gap columns,
/// [`FrameForm::gap_columns`] of its queries.
pub fn rd_inv(width: usize) -> PolyAddress {
    PolyAddress::Witness(width as u32)
}
/// `W[width + 1]`: 1 exactly on a live `rd` query at address 0.
pub fn rd_is_zero(width: usize) -> PolyAddress {
    PolyAddress::Witness(width as u32 + 1)
}
/// `W[width + 2]`: the low word of what `rd` writes where its address is not 0.
pub fn rd_selected(width: usize) -> PolyAddress {
    PolyAddress::Witness(width as u32 + 2)
}
/// `W[width + 3]`: the high word of what `rd` writes where its address is not 0.
pub fn rd_selected_hi(width: usize) -> PolyAddress {
    PolyAddress::Witness(width as u32 + 3)
}

/// The query `rd`, whose writes the x0 gadget masks.
pub const RD: usize = 5;

/// The queries an execution family's frame holds, ascending: every query an
/// instruction routed to that family can make, and no other.
/// `docs/spec/memory.md` §2.1.
///
/// **This is the one place a family's frame width is chosen.** It is derived
/// from `docs/spec/execution-trace.md` §4 — which queries an instruction class
/// makes — over `program::row_kind`'s routing, and
/// `crates/trace/tests/memory.rs` holds it to that routing instruction by
/// instruction. A frame narrower than its family cannot balance: the events it
/// drops leave their addresses' chains broken, so the honest prover is refused
/// rather than a cheating one admitted. A frame wider than its family carries
/// columns that are 0 on every row and discharges their obligations
/// vacuously.
///
/// Panics on every family that is not an execution family — a window family
/// has no execution frame — and on an id outside `constants::family`.
pub fn frame_queries(family: u32) -> &'static [usize] {
    match family {
        // lui, auipc, addi, add, sub, and the system row kind: an ecall's own
        // row reads `a7` and `a0` and writes `a0`. No `load` and no `ram`:
        // no instruction routed here touches memory.
        family::ADD_SUB_LUI_AUIPC => &[PC, RS1, RS2, RD],
        // Register-register, register-immediate, branches and jumps: no RAM
        // query at all.
        family::JUMP_BRANCH_SLT | family::BITWISE | family::MUL_DIV => &[PC, RS1, RS2, RD],
        // Two RAM words: a sub-word load's at slot 2 and a store's at slot 3,
        // or a word and a doubleword's high word (`docs/spec/memory-ops.md` §2).
        family::MEM_WORD | family::MEM_SUBWORD => &[PC, RS1, RS2, LOAD, RAM, RD],
        // The whole A extension keeps a word's access at slot 3, `lr` included
        // (`docs/spec/execution-trace.md` §7); a `.d` form's high word is its
        // `load`, at slot 2.
        family::ATOMICS => &[PC, RS1, RS2, LOAD, RAM, RD],
        family::INIT_TEARDOWN | family::ZERO_WINDOWS => panic!(
            "family {family} initializes RAM and runs no cycles, so it has no frame; \
             `docs/spec/memory.md` §3.3 is its artifact"
        ),
        other => panic!("family {other} has no frame, or is not in constants::family"),
    }
}

// ---------------------------------------------------------------------------
// The tuple and the leaf
// ---------------------------------------------------------------------------

fn lit(v: u64) -> Coeff {
    Coeff::Literal(Fp::from_u64(v))
}

fn slot(s: u32) -> Coeff {
    Coeff::Challenge(s)
}

/// The tuple of the query at slot `at` of `queries`, unmasked, over the
/// frame's columns: its read tuple, or with `write` its write tuple. Each
/// part's terms go in slot `constants::memory::PART_*` and are emitted in slot
/// order:
///
/// ```text
/// PART_AS      (AS, m)
/// PART_ADDR    (α_addr, addr)
/// PART_TS      read: (α_ts, read_ts)       write: (α_ts, cycle) × 4, (α_ts, m) × Δ
/// PART_VAL     read: (α_val, read_value)   write: (α_val, write_value)
/// PART_VAL_HI  a register query's: (α_hi, read_hi) or (α_hi, write_hi)
/// ```
///
/// A coefficient is one literal or one slot, so `α_ts·4·cycle` is a term
/// repeated four times and `α_ts·Δ·m` one repeated `Δ` times. The read tuple
/// has one term per part, so its term `PART_*` is that part.
fn tuple(queries: &[usize], at: usize, write: bool) -> GateDef {
    let query = queries[at];
    let mask = frame(at, FIELD_MASK);
    let mut parts: [Vec<(Coeff, PolyAddress)>; 5] = Default::default();
    parts[memory::PART_AS] = vec![(lit(FRAME_SPACE[query] as u64), mask)];
    parts[memory::PART_ADDR] = vec![(slot(challenge_slot::MEM_ALPHA_ADDR), frame(at, FIELD_ADDR))];
    let alpha_ts = slot(challenge_slot::MEM_ALPHA_TS);
    parts[memory::PART_TS] = match write {
        false => vec![(alpha_ts, frame(at, FIELD_READ_TS))],
        true => {
            let mut ts = vec![(alpha_ts, CYCLE); memory::TS_STEP as usize];
            ts.extend(vec![(alpha_ts, mask); FRAME_DELTA[query] as usize]);
            ts
        }
    };
    let value = match write {
        false => FIELD_READ_VALUE,
        true => FIELD_WRITE_VALUE,
    };
    parts[memory::PART_VAL] = vec![(slot(challenge_slot::MEM_ALPHA_VAL), frame(at, value))];
    if FRAME_SPACE[query] == address_space::REG {
        parts[memory::PART_VAL_HI] = vec![(
            slot(challenge_slot::MEM_ALPHA_HI),
            frame_hi(queries, at, write),
        )];
    }
    GateDef::Linear {
        terms: parts.concat(),
        constant: slot(challenge_slot::MEM_GAMMA),
    }
}

/// Query `query`'s read tuple, unmasked: `γ_M + AS·m + α_addr·addr +
/// α_ts·read_ts + α_val·read_value`, and `+ α_hi·read_hi` for a register, a
/// `Linear` over the frame's columns whose term `PART_*` is that part. With
/// `m = 1` it is exactly `T(AS, addr, read_ts, read_value)` of
/// `docs/spec/memory.md` §1. The verifier's boundary evaluates it too, at
/// operand values placed by `PART_*`: `query` 0 is a PC tuple, 1 a REG one.
/// This is the tuple as a frame holding every query would address it. The
/// verifier's boundary reads only the coefficients and their `PART_*`
/// positions, which no slot changes.
pub fn read_tuple(query: usize) -> GateDef {
    let all: [usize; FRAME_QUERIES] = core::array::from_fn(|q| q);
    tuple(&all, query, false)
}

/// A product-tree leaf, one flat `Quadratic`: at `mask = 1` the tuple, at
/// `mask = 0` exactly 1. `docs/spec/memory.md` §2.2 and §3.3.
///
/// Constant 1. Linear: the tuple's constant `c_0` as `(c_0, mask)`, then
/// `(−1, mask)`, then every tuple term whose operand is the mask, as it is.
/// Products: every other term `(c, x)` as `(c, x, mask)`, in the tuple's order.
/// A term already on the mask enters once, not squared, so the leaf is
/// `mask·tuple + 1 − mask` — `tuple` being the unmasked gate, whose `AS` and
/// `Δ` terms sit on the mask — on a boolean mask only; which is why every mask
/// a leaf reads from a committed column carries a booleanity gate (§2.4, §8).
///
/// Panics on a tuple that is not `Linear`.
fn leaf(tuple: &GateDef, mask: PolyAddress) -> GateDef {
    let GateDef::Linear { terms, constant } = tuple else {
        panic!("leaf: a memory tuple is a Linear gate");
    };
    let mut linear = vec![(*constant, mask), (Coeff::Literal(Fp::MINUS_ONE), mask)];
    let mut products = Vec::new();
    for (c, x) in terms {
        if *x == mask {
            linear.push((*c, mask));
        } else {
            products.push((*c, *x, mask));
        }
    }
    GateDef::Quadratic {
        constant: lit(1),
        linear,
        products,
    }
}

/// Two leaves under exclusive masks as one: `a + b − 1`, each `1 + m·(T − 1)`.
fn fold_leaf(a: GateDef, b: &GateDef) -> GateDef {
    let (
        GateDef::Quadratic {
            linear: la,
            products: pa,
            ..
        },
        GateDef::Quadratic {
            constant,
            linear: lb,
            products: pb,
        },
    ) = (a, b)
    else {
        panic!("fold_leaf: a leaf is a Quadratic");
    };
    assert_eq!(*constant, lit(1), "fold_leaf: a leaf's constant is 1");
    GateDef::Quadratic {
        constant: lit(1),
        linear: la.into_iter().chain(lb.iter().copied()).collect(),
        products: pa.into_iter().chain(pb.iter().copied()).collect(),
    }
}

// ---------------------------------------------------------------------------
// The gadgets
// ---------------------------------------------------------------------------

/// `mask − mask·mask = 0`: the column is 0 or 1 on every row.
/// `docs/spec/memory.md` §2.4.
fn booleanity(mask: PolyAddress) -> GateDef {
    GateDef::Quadratic {
        constant: lit(0),
        linear: vec![(lit(1), mask)],
        products: vec![(Coeff::Literal(Fp::MINUS_ONE), mask, mask)],
    }
}

/// `write − read = 0`: what a read-only query writes back is what it read.
pub fn write_back(read: PolyAddress, write: PolyAddress) -> GateDef {
    GateDef::Linear {
        terms: vec![(lit(1), write), (Coeff::Literal(Fp::MINUS_ONE), read)],
        constant: lit(0),
    }
}

/// The x0 rule on `rd`, `docs/spec/memory.md` §2.4, with its names:
///
/// ```text
/// addr·rd_inv + z − m = 0                rd_is_zero_inverse
/// addr·z = 0                             rd_is_zero_at_nonzero
/// z − z·z = 0                            rd_is_zero_boolean
/// write_value − sel + z·sel = 0          rd_write_masked
/// write_hi − sel_hi + z·sel_hi = 0       rd_write_masked_hi
/// ```
///
/// The first two are `gadgets::is_zero` over `addr`, enabled by the mask. The
/// gadget's columns follow the frame's gap columns, which `form` counts.
fn x0_gates(queries: &[usize], at: usize, form: FrameForm) -> [(&'static str, GateDef); 5] {
    let width = form.gap_columns(queries.len());
    let (addr, m) = (frame(at, FIELD_ADDR), frame(at, FIELD_MASK));
    let (inv, z) = (rd_inv(width), rd_is_zero(width));
    let [inverse, at_nonzero] = gadgets::is_zero(&[(lit(1), addr)], inv, z, m);
    let masked = |write: PolyAddress, sel: PolyAddress| GateDef::Quadratic {
        constant: lit(0),
        linear: vec![(lit(1), write), (Coeff::Literal(Fp::MINUS_ONE), sel)],
        products: vec![(lit(1), z, sel)],
    };
    [
        ("rd_is_zero_inverse", inverse),
        ("rd_is_zero_at_nonzero", at_nonzero),
        ("rd_is_zero_boolean", booleanity(z)),
        (
            "rd_write_masked",
            masked(frame(at, FIELD_WRITE_VALUE), rd_selected(width)),
        ),
        (
            "rd_write_masked_hi",
            masked(frame_hi(queries, at, true), rd_selected_hi(width)),
        ),
    ]
}

/// Query `query`'s two timestamp-gap obligations, returned by value, on
/// `lookup_channel::TIMESTAMP` under the selector `M[mask]`, over its high
/// chunk `hi = W[query]`:
///
/// ```text
/// gap_hi_<q> : Linear { [(1, hi)], 0 }
/// gap_lo_<q> : Linear { [(4, cycle), (−1, read_ts), (−2^19, hi)], Δ − a }
/// ```
///
/// `a` is the query's [`FRAME_MIN_ADVANCE`]. Both below `2^19` make
/// `gap = 4·cycle + Δ − read_ts − a = lo + 2^19·hi` a field element in
/// `[0, 2^38)`: `read_ts + a ≤ 4·cycle + Δ` as integers, every timestamp being
/// an integer below `2^38` by the pc step (`docs/spec/memory.md` §4.2). §2.4;
/// `Δ − a` is the field element, `Δ − 1` for every query but the pc, whose is
/// `−4`.
fn gap_lookups(query: usize, at: usize) -> [LookupExpr; 2] {
    let (name, hi) = (FRAME_NAMES[query], gap_hi(at));
    let selector = frame(at, FIELD_MASK);
    let channel = lookup_channel::TIMESTAMP;
    let chunk = Fp::from_u64(1 << lookup_channel::BITS[channel as usize]);
    [
        LookupExpr {
            name: format!("gap_hi_{name}"),
            channel,
            selector,
            tuple: vec![GateDef::Linear {
                terms: vec![(lit(1), hi)],
                constant: lit(0),
            }],
        },
        LookupExpr {
            name: format!("gap_lo_{name}"),
            channel,
            selector,
            tuple: vec![GateDef::Linear {
                terms: vec![
                    (lit(memory::TS_STEP), CYCLE),
                    (Coeff::Literal(Fp::MINUS_ONE), frame(at, FIELD_READ_TS)),
                    (Coeff::Literal(-chunk), hi),
                ],
                constant: Coeff::Literal(
                    Fp::from_u64(FRAME_DELTA[query]) - Fp::from_u64(FRAME_MIN_ADVANCE[query]),
                ),
            }],
        },
    ]
}

/// Query `query`'s four timestamp-gap obligations in the compact frame,
/// `docs/spec/memory.md` §2.4, on `lookup_channel::RANGE16` under the selector
/// `M[mask]`, over its chunks `c0 = W[2s]` and `c1 = W[2s + 1]`:
///
/// ```text
/// gap_c0_<q>  : Linear { [(1, c0)], 0 }
/// gap_c1_<q>  : Linear { [(1, c1)], 0 }
/// gap_top_<q> : Linear { [(2^10, c1)], 0 }
/// gap_lo_<q>  : Linear { [(4, cycle), (−1, read_ts), (−2^16, c0), (−2^32, c1)], Δ − a }
/// ```
///
/// `a` is the query's [`FRAME_MIN_ADVANCE`], as in [`gap_lookups`]. With
/// `c0` and the remainder below `2^16`, and `c1` below `2^6` by `gap_top_<q>`
/// given `gap_c1_<q>` (`lookup::check_copowers`, run at assembly), the gap
/// `4·cycle + Δ − read_ts − a` is a field element in `[0, 2^38)`, exactly as
/// two 19-bit chunks put it: a delegation frame's gap
/// (`crate::delegation::Builder::bounded` at 38 bits), the same four
/// obligations.
fn compact_gap_lookups(query: usize, at: usize) -> [LookupExpr; 4] {
    let (name, c0, c1) = (FRAME_NAMES[query], gap_c0(at), gap_c1(at));
    let selector = frame(at, FIELD_MASK);
    let channel = lookup_channel::RANGE16;
    let bits = lookup_channel::BITS[channel as usize];
    // The top chunk's width: what is left of a timestamp's 38 bits after two
    // halfwords, 6.
    let top = memory::TS_BITS - 2 * bits;
    let one = |coeff: u64, x: PolyAddress| GateDef::Linear {
        terms: vec![(lit(coeff), x)],
        constant: lit(0),
    };
    let lookup = |name: String, tuple: GateDef| LookupExpr {
        name,
        channel,
        selector,
        tuple: vec![tuple],
    };
    [
        lookup(format!("gap_c0_{name}"), one(1, c0)),
        lookup(format!("gap_c1_{name}"), one(1, c1)),
        lookup(format!("gap_top_{name}"), one(1 << (bits - top), c1)),
        lookup(
            format!("gap_lo_{name}"),
            GateDef::Linear {
                terms: vec![
                    (lit(memory::TS_STEP), CYCLE),
                    (Coeff::Literal(Fp::MINUS_ONE), frame(at, FIELD_READ_TS)),
                    (Coeff::Literal(-Fp::from_u64(1 << bits)), c0),
                    (Coeff::Literal(-Fp::from_u64(1 << (2 * bits))), c1),
                ],
                constant: Coeff::Literal(
                    Fp::from_u64(FRAME_DELTA[query]) - Fp::from_u64(FRAME_MIN_ADVANCE[query]),
                ),
            },
        ),
    ]
}

// ---------------------------------------------------------------------------
// The artifacts
// ---------------------------------------------------------------------------

/// The memory subtree an execution family carries, `docs/spec/memory.md` §2,
/// over `2^trace_vars` rows and the `queries` of [`frame_queries`]: with
/// `w = queries.len()`, `1 + 5w` `M` columns and two per register query,
/// `w + 4` `W` columns, `2w` leaves padded to the next power of two a side,
/// `w` booleanity gates, the pc step, two write-back gates per read-only query,
/// the five x0 gates and `2w` gap obligations. Validated and held to [`check_memory`]; panics if either
/// refuses it, or if `queries` is not the pc query followed by a strictly
/// ascending subset of the table.
pub fn frame_artifact(queries: &[usize], trace_vars: u32) -> CircuitArtifact {
    frame_body(
        queries,
        trace_vars,
        frame_gaps(queries, FrameForm::Standard),
        FamilySpec::default(),
    )
}

/// [`frame_artifact`] over [`frame_queries`] of `family`: the frame that
/// family proves.
pub fn family_frame_artifact(family: u32, trace_vars: u32) -> CircuitArtifact {
    frame_artifact(frame_queries(family), trace_vars)
}

/// A family's own sub-circuit, beside its memory frame: the committed
/// columns, virtual tables, enforcing gates and lookups its instruction
/// constraints and its lookup channels add, and the channels that discharge
/// them.
///
/// The frame's own columns come first in every subtree, so `witness` starts at
/// `W[w + 4]` (or `W[w]` for a frame without an `rd` query) and `setup` at
/// `S[0]`; in the compact frame at `W[2w + 4]`. The frame's `2w` gap
/// obligations (`4w`) come first in the lookup list, so `lookups` follows
/// them. An empty `FamilySpec` is [`frame_artifact`], the bare memory frame.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FamilySpec {
    /// The frame's form, how it bounds its gaps (`docs/spec/memory.md` §2.4):
    /// [`FrameForm::Standard`] unless a family's registry arm says otherwise.
    pub form: FrameForm,
    /// The family's own `M` columns, after the frame's.
    pub memory: Vec<String>,
    pub witness: Vec<String>,
    pub setup: Vec<String>,
    pub virtuals: Vec<(VirtualKind, String)>,
    pub enforcing: Vec<(String, GateDef)>,
    pub lookups: Vec<LookupExpr>,
    pub channels: Vec<lookup::ChannelSpec>,
    /// A leaf folded into `rd`'s write leaf, `mask·T + 1 − mask` with a mask
    /// exclusive of `rd`'s: the leaf `1 + m_rd·(T_rd − 1) + mask·(T − 1)`, a
    /// second tuple a row writes where it writes no `rd` and pays no leaf of
    /// its own (`docs/spec/precompiles.md` §2).
    pub rd_write_fold: Option<GateDef>,
}

/// An execution family's circuit: `docs/spec/memory.md` §2's frame over
/// `queries`, whose read and write leaves feed two product trees, plus
/// `family_spec`, whose lookups feed one fraction tree per channel
/// (`docs/spec/lookup.md` §6).
///
/// The output map is `[read_root, write_root]` at `READ_ROOT` and `WRITE_ROOT`,
/// then each channel's `(num, den)` root pair in `family_spec.channels` order.
/// Validated, held to [`check_memory`] and to
/// [`lookup::check_discharge`]; panics if any refuses it, or if `queries` is
/// not the pc query followed by a strictly ascending subset of the table.
///
/// **`family_spec.channels` must not be empty.** A frame carries its own `2w` gap
/// obligations whatever a caller adds, so a channel list of nothing is a
/// circuit every one of whose obligations is undischarged. The one artifact of
/// that shape is [`frame_artifact`], a *component* that declares its
/// obligations and discharges none; it is built here rather than through this
/// entry point, and this one refuses the shape outright.
///
/// **The compact frame** is `family_spec.form`'s [`FrameForm::Compact`]
/// (`docs/spec/memory.md` §2.4): `2w + 4` frame `W` columns and `4w` gap
/// obligations on `RANGE16`, and `lookup::check_copowers` over each query's
/// top chunk under its mask, which panics on a top chunk with no direct bound.
pub fn frame_with_channels_artifact(
    queries: &[usize],
    trace_vars: u32,
    family_spec: FamilySpec,
) -> CircuitArtifact {
    let form = family_spec.form;
    assert!(
        !family_spec.channels.is_empty(),
        "memory frame: no channel, and a frame's own {} gap obligations would be discharged \
         by nothing; the bare frame is `frame_artifact`",
        form.gap_obligations() * queries.len()
    );
    let a = frame_body(queries, trace_vars, frame_gaps(queries, form), family_spec);
    if form == FrameForm::Compact {
        // `gap_top_<q>` bounds `2^10·c1`, which says `c1 < 2^6` only given
        // `gap_c1_<q>` under the same mask (`docs/spec/lookup.md` §11).
        let scaled: Vec<(PolyAddress, PolyAddress)> = (0..queries.len())
            .map(|at| (gap_c1(at), frame(at, FIELD_MASK)))
            .collect();
        if let Err(e) = lookup::check_copowers(&a, &scaled) {
            panic!("memory frame: {e}");
        }
    }
    a
}

/// A frame's own obligations in `form`: two per read, or four in the compact
/// frame (`docs/spec/memory.md` §2.4), query by query in slot order.
fn frame_gaps(queries: &[usize], form: FrameForm) -> Vec<LookupExpr> {
    let mut gaps = Vec::new();
    for (at, &query) in queries.iter().enumerate() {
        match form {
            FrameForm::Standard => gaps.extend(gap_lookups(query, at)),
            FrameForm::Compact => gaps.extend(compact_gap_lookups(query, at)),
        }
    }
    gaps
}

/// [`frame_with_channels_artifact`] with the frame's own obligations passed
/// in, so the construction's count assertion — two per read, four in the
/// compact frame (`docs/spec/memory.md` §2.4) — has something to refuse.
fn frame_body(
    queries: &[usize],
    trace_vars: u32,
    gaps: Vec<LookupExpr>,
    family_spec: FamilySpec,
) -> CircuitArtifact {
    assert!(
        queries.first() == Some(&PC)
            && queries.windows(2).all(|w| w[0] < w[1])
            && queries.iter().all(|&q| q < FRAME_QUERIES),
        "memory frame: a family's queries are the pc query then a strictly ascending subset of \
         the {FRAME_QUERIES} of FRAME_NAMES; {queries:?} is not"
    );
    let width = queries.len();
    let mut columns = vec![String::from("cycle")];
    for &query in queries {
        for field in ["mask", "addr", "read_ts", "read_value", "write_value"] {
            columns.push(format!("{}_{field}", FRAME_NAMES[query]));
        }
    }
    for &query in queries {
        if FRAME_SPACE[query] == address_space::REG {
            for field in ["read_hi", "write_hi"] {
                columns.push(format!("{}_{field}", FRAME_NAMES[query]));
            }
        }
    }
    columns.extend(family_spec.memory);
    let form = family_spec.form;
    let mut witness: Vec<String> = Vec::new();
    for &query in queries {
        let name = FRAME_NAMES[query];
        match form {
            FrameForm::Standard => witness.push(format!("{name}_gap_hi")),
            FrameForm::Compact => {
                witness.push(format!("{name}_gap_c0"));
                witness.push(format!("{name}_gap_c1"));
            }
        }
    }
    let rd = queries.iter().position(|&query| query == RD);
    if rd.is_some() {
        for name in ["rd_inv", "rd_is_zero", "rd_selected", "rd_selected_hi"] {
            witness.push(String::from(name));
        }
    }
    witness.extend(family_spec.witness);

    let per_read = form.gap_obligations();
    assert_eq!(
        gaps.len(),
        per_read * width,
        "memory artifact: every read carries {} gap obligations, so {width} reads need {} \
         obligations; {} reached the artifact",
        ["two", "four"][(per_read == 4) as usize],
        per_read * width,
        gaps.len()
    );
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    let mut enforcing = Vec::new();
    let mut lookups = gaps;
    for (at, &query) in queries.iter().enumerate() {
        let (name, mask) = (FRAME_NAMES[query], frame(at, FIELD_MASK));
        reads.push((
            format!("read_{name}"),
            leaf(&tuple(queries, at, false), mask),
        ));
        let mut write = leaf(&tuple(queries, at, true), mask);
        if let (RD, Some(fold)) = (query, &family_spec.rd_write_fold) {
            write = fold_leaf(write, fold);
        }
        writes.push((format!("write_{name}"), write));
        enforcing.push((format!("{name}_mask_boolean"), booleanity(mask)));
    }
    // `m·(4·cycle − 4 − read_ts) = 0` on the pc, slot 0: a live row reads the
    // pc write one cycle back, so the pc's path puts row j at cycle j and every
    // timestamp is an integer (`docs/spec/memory.md` §2.4, §4.2).
    let (m, read_ts) = (frame(0, FIELD_MASK), frame(0, FIELD_READ_TS));
    enforcing.push((
        String::from("pc_step"),
        GateDef::Quadratic {
            constant: lit(0),
            linear: vec![(Coeff::Literal(-Fp::from_u64(memory::TS_STEP)), m)],
            products: vec![
                (lit(memory::TS_STEP), m, CYCLE),
                (Coeff::Literal(Fp::MINUS_ONE), m, read_ts),
            ],
        },
    ));
    for (at, &query) in queries.iter().enumerate() {
        if FRAME_READ_ONLY.contains(&query) {
            let name = FRAME_NAMES[query];
            enforcing.push((
                format!("{name}_writes_back"),
                write_back(frame(at, FIELD_READ_VALUE), frame(at, FIELD_WRITE_VALUE)),
            ));
            enforcing.push((
                format!("{name}_writes_back_hi"),
                write_back(frame_hi(queries, at, false), frame_hi(queries, at, true)),
            ));
        }
    }
    if let Some(at) = rd {
        for (name, gate) in x0_gates(queries, at, form) {
            enforcing.push((String::from(name), gate));
        }
    }
    enforcing.extend(family_spec.enforcing);
    lookups.extend(family_spec.lookups);

    // The row-wise lists pair neighbours, so each side of the tree is a power
    // of two. A family whose query count is not one pads with leaves that are
    // literally 1, the product's identity: they read no column, commit
    // nothing, and carry no obligation.
    let side = width.next_power_of_two();
    for (leaves, name) in [(&mut reads, "read"), (&mut writes, "write")] {
        for i in 0..side - width {
            leaves.push((
                format!("{name}_pad_{i}"),
                GateDef::Linear {
                    terms: vec![],
                    constant: lit(1),
                },
            ));
        }
    }

    assemble(
        trace_vars,
        [columns, witness, family_spec.setup],
        family_spec.virtuals,
        [reads, writes],
        enforcing,
        lookups,
        &family_spec.channels,
    )
}

/// Bytes per RAM word: row `y` of a window is the word at byte address
/// `4h·w + 4y`, a RAM address being the byte address of a 4-aligned word
/// (`docs/spec/memory.md` §3.1). Not `TS_STEP`, which is timestamps per cycle.
const WORD_BYTES: u64 = 4;

/// `γ_M + RAM + α_addr·4h·w`, slot 5, with `(α_addr, V[row])` `WORD_BYTES`
/// times for `4y`: a window row's tuple at `ts` and `value`, where given.
fn window_tuple(ts: Option<PolyAddress>, value: PolyAddress) -> GateDef {
    let row = PolyAddress::Virtual(VirtualKind::RowIndex);
    let mut terms = Vec::new();
    for _ in 0..WORD_BYTES {
        terms.push((slot(challenge_slot::MEM_ALPHA_ADDR), row));
    }
    if let Some(ts) = ts {
        terms.push((slot(challenge_slot::MEM_ALPHA_TS), ts));
    }
    terms.push((slot(challenge_slot::MEM_ALPHA_VAL), value));
    GateDef::Linear {
        terms,
        constant: slot(challenge_slot::MEM_WINDOW_CONSTANT),
    }
}

/// The two window columns every window artifact commits.
fn window_memory() -> Vec<String> {
    vec![String::from("teardown_ts"), String::from("teardown_value")]
}

/// `INIT_TEARDOWN`, RAM window 0, `docs/spec/memory.md` §3.3: `M[0]
/// teardown_ts`, `M[1] teardown_value`, `S[0] init_value`, `V[row]`,
/// `V[ram_live]`; the teardown leaf on the read side and the init leaf on the
/// write side, each masked by `V[ram_live]`; no enforcing gates, no
/// obligations. Validated and held to [`check_memory`]; panics if either
/// refuses it.
pub fn image_window_artifact(trace_vars: u32) -> CircuitArtifact {
    let live = PolyAddress::Virtual(VirtualKind::RamLive);
    let teardown = window_tuple(Some(PolyAddress::Memory(0)), PolyAddress::Memory(1));
    let init = window_tuple(None, PolyAddress::Setup(0));
    assemble(
        trace_vars,
        [window_memory(), vec![], vec![String::from("init_value")]],
        vec![
            (VirtualKind::RowIndex, String::from("row")),
            (VirtualKind::RamLive, String::from("ram_live")),
        ],
        [
            vec![(String::from("teardown"), leaf(&teardown, live))],
            vec![(String::from("init"), leaf(&init, live))],
        ],
        vec![],
        vec![],
        &[],
    )
}

/// `ZERO_WINDOWS`, one zero-initialized window, `docs/spec/memory.md` §3.3:
/// `M[0] teardown_ts`, `M[1] teardown_value`, `V[row]`; the teardown tuple on
/// the read side and the init tuple, value literal 0, on the write side; no
/// enforcing gates, no obligations. Validated and held to [`check_memory`];
/// panics if either refuses it.
pub fn zero_window_artifact(trace_vars: u32) -> CircuitArtifact {
    let row = PolyAddress::Virtual(VirtualKind::RowIndex);
    let teardown = window_tuple(Some(PolyAddress::Memory(0)), PolyAddress::Memory(1));
    let init = GateDef::Linear {
        terms: vec![(slot(challenge_slot::MEM_ALPHA_ADDR), row); WORD_BYTES as usize],
        constant: slot(challenge_slot::MEM_WINDOW_CONSTANT),
    };
    assemble(
        trace_vars,
        [window_memory(), vec![], vec![]],
        vec![(VirtualKind::RowIndex, String::from("row"))],
        [
            vec![(String::from("teardown"), teardown)],
            vec![(String::from("init"), init)],
        ],
        vec![],
        vec![],
        &[],
    )
}

/// A window whose initial values are the prover's, `docs/spec/public-values.md`
/// §4: `M[0] teardown_ts`, `M[1] teardown_value`, `M[2] init_value`, `V[row]`;
/// the teardown tuple on the read side and the init tuple, value `M[2]`, on
/// the write side; no enforcing gates, no obligations, degree 1 throughout.
///
/// [`zero_window_artifact`] with one column added, and that column is what a
/// prover fills with the words the window starts on. Two families take it, and
/// they differ only in what the verifier does with the column:
///
/// * `PUBLIC_INPUT`, whose init column is held to the statement's `input` at
///   the shard's own evaluation point;
/// * `ADVICE_WINDOWS`, whose init column is held to **nothing** — that is what
///   makes it advice.
///
/// `INIT_TEARDOWN`'s init column is `S[0]` instead, a setup column of the
/// program's. One execution's public values and one execution's advice have no
/// business in every execution's setup, so theirs is `M`, fixed in the global
/// phase before the memory challenges are squeezed by the shard's memory
/// commitment.
///
/// Validated and held to [`check_memory`]; panics if either refuses it.
pub fn value_window_artifact(trace_vars: u32) -> CircuitArtifact {
    let teardown = window_tuple(Some(PolyAddress::Memory(0)), PolyAddress::Memory(1));
    let init = window_tuple(None, PolyAddress::Memory(2));
    let mut memory = window_memory();
    memory.push(String::from("init_value"));
    assemble(
        trace_vars,
        [memory, vec![], vec![]],
        vec![(VirtualKind::RowIndex, String::from("row"))],
        [
            vec![(String::from("teardown"), teardown)],
            vec![(String::from("init"), init)],
        ],
        vec![],
        vec![],
        &[],
    )
}

/// A whole memory artifact: two product trees, the read side then the write
/// side, over `leaves`; `enforcing` on gate list 0; row-wise `Product` lists
/// down to `[read, write]`, then `trace_vars` halving lists, and
/// `outputs = [read_root, write_root]` at `READ_ROOT` and `WRITE_ROOT`.
/// `crate::build::assemble` is the assembly; this is the memory argument's
/// share of it.
///
/// Asserts first that the two sides have as many leaves, then validates
/// through `assemble` and runs [`check_memory`] and, where `channels` is not
/// empty, [`lookup::check_discharge`], panicking on any refusal.
pub(crate) fn assemble(
    trace_vars: u32,
    layout: [Vec<String>; 3],
    virtuals: Vec<(VirtualKind, String)>,
    leaves: [Vec<(String, GateDef)>; 2],
    enforcing: Vec<(String, GateDef)>,
    lookups: Vec<LookupExpr>,
    channels: &[lookup::ChannelSpec],
) -> CircuitArtifact {
    let [read, write] = leaves;
    assert!(
        read.len() == write.len(),
        "memory artifact: {} read leaves and {} write leaves; the counts are equal",
        read.len(),
        write.len()
    );
    let zero_row_valid = enforcing
        .iter()
        .all(|(name, gate)| build::zero_on_zero_row(name, gate));
    let mut trees = vec![
        lookup::product_tree("read", read),
        lookup::product_tree("write", write),
    ];
    trees.extend(lookup::channel_trees(&lookups, channels, trace_vars));
    let artifact = build::assemble(
        trace_vars,
        layout,
        virtuals,
        trees,
        enforcing,
        lookups,
        zero_row_valid,
    );
    let top = artifact.depth() as u32;
    debug_assert_eq!(
        artifact.outputs.get(..2),
        Some(
            [
                PolyAddress::Inner {
                    layer: top,
                    offset: memory::READ_ROOT as u32,
                },
                PolyAddress::Inner {
                    layer: top,
                    offset: memory::WRITE_ROOT as u32,
                },
            ]
            .as_slice()
        ),
        "the read tree is output {}, the write tree output {}; every channel's root pair \
         follows them",
        memory::READ_ROOT,
        memory::WRITE_ROOT
    );
    if let Err(e) = check_memory(&artifact) {
        panic!("memory artifact: {e}");
    }
    // A frame with no channel is a *component*: `frame_artifact` declares its
    // obligations and discharges none. Only a circuit that declares channels
    // claims to discharge anything, and only there is the discharge rule
    // meaningful.
    if !channels.is_empty() {
        if let Err(e) = lookup::check_discharge(&artifact, channels) {
            panic!("memory artifact: {e}");
        }
    }
    artifact
}

// ---------------------------------------------------------------------------
// The construction-time rules
// ---------------------------------------------------------------------------

/// Whether `c` is one of the memory argument's slots: 1 through 5, and
/// `MEM_ALPHA_HI`.
fn global(c: &Coeff) -> bool {
    let memory_slots = challenge_slot::MEM_GAMMA..=challenge_slot::MEM_WINDOW_CONSTANT;
    matches!(c, Coeff::Challenge(s)
        if memory_slots.contains(s) || *s == challenge_slot::MEM_ALPHA_HI)
}

/// `(names a global slot, reads a W column)` for `gate`, from its own
/// coefficients and the flags of what it reads: `below` for layer `k`'s inner
/// columns, `cached` for its list's cached entries.
fn provenance(gate: &GateDef, below: &[(bool, bool)], cached: &[(bool, bool)]) -> (bool, bool) {
    let mut flags = (gate.coefficients().iter().any(global), false);
    for op in gate.operands() {
        let (g, w) = match op {
            PolyAddress::Witness(_) => (false, true),
            PolyAddress::Inner { offset, .. } => below[offset as usize],
            PolyAddress::Cached { offset, .. } => cached[offset as usize],
            _ => (false, false),
        };
        flags = (flags.0 || g, flags.1 || w);
    }
    flags
}

/// The construction-time rules of `docs/spec/memory.md` §8, run where a memory
/// artifact is built, beside [`CircuitArtifact::validate`], which it assumes
/// the artifact has passed. Refuses, naming the gate:
///
/// 1. **provenance**: any gate — cached, producing or enforcing, in any list —
///    whose cone both names a global memory slot (1–5) and reads a `W` column.
///    Computed forward: a committed or virtual column names no slot and reads
///    `W` exactly when it is a `W` column; a gate or cached entry names a slot
///    when a coefficient is one or an operand does, and reads `W` when an
///    operand does. So a product of a tuple and a copy of a `W` column two
///    layers up is refused too. An output is a gate's column, so this covers
///    outputs;
/// 2. **a root that reads a `W` column**: `outputs[READ_ROOT]` or
///    `outputs[WRITE_ROOT]` whose cone reads one, whether or not it names a
///    slot. `W` is committed after the memory challenges, so a root over one
///    is chosen after them and balances any trace;
/// 3. **a global slot over anything but `M`, `S` and `V`**: a gate with a
///    global-slot coefficient that reads a `W` column, an inner column or a
///    cached entry;
/// 4. **unconstrained masks**: a leaf — a producing `Quadratic` of gate list 0
///    with constant literal 1 and a linear term weighted by a global slot —
///    whose mask, that term's operand, is an `M`, `W` or `S` column, when gate
///    list 0 has no enforcing gate equal to [`booleanity`] of it; or is any
///    virtual column but `V[ram_live]`, the one virtual that is 0 or 1 on every
///    row. (A `W` mask is refused by rule 1 first.)
pub fn check_memory(a: &CircuitArtifact) -> Result<(), String> {
    let gate_name = |relation: u32| {
        a.relations
            .get(relation as usize)
            .map_or("?", |r| r.name.as_str())
    };
    let mut below: Vec<(bool, bool)> = Vec::new();
    for (k, list) in a.layers.iter().enumerate() {
        let mut gates: Vec<(&str, &GateDef)> = Vec::new();
        let mut cached: Vec<(bool, bool)> = Vec::new();
        let mut above: Vec<(bool, bool)> = Vec::new();
        for e in &list.cached {
            cached.push(provenance(&e.gate, &below, &cached));
            gates.push((e.name.as_str(), &e.gate));
        }
        for e in &list.producing {
            above.push(provenance(&e.gate, &below, &cached));
            gates.push((gate_name(e.relation), &e.gate));
        }
        for e in &list.enforcing {
            gates.push((gate_name(e.relation), &e.gate));
        }
        for (name, gate) in gates {
            if provenance(gate, &below, &cached) == (true, true) {
                return Err(format!(
                    "memory provenance: `{name}` in gate list {k} names a global memory slot and \
                     reads a W column"
                ));
            }
            if gate.coefficients().iter().any(global) {
                let off_column = gate.operands().into_iter().find(|op| {
                    !matches!(
                        op,
                        PolyAddress::Memory(_) | PolyAddress::Setup(_) | PolyAddress::Virtual(_)
                    )
                });
                if let Some(op) = off_column {
                    return Err(format!(
                        "memory slot operands: `{name}` in gate list {k} carries a global memory \
                         slot and reads {op}; only M, S and V columns may be weighted by one"
                    ));
                }
            }
        }
        below = above;
    }
    for root in [memory::READ_ROOT, memory::WRITE_ROOT] {
        let Some(&address @ PolyAddress::Inner { offset, .. }) = a.outputs.get(root) else {
            continue;
        };
        if below.get(offset as usize).is_some_and(|(_, w)| *w) {
            let name = a.scratch.iter().find(|s| s.address == address);
            let name = name.map_or("?", |s| s.name.as_str());
            return Err(format!(
                "memory provenance: output {root}, `{name}`, reads a W column, which is committed \
                 after the memory challenges"
            ));
        }
    }

    let Some(list) = a.layers.first() else {
        return Ok(());
    };
    for e in &list.producing {
        let GateDef::Quadratic {
            constant, linear, ..
        } = &e.gate
        else {
            continue;
        };
        if *constant != lit(1) {
            continue;
        }
        for (c, mask) in linear {
            if !global(c) {
                continue;
            }
            let leaf = gate_name(e.relation);
            match mask {
                PolyAddress::Memory(_) | PolyAddress::Witness(_) | PolyAddress::Setup(_) => {
                    if !list.enforcing.iter().any(|b| b.gate == booleanity(*mask)) {
                        return Err(format!(
                            "unconstrained mask: leaf `{leaf}` masks with {mask}, and gate list \
                             0 has no enforcing gate {mask} − {mask}·{mask}"
                        ));
                    }
                }
                PolyAddress::Virtual(VirtualKind::RamLive) => {}
                _ => {
                    return Err(format!(
                        "unconstrained mask: leaf `{leaf}` masks with {mask}, which is not 0 or \
                         1 on every row"
                    ))
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A dropped obligation fails the build. The `ADD_SUB_LUI_AUIPC` frame's
    /// 8 obligations, less the last gadget's `gap_lo_rd` — an obligation
    /// built and then dropped before the artifact is written — fail the build
    /// at the count assertion, before `validate` or `check_memory` run. The
    /// control beside it is the same call with every obligation, which is
    /// `frame_artifact`.
    #[test]
    #[should_panic(
        expected = "every read carries two gap obligations, so 4 reads need 8 \
                               obligations; 7 reached the artifact"
    )]
    fn a_dropped_gap_obligation_fails_the_build() {
        let queries = frame_queries(family::ADD_SUB_LUI_AUIPC);
        let mut lookups = Vec::new();
        for (at, &query) in queries.iter().enumerate() {
            lookups.extend(gap_lookups(query, at));
        }
        assert_eq!(
            frame_body(queries, 4, lookups.clone(), FamilySpec::default()),
            frame_artifact(queries, 4)
        );
        lookups.pop();
        frame_body(queries, 4, lookups, FamilySpec::default());
    }

    /// `INIT_TEARDOWN` runs no cycles, so it has no frame: its artifact is
    /// `image_window_artifact`.
    #[test]
    #[should_panic(expected = "initializes RAM and runs no cycles, so it has no frame")]
    fn init_teardown_has_no_frame() {
        frame_queries(family::INIT_TEARDOWN);
    }

    /// `ZERO_WINDOWS` likewise: its artifact is `zero_window_artifact`.
    #[test]
    #[should_panic(expected = "initializes RAM and runs no cycles, so it has no frame")]
    fn zero_windows_has_no_frame() {
        frame_queries(family::ZERO_WINDOWS);
    }

    /// An id past the table is not a family.
    #[test]
    #[should_panic(expected = "is not in constants::family")]
    fn an_id_off_the_table_is_not_a_family() {
        frame_queries(family::COUNT);
    }

    /// A query list that is not the pc query followed by a strictly ascending
    /// subset is refused before anything is built: the pc query is mandatory,
    /// and a repeat or a descent would give two slots one query's columns.
    #[test]
    #[should_panic(expected = "a family's queries are the pc query then a strictly ascending")]
    fn a_frame_without_the_pc_query_is_refused() {
        frame_artifact(&[RS1, RD], 4);
    }

    /// The same rule the other way: a descending list is not a subset.
    #[test]
    #[should_panic(expected = "a family's queries are the pc query then a strictly ascending")]
    fn a_frame_whose_queries_descend_is_refused() {
        frame_artifact(&[PC, RD, RS1], 4);
    }
}
