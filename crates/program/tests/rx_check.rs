//! `program::rx_check`, what derivation refuses of an image's RX programs
//! (`docs/spec/rx.md` §3.3):
//!
//! - a program of every op form is admitted: every `RX_ARITH` kind with its
//!   ports both ways, a duplex's `RX_IO` ops, a `TABLE`, a challenge of each
//!   family and two in a row, at a constant coordinate and in the data mode,
//!   its coordinate an `OUT1`'s at the `CHECK`'s lane slot 2;
//! - each clause of rules 1–3 refuses a program at its boundary, named by its
//!   rule, its clause and its op's rpc, beside a twin on the other side of
//!   that boundary, which it admits;
//! - the first program breaking a rule is named, its lowest rule broken at
//!   the lowest rpc breaking it, rpcs running on across the programs;
//! - derivation runs it on an image declaring `RX_RUN`, before the program
//!   tables.
//!
//! §3.3 reads masks and distances, never an address, so the programs here
//! may name RAM a call would refuse to touch twice. The page's numbers are
//! spelled out here rather than read from `constants`.

mod common;

use constants::{ecall, family};
use loader::{ProgramImage, RxRecord};
use program::rx::{ArithKind, ArithOp, ChalMask, ChalOp, IoLane, IoMask, IoOp, RxOp, RxRefusal};
use program::{decode_program, rx_check, ProgramError, ProgramParams};

const P: u64 = field::A64_C5;
/// Op `t`'s stamp is `K·t`; its lane slot `j` is at `K·t + 8 + j` and its
/// squeezed lane `j` at `K·t + 272 + j` (§4.2).
const K: u64 = 512;
const LANE: u64 = 8;
const SQUEEZE: u64 = 272;

// ---------------------------------------------------------------------------
// Programs
// ---------------------------------------------------------------------------

/// An image declaring `RX_RUN` and holding `programs`, `addi x0, x0, 0` its
/// code.
fn image(programs: &[&[RxRecord]]) -> ProgramImage {
    let mut image = common::image_of(0x1_0000, &[0x0000_0013]);
    image.delegations = vec![ecall::RX_RUN];
    image.rx = programs.iter().map(|p| p.to_vec()).collect();
    image
}

/// `rx_check` of an image holding `program` alone.
fn check(program: &[RxRecord]) -> Result<(), ProgramError> {
    rx_check(&image(&[program]))
}

/// Derivation's refusal of the op at `rpc` for `refusal`, under `rule`.
fn refused(rpc: u64, rule: u8, refusal: RxRefusal) -> Result<(), ProgramError> {
    Err(ProgramError::RxProgram { rpc, rule, refusal })
}

/// `a − b` in `Fp`.
fn sub(a: u64, b: u64) -> u64 {
    ((a as u128 + P as u128 - b as u128) % P as u128) as u64
}

/// The offset naming the op `n` before.
fn back(n: u64) -> u64 {
    K * n
}

/// Op `op`'s lane slot `j`.
fn lane_slot(op: u64, j: u64) -> u64 {
    K * op + LANE + j
}

/// Op `op`'s squeezed lane `j`.
fn squeezed(op: u64, j: u64) -> u64 {
    K * op + SQUEEZE + j
}

/// No bit.
const BARE: IoMask = IoMask {
    rd: false,
    fresh: false,
    perm: false,
    keep: false,
    abs: false,
    lanes: [IoLane::NONE; 8],
};
const FRESH: IoMask = IoMask {
    fresh: true,
    ..BARE
};
const RD: IoMask = IoMask { rd: true, ..BARE };
/// A lane slot storing the lane its port brings.
const STORE_PIN: IoLane = IoLane {
    pin: true,
    acc: true,
    st: true,
    ..IoLane::NONE
};
/// A lane slot sending `ka`, or `kb`, to its port.
const SEND_KA: IoLane = IoLane {
    ka: true,
    pout: true,
    ..IoLane::NONE
};
const SEND_KB: IoLane = IoLane {
    kb: true,
    pout: true,
    ..IoLane::NONE
};
/// A lane slot squeezing `X_j`.
const SQ: IoLane = IoLane {
    sq: true,
    ..IoLane::NONE
};

/// An `RX_IO` op of `mask`'s bits with lane slots `slots`, the rest none,
/// reading the state `prev` back: its lanes at `0x100`, `ka` 7 and `kb` 9.
fn io(mask: IoMask, slots: &[(usize, IoLane)], prev: u64) -> RxRecord {
    let mut mask = mask;
    for &(j, lane) in slots {
        mask.lanes[j] = lane;
    }
    let (mask_a, mask_b) = mask.pack();
    RxOp::Io(IoOp {
        mask_a,
        mask_b,
        base: 0x100,
        prev,
        ka: 7,
        kb: 9,
    })
    .record()
}

/// An `RX_IO` op loading lane slot 0, and nothing else.
fn load() -> RxRecord {
    io(BARE, &[(0, IoLane::LOAD)], 0)
}

fn arith(kind: ArithKind, [da, db, dc]: [u64; 3], k0: u64, k1: u64) -> RxRecord {
    RxOp::Arith(ArithOp {
        mask: kind.mask(),
        da,
        db,
        dc,
        k0,
        k1,
    })
    .record()
}

fn konst(c0: u64) -> RxRecord {
    arith(ArithKind::Const, [0; 3], c0, 0)
}

/// Op `op`, an `IN` or `OUT` of `kind` reading `a` at `a`, addressing
/// timestamp `at`.
fn port_op(kind: ArithKind, op: u64, a: u64, at: u64) -> RxRecord {
    arith(kind, [a, 0, 0], sub(K * op, at), 0)
}

fn chal(mask: ChalMask, d: u64, kb: u64, w: u64, i: u64) -> RxRecord {
    RxOp::Chal(ChalOp {
        mask: mask.pack(),
        d,
        kb,
        w,
        i,
    })
    .record()
}

fn table() -> RxRecord {
    let mask = ChalMask {
        table: true,
        ..ChalMask::default()
    };
    chal(mask, 0, 0, 0, 0)
}

/// The `r`-th `PICK` of a challenge of `FAMILY_64` where `fam64`, else
/// `FAMILY_128`, its block `d` back: `kb = 7r`, `w = 2^kb`, the first marked,
/// `min(7, P − kb)` slots of `P = 41` or `31`.
fn pick(fam64: bool, r: u64, d: u64) -> RxRecord {
    let positions: u64 = if fam64 { 41 } else { 31 };
    let kb = 7 * r;
    let mut bin = [false; 7];
    bin[..(positions - kb).min(7) as usize].fill(true);
    let mask = ChalMask {
        pick: true,
        first: r == 0,
        fam64,
        bin,
        ..ChalMask::default()
    };
    chal(mask, d, kb, 1 << kb, 0)
}

/// A `CHECK` of `FAMILY_64` where `fam64`, else `FAMILY_128`, its root `d`
/// back, coordinate 3.
fn check_op(fam64: bool, d: u64) -> RxRecord {
    let mask = ChalMask {
        k128: !fam64,
        k64: fam64,
        ..ChalMask::default()
    };
    chal(mask, d, 0, 0, 3)
}

/// [`check_op`] in the data mode: `dyn`, `i` 0, its coordinate at its lane
/// slot 2.
fn data_check_op(fam64: bool, d: u64) -> RxRecord {
    let mask = ChalMask {
        k128: !fam64,
        k64: fam64,
        data: true,
        ..ChalMask::default()
    };
    chal(mask, d, 0, 0, 0)
}

/// `program` and then `more`.
fn joined(program: &[RxRecord], more: &[RxRecord]) -> Vec<RxRecord> {
    [program, more].concat()
}

/// `program` with op `t` replaced by `record`.
fn with(program: &[RxRecord], t: u64, record: RxRecord) -> Vec<RxRecord> {
    let mut out = program.to_vec();
    out[t as usize] = record;
    out
}

/// `program` with op `t`, an `RX_CHAL` op, edited: its fields and its mask's
/// bits.
fn edit_chal(
    program: &[RxRecord],
    t: u64,
    edit: impl FnOnce(&mut ChalOp, &mut ChalMask),
) -> Vec<RxRecord> {
    let RxOp::Chal(mut op) = RxOp::decode(&program[t as usize]) else {
        panic!("op {t} is RX_CHAL's")
    };
    let mut mask = ChalMask::unpack(op.mask).expect("a mask in its packing");
    edit(&mut op, &mut mask);
    op.mask = mask.pack();
    with(program, t, RxOp::Chal(op).record())
}

/// Every `RX_ARITH` kind, and the ports both ways between `IN` and `OUT`
/// ops of each width and an `RX_IO` op, which stores three lanes and sends
/// three constants.
fn every_arith_kind() -> Vec<RxRecord> {
    use ArithKind::*;
    let pins = [(0, STORE_PIN), (1, STORE_PIN), (2, STORE_PIN)];
    let sends = [(3, SEND_KA), (4, SEND_KB), (5, SEND_KA)];
    vec![
        konst(3),
        konst(7),
        arith(Add, [back(2), back(1), 0], 0, 0),
        arith(Sub, [back(3), back(2), 0], 0, 0),
        arith(Mul, [back(4), back(3), 0], 0, 0),
        arith(MulAdd, [back(5), back(5), back(4)], 0, 0),
        arith(Inv, [back(6), 0, 0], 0, 0),
        arith(AssertEq, [back(1), back(1), 0], 0, 0),
        arith(AssertZero, [back(5), 0, 0], 0, 0),
        // `s = 16`, then `s = 32`.
        arith(Range, [back(8), 0, 0], 0, 1 << 16),
        arith(Split, [back(9), 0, 0], 1 << 32, 1),
        // Ops 0–2, at op 10's index.
        arith(Read, [back(1), back(11), 0], 3, 0),
        port_op(Out2, 12, back(12), lane_slot(14, 0)),
        port_op(Out1, 13, back(12), lane_slot(14, 2)),
        io(BARE, &[pins.as_slice(), &sends].concat(), 0),
        port_op(In1, 15, 0, lane_slot(14, 3)),
        port_op(In2, 16, 0, lane_slot(14, 4)),
    ]
}

/// A duplex's ops: absorb from the initial state, constants and RAM, and
/// permute; read that, squeeze two lanes to an `IN2` and keep the state;
/// save its rate; then restore a state, `fresh` and `ar` from RAM, `rd` and
/// `ac` from RAM, send its lane 8 to an `IN1` and permute, and read that.
fn duplex() -> Vec<RxRecord> {
    let all = |lane: IoLane| -> Vec<(usize, IoLane)> { (0..8).map(|j| (j, lane)).collect() };
    let absorb = IoLane {
        ar: true,
        ..IoLane::LOAD
    };
    let tag = IoLane {
        ka: true,
        ar: true,
        ..IoLane::NONE
    };
    let len = IoLane {
        kb: true,
        ar: true,
        ..IoLane::NONE
    };
    let save = IoLane {
        acc: true,
        st: true,
        xr: true,
        ..IoLane::NONE
    };
    let capacity = IoLane {
        ac: true,
        ..IoLane::LOAD
    };
    let send = IoLane {
        xc: true,
        pout: true,
        ..IoLane::NONE
    };
    vec![
        io(
            IoMask {
                perm: true,
                ..FRESH
            },
            &[(0, tag), (1, len), (2, absorb), (3, absorb)],
            0,
        ),
        io(IoMask { keep: true, ..RD }, &[(0, SQ), (1, SQ)], back(1)),
        port_op(ArithKind::In2, 2, 0, squeezed(1, 0)),
        io(RD, &all(save), back(2)),
        io(
            IoMask {
                keep: true,
                abs: true,
                ..FRESH
            },
            &all(absorb),
            0,
        ),
        io(IoMask { keep: true, ..RD }, &all(capacity), back(1)),
        io(IoMask { perm: true, ..RD }, &[(0, send)], back(1)),
        port_op(ArithKind::In1, 7, 0, lane_slot(6, 0)),
        io(RD, &[], back(2)),
    ]
}

/// A `TABLE` at op 2, its entry the lanes an `OUT2` sends it.
fn tabled() -> Vec<RxRecord> {
    vec![
        konst(3),
        port_op(ArithKind::Out2, 1, back(1), lane_slot(2, 0)),
        table(),
    ]
}

/// Challenges as §2.4 lays them out.
struct Challenges {
    ops: Vec<RxRecord>,
    /// The first challenge's first `PICK`.
    pick: u64,
    /// Its `CHECK`.
    check: u64,
    /// The first of its powers' `TABLE`s, and its root's.
    powers: u64,
    root: u64,
}

/// `count` challenges of `FAMILY_64` where `fam64`, else `FAMILY_128`, of
/// `P` positions and `dim` powers, over shared blocks: op 0 a `CONST`; ops
/// `1 … n` `OUT2`s, each sending op 0's value to one `TABLE`'s ports; the
/// `n = dim + 2` `TABLE`s, `α^0 … α^{dim−1}` then a root and a nonce; then
/// each challenge, its `⌈P/7⌉` `PICK`s, its `CHECK` and an `IN2` taking
/// `c(α)` from the `CHECK`'s ports.
fn challenges(fam64: bool, count: u64) -> Challenges {
    let (positions, dim): (u64, u64) = if fam64 { (41, 64) } else { (31, 128) };
    let picks = positions.div_ceil(7);
    let n = dim + 2;
    let powers = 1 + n;
    let root = powers + dim;
    let mut ops = vec![konst(5)];
    for k in 0..n {
        ops.push(port_op(
            ArithKind::Out2,
            1 + k,
            back(1 + k),
            lane_slot(powers + k, 0),
        ));
    }
    ops.extend((0..n).map(|_| table()));
    let first = ops.len() as u64;
    for _ in 0..count {
        let at = ops.len() as u64;
        for r in 0..picks {
            ops.push(pick(fam64, r, back(at + r - powers)));
        }
        let check = ops.len() as u64;
        ops.push(check_op(fam64, back(check - root)));
        ops.push(port_op(ArithKind::In2, check + 1, 0, lane_slot(check, 0)));
    }
    Challenges {
        ops,
        pick: first,
        check: first + picks,
        powers,
        root,
    }
}

/// [`challenges`] in the data mode: before each challenge's first `PICK`
/// an `OUT1` of op 0's value, `(5, 0)`, a base value, to its `CHECK`'s lane
/// slot 2, and its `CHECK` under `dyn` at `i = 0`. `pick` and `check` are the
/// first challenge's; its `OUT1` is the op before `pick`.
fn data_challenges(fam64: bool, count: u64) -> Challenges {
    let (positions, dim): (u64, u64) = if fam64 { (41, 64) } else { (31, 128) };
    let picks = positions.div_ceil(7);
    let n = dim + 2;
    let powers = 1 + n;
    let root = powers + dim;
    let mut ops = vec![konst(5)];
    for k in 0..n {
        ops.push(port_op(
            ArithKind::Out2,
            1 + k,
            back(1 + k),
            lane_slot(powers + k, 0),
        ));
    }
    ops.extend((0..n).map(|_| table()));
    let first = ops.len() as u64;
    for _ in 0..count {
        let out = ops.len() as u64;
        let check = out + 1 + picks;
        ops.push(port_op(
            ArithKind::Out1,
            out,
            back(out),
            lane_slot(check, 2),
        ));
        for r in 0..picks {
            ops.push(pick(fam64, r, back(out + 1 + r - powers)));
        }
        ops.push(data_check_op(fam64, back(check - root)));
        ops.push(port_op(ArithKind::In2, check + 1, 0, lane_slot(check, 0)));
    }
    Challenges {
        ops,
        pick: first + 1,
        check: first + 1 + picks,
        powers,
        root,
    }
}

// ---------------------------------------------------------------------------
// Twins
// ---------------------------------------------------------------------------

/// A clause at its boundary: a program on the admitted side, and its twin
/// past it, refused at `rpc`.
struct Twin {
    what: &'static str,
    admitted: Vec<RxRecord>,
    refused: Vec<RxRecord>,
    rpc: u64,
    refusal: RxRefusal,
}

fn twin(
    what: &'static str,
    admitted: Vec<RxRecord>,
    refused: Vec<RxRecord>,
    rpc: u64,
    refusal: RxRefusal,
) -> Twin {
    Twin {
        what,
        admitted,
        refused,
        rpc,
        refusal,
    }
}

/// Each twin's admitted program admitted, and its refused one refused under
/// `rule` by its clause at its rpc.
fn holds(rule: u8, twins: Vec<Twin>) {
    for twin in twins {
        let what = twin.what;
        assert_eq!(check(&twin.admitted), Ok(()), "{what}: the admitted twin");
        assert_eq!(twin.refusal.rule(), rule, "{what}: its clause's rule");
        assert_eq!(
            check(&twin.refused),
            refused(twin.rpc, rule, twin.refusal),
            "{what}"
        );
    }
}

// ---------------------------------------------------------------------------
// Admitted
// ---------------------------------------------------------------------------

/// A program of every op form keeps every rule, alone or among others; so
/// does the empty program.
#[test]
fn a_program_of_every_op_form_is_admitted() {
    let programs = [
        ("every RX_ARITH kind", every_arith_kind()),
        ("a duplex", duplex()),
        ("a TABLE", tabled()),
        ("a FAMILY_128 challenge", challenges(false, 1).ops),
        ("a FAMILY_64 challenge", challenges(true, 1).ops),
        ("two FAMILY_128 challenges", challenges(false, 2).ops),
        ("two FAMILY_64 challenges", challenges(true, 2).ops),
        ("a FAMILY_128 data challenge", data_challenges(false, 1).ops),
        ("a FAMILY_64 data challenge", data_challenges(true, 1).ops),
        (
            "two FAMILY_128 data challenges",
            data_challenges(false, 2).ops,
        ),
        (
            "two FAMILY_64 data challenges",
            data_challenges(true, 2).ops,
        ),
        ("no op", Vec::new()),
    ];
    for (what, program) in &programs {
        assert_eq!(check(program), Ok(()), "{what}");
    }
    let all: Vec<&[RxRecord]> = programs.iter().map(|(_, p)| p.as_slice()).collect();
    assert_eq!(rx_check(&image(&all)), Ok(()), "every program at once");
}

// ---------------------------------------------------------------------------
// Rule 1: the forms
// ---------------------------------------------------------------------------

/// `RX_IO`'s forms (§5.2): the masks' packing, one state, one output and
/// only with a state, `prev` only with `rd`, `sq`, `xr` and `xc` only with a
/// state, one source a lane slot, `st` only with `acc` and another source,
/// `ar`, `ac` and `pout` only with a source, and `pout` not with `pin`.
#[test]
fn each_io_form_is_refused_at_its_boundary() {
    use ArithKind::*;
    use RxRefusal::*;
    let none = IoLane::NONE;
    // An op of `mask`'s bits and no lane, its state read by the next.
    let kept = |mask: IoMask| vec![io(mask, &[], 0), io(RD, &[], back(1))];
    let keep = IoMask {
        keep: true,
        ..FRESH
    };
    let perm = IoMask {
        perm: true,
        ..FRESH
    };
    // Each mask's top bit, lane slot 3's `sq` and lane slot 7's, set.
    let top = vec![
        io(FRESH, &[(3, SQ), (7, SQ)], 0),
        port_op(In1, 1, 0, squeezed(0, 3)),
        port_op(In1, 2, 0, squeezed(0, 7)),
    ];
    let (mut past_a, mut past_b) = (top.clone(), top.clone());
    past_a[0][1] |= 1 << 49;
    past_b[0][2] |= 1 << 44;
    // Lane slot 0 of op 2 `lane`, given what an OUT1 at op 1 sends it.
    let stored = |lane: IoLane| {
        vec![
            konst(1),
            port_op(Out1, 1, back(1), lane_slot(2, 0)),
            io(BARE, &[(0, lane)], 0),
        ]
    };
    let alone = |mask: IoMask, j: usize, lane: IoLane| vec![io(mask, &[(j, lane)], 0)];
    let sent = |lane: IoLane| {
        vec![
            io(BARE, &[(0, lane)], 0),
            port_op(In1, 1, 0, lane_slot(0, 0)),
        ]
    };
    let used = |lane: IoLane| vec![io(keep, &[(1, lane)], 0), io(RD, &[], back(1))];
    let pinned = |pin: IoLane| {
        vec![
            konst(1),
            port_op(Out1, 1, back(1), lane_slot(2, 0)),
            io(BARE, &[(0, pin), (1, SEND_KA)], 0),
            port_op(In1, 3, 0, lane_slot(2, 1)),
        ]
    };
    let xr = IoLane { xr: true, ..none };
    let xc = IoLane { xc: true, ..none };
    let ka = IoLane { ka: true, ..none };
    let store_ka = IoLane {
        st: true,
        ka: true,
        ..IoLane::LOAD
    };
    holds(
        1,
        vec![
            twin("mask_a past its packing", top.clone(), past_a, 0, IoPacking),
            twin("mask_b past its packing", top, past_b, 0, IoPacking),
            twin(
                "fresh and rd",
                kept(keep),
                vec![
                    io(keep, &[], 0),
                    io(IoMask { fresh: true, ..RD }, &[], back(1)),
                ],
                1,
                TwoStates,
            ),
            twin(
                "perm and keep",
                kept(perm),
                kept(IoMask { keep: true, ..perm }),
                0,
                TwoOutputs,
            ),
            twin(
                "keep without a state",
                kept(keep),
                kept(IoMask { keep: true, ..BARE }),
                0,
                OutputWithoutState,
            ),
            twin(
                "perm without a state",
                kept(perm),
                kept(IoMask { perm: true, ..BARE }),
                0,
                OutputWithoutState,
            ),
            twin(
                "prev 1 without rd",
                vec![load()],
                vec![io(BARE, &[(0, IoLane::LOAD)], 1)],
                0,
                PrevWithoutRd,
            ),
            twin(
                "prev without rd, the state then unread",
                kept(keep),
                vec![io(keep, &[], 0), io(BARE, &[], back(1))],
                1,
                PrevWithoutRd,
            ),
            twin(
                "sq without a state",
                vec![io(FRESH, &[(0, SQ)], 0), port_op(In1, 1, 0, squeezed(0, 0))],
                vec![io(BARE, &[(0, SQ)], 0), port_op(In1, 1, 0, squeezed(0, 0))],
                0,
                SqueezeWithoutState,
            ),
            twin(
                "a load and pin, st making it a store",
                stored(STORE_PIN),
                stored(IoLane {
                    acc: true,
                    pin: true,
                    ..none
                }),
                2,
                TwoSources,
            ),
            twin(
                "ka and kb",
                alone(BARE, 0, ka),
                alone(BARE, 0, IoLane { kb: true, ..ka }),
                0,
                TwoSources,
            ),
            twin(
                "xr and xc",
                alone(FRESH, 0, xr),
                alone(FRESH, 0, IoLane { xc: true, ..xr }),
                0,
                TwoSources,
            ),
            twin(
                "xr without a state",
                alone(FRESH, 1, xr),
                alone(BARE, 1, xr),
                0,
                StateLaneWithoutState,
            ),
            twin(
                "xc without a state",
                alone(FRESH, 3, xc),
                alone(BARE, 3, xc),
                0,
                StateLaneWithoutState,
            ),
            twin(
                "st without a source but the load",
                alone(BARE, 0, store_ka),
                alone(
                    BARE,
                    0,
                    IoLane {
                        st: true,
                        ..IoLane::LOAD
                    },
                ),
                0,
                StoreWithoutSource,
            ),
            twin(
                "st without acc",
                alone(BARE, 0, store_ka),
                alone(BARE, 0, IoLane { st: true, ..ka }),
                0,
                StoreWithoutSource,
            ),
            twin(
                "pout without a source",
                sent(SEND_KA),
                sent(IoLane { pout: true, ..none }),
                0,
                UseWithoutSource,
            ),
            twin(
                "ar without a source",
                used(IoLane {
                    ar: true,
                    ..IoLane::LOAD
                }),
                used(IoLane { ar: true, ..none }),
                0,
                UseWithoutSource,
            ),
            twin(
                "ac without a source",
                used(IoLane {
                    ac: true,
                    ..IoLane::LOAD
                }),
                used(IoLane { ac: true, ..none }),
                0,
                UseWithoutSource,
            ),
            twin(
                "pout with pin",
                pinned(IoLane { pin: true, ..none }),
                vec![
                    konst(1),
                    port_op(Out1, 1, back(1), lane_slot(2, 0)),
                    io(
                        BARE,
                        &[(
                            0,
                            IoLane {
                                pin: true,
                                pout: true,
                                ..none
                            },
                        )],
                        0,
                    ),
                    port_op(In1, 3, 0, lane_slot(2, 0)),
                ],
                2,
                PoutWithPin,
            ),
        ],
    );
}

/// `RX_ARITH`'s forms (§5.3): one kind; `RANGE`'s `k0 = 0` and `SPLIT`'s
/// `k0 = 2^s`, both `k1 = 2^(32−s)` with `16 ≤ s ≤ 32`; `READ`'s
/// `1 ≤ k0 ≤ 2^16` and `k1 = 0`; a port op's `k1 = 0`; every other kind's
/// `k0 = k1 = 0`, and `CONST`'s any.
#[test]
fn each_arith_form_is_refused_at_its_boundary() {
    use ArithKind::*;
    use RxRefusal::*;
    let raw = |mask: u64| vec![[family::RX_ARITH as u64, mask, 0, 0, 0, 0, 0]];
    // Op 3, of `kind`, after three CONSTs, reading what its kind uses.
    let after = |kind: ArithKind, k0: u64, k1: u64| {
        let d = match kind {
            Add | Sub | Mul | AssertEq => [back(3), back(2), 0],
            MulAdd => [back(3), back(2), back(1)],
            Read => [back(1), back(3), 0],
            _ => [back(3), 0, 0],
        };
        vec![konst(1), konst(2), konst(0), arith(kind, d, k0, k1)]
    };
    // An OUT1 at op 1 sending op 0's value to op 2, and an IN2 at op 1
    // taking op 0's two lanes, each at `k1`.
    let out1 = |k1: u64| {
        vec![
            konst(1),
            arith(Out1, [back(1), 0, 0], sub(K, lane_slot(2, 0)), k1),
            io(BARE, &[(0, STORE_PIN)], 0),
        ]
    };
    let in2 = |k1: u64| {
        vec![
            io(BARE, &[(0, SEND_KA), (1, SEND_KB)], 0),
            arith(In2, [0; 3], sub(K, lane_slot(0, 0)), k1),
        ]
    };
    // Op 1 of mask `mask`, an OUT2 of op 0's value to op 2's two pins.
    let top = |mask: u64| {
        let out2 = [
            family::RX_ARITH as u64,
            mask,
            back(1),
            0,
            0,
            sub(K, lane_slot(2, 0)),
            0,
        ];
        vec![
            konst(1),
            out2,
            io(BARE, &[(0, STORE_PIN), (1, STORE_PIN)], 0),
        ]
    };
    let mut twins = vec![
        twin("no kind", vec![konst(1)], raw(0), 0, ArithOneKind),
        twin(
            "two kinds",
            vec![konst(1)],
            raw(Add.mask() | Sub.mask()),
            0,
            ArithOneKind,
        ),
        twin(
            "a bit past the kinds, OUT2's the top",
            top(Out2.mask()),
            top(1 << 15),
            1,
            ArithOneKind,
        ),
        twin(
            "RANGE at s = 16",
            after(Range, 0, 1 << 16),
            after(Range, 0, 1 << 17),
            3,
            ArithConstants(Range),
        ),
        twin(
            "RANGE at s = 32",
            after(Range, 0, 1),
            after(Range, 0, 0),
            3,
            ArithConstants(Range),
        ),
        twin(
            "RANGE's k1 a power of two",
            after(Range, 0, 1 << 8),
            after(Range, 0, 3 << 7),
            3,
            ArithConstants(Range),
        ),
        twin(
            "RANGE's k0",
            after(Range, 0, 1),
            after(Range, 1, 1),
            3,
            ArithConstants(Range),
        ),
        twin(
            "SPLIT at s = 16",
            after(Split, 1 << 16, 1 << 16),
            after(Split, 1 << 15, 1 << 17),
            3,
            ArithConstants(Split),
        ),
        twin(
            "SPLIT at s = 32",
            after(Split, 1 << 32, 1),
            after(Split, 1 << 33, 0),
            3,
            ArithConstants(Split),
        ),
        twin(
            "SPLIT's k0 and k1 of one s",
            after(Split, 1 << 20, 1 << 12),
            after(Split, 1 << 20, 1 << 13),
            3,
            ArithConstants(Split),
        ),
        twin(
            "READ of one value",
            after(Read, 1, 0),
            after(Read, 0, 0),
            3,
            ArithConstants(Read),
        ),
        twin(
            "READ's k1",
            after(Read, 3, 0),
            after(Read, 3, 1),
            3,
            ArithConstants(Read),
        ),
        twin("OUT1's k1", out1(0), out1(1), 1, ArithConstants(Out1)),
        twin("IN2's k1", in2(0), in2(1), 1, ArithConstants(In2)),
    ];
    for kind in [Add, Sub, Mul, MulAdd, Inv, AssertEq, AssertZero] {
        let what = kind.name();
        twins.push(twin(
            what,
            after(kind, 0, 0),
            after(kind, 1, 0),
            3,
            ArithConstants(kind),
        ));
        twins.push(twin(
            what,
            after(kind, 0, 0),
            after(kind, 0, 1),
            3,
            ArithConstants(kind),
        ));
    }
    // READ's longest block, 2^16 earlier values, and one more.
    let mut long: Vec<RxRecord> = (0..1u64 << 16).map(konst).collect();
    long.push(konst(0));
    let read = |len: u64| arith(Read, [back(1), back(1 << 16 | 1), 0], len, 0);
    let at = long.len() as u64;
    twins.push(twin(
        "READ of 2^16 values",
        [long.as_slice(), &[read(1 << 16)]].concat(),
        [long.as_slice(), &[read((1 << 16) + 1)]].concat(),
        at,
        ArithConstants(Read),
    ));
    holds(1, twins);
    // CONST takes any constant.
    assert_eq!(check(&[arith(Const, [0; 3], P - 1, P - 1)]), Ok(()));
}

/// `RX_CHAL`'s forms (§5.4): the mask's packing; one of `table`, `pick`,
/// `k128` and `k64`; `first`, `fam64` and the `bin_q` only with `pick`, the
/// used slots `0 … u − 1`; a `TABLE`'s `d`, `kb`, `w` and `i` 0; a `PICK`'s
/// `i` 0; a `CHECK`'s `kb = w = 0`.
#[test]
fn each_chal_form_is_refused_at_its_boundary() {
    use RxRefusal::*;
    let tabled = tabled();
    let c = challenges(false, 1);
    let (pick, chk) = (c.pick, c.check);
    let raw_table = |mask: u64| with(&tabled, 2, [family::RX_CHAL as u64, mask, 0, 0, 0, 0, 0]);
    let table_edit = |edit: fn(&mut ChalOp, &mut ChalMask)| edit_chal(&tabled, 2, edit);
    let chal_edit = |t: u64, edit: fn(&mut ChalOp, &mut ChalMask)| edit_chal(&c.ops, t, edit);
    let d = data_challenges(false, 1);
    let data_edit = |t: u64, edit: fn(&mut ChalOp, &mut ChalMask)| edit_chal(&d.ops, t, edit);
    holds(
        1,
        vec![
            // The packing's top bit is dyn, bit 13, which d's CHECK uses.
            twin(
                "a bit past the packing",
                d.ops.clone(),
                raw_table(1 | 1 << 14),
                2,
                ChalPacking,
            ),
            twin("no kind", tabled.clone(), raw_table(0), 2, ChalOneKind),
            twin(
                "TABLE and PICK",
                tabled.clone(),
                raw_table(0b11),
                2,
                ChalOneKind,
            ),
            twin(
                "k128 and k64",
                c.ops.clone(),
                chal_edit(chk, |_, m| m.k64 = true),
                chk,
                ChalOneKind,
            ),
            twin(
                "a TABLE marked first",
                tabled.clone(),
                table_edit(|_, m| m.first = true),
                2,
                PickBits,
            ),
            twin(
                "a TABLE of FAMILY_64",
                tabled.clone(),
                table_edit(|_, m| m.fam64 = true),
                2,
                PickBits,
            ),
            twin(
                "a TABLE with a slot",
                tabled.clone(),
                table_edit(|_, m| m.bin[0] = true),
                2,
                PickBits,
            ),
            twin(
                "a CHECK with a slot",
                c.ops.clone(),
                chal_edit(chk, |_, m| m.bin[6] = true),
                chk,
                PickBits,
            ),
            twin(
                "a PICK's slots with a gap",
                c.ops.clone(),
                chal_edit(pick, |_, m| m.bin[1] = false),
                pick,
                SlotsGap,
            ),
            twin(
                "a PICK's slots not from slot 0",
                c.ops.clone(),
                chal_edit(pick, |_, m| m.bin[0] = false),
                pick,
                SlotsGap,
            ),
            twin(
                "a TABLE's d",
                tabled.clone(),
                table_edit(|o, _| o.d = K),
                2,
                TableFields,
            ),
            twin(
                "a TABLE's kb",
                tabled.clone(),
                table_edit(|o, _| o.kb = 1),
                2,
                TableFields,
            ),
            twin(
                "a TABLE's w",
                tabled.clone(),
                table_edit(|o, _| o.w = 1),
                2,
                TableFields,
            ),
            twin(
                "a TABLE's i",
                tabled.clone(),
                table_edit(|o, _| o.i = 1),
                2,
                TableFields,
            ),
            twin(
                "a PICK's i",
                c.ops.clone(),
                chal_edit(pick + 1, |o, _| o.i = 1),
                pick + 1,
                PickCoordinate,
            ),
            twin(
                "a CHECK's kb",
                c.ops.clone(),
                chal_edit(chk, |o, _| o.kb = 7),
                chk,
                CheckFields,
            ),
            twin(
                "a CHECK's w",
                c.ops.clone(),
                chal_edit(chk, |o, _| o.w = 1),
                chk,
                CheckFields,
            ),
            twin(
                "a TABLE under dyn",
                tabled.clone(),
                table_edit(|_, m| m.data = true),
                2,
                DynBits,
            ),
            twin(
                "a PICK under dyn",
                d.ops.clone(),
                data_edit(d.pick, |_, m| m.data = true),
                d.pick,
                DynBits,
            ),
            twin(
                "a data CHECK's i",
                d.ops.clone(),
                data_edit(d.check, |o, _| o.i = 3),
                d.check,
                DataCoordinate,
            ),
        ],
    );
}

// ---------------------------------------------------------------------------
// Rule 2: every read of an earlier write
// ---------------------------------------------------------------------------

/// Rule 2: a used operand names an earlier `RX_ARITH` op, an unused one and
/// `INV`'s `b` are at offset 0, a `READ` block is `len` earlier `RX_ARITH`
/// ops; a port has one writer and one reader, the writer earlier, and an
/// `IN` or `OUT` reaches a port; an `rd` names an earlier `RX_IO` op's
/// output state, which exactly one later op reads; a `PICK`'s block is its
/// family's powers and a `CHECK`'s two, all earlier `TABLE`s.
#[test]
fn each_read_is_of_an_earlier_write() {
    use ArithKind::*;
    use RxRefusal::*;
    let add = |da: u64, db: u64, dc: u64| vec![konst(1), konst(2), arith(Add, [da, db, dc], 0, 0)];
    let read = |len: u64, db: u64| {
        vec![
            konst(1),
            konst(2),
            konst(0),
            arith(Read, [back(1), db, 0], len, 0),
        ]
    };
    let stored = vec![
        konst(1),
        port_op(Out1, 1, back(1), lane_slot(2, 0)),
        io(BARE, &[(0, STORE_PIN)], 0),
    ];
    let sent = vec![
        io(BARE, &[(0, SEND_KA)], 0),
        port_op(In1, 1, 0, lane_slot(0, 0)),
    ];
    let squeezing = vec![io(FRESH, &[(0, SQ)], 0), port_op(In1, 1, 0, squeezed(0, 0))];
    // Op 0's state, kept, read by op 1.
    let keep = IoMask {
        keep: true,
        ..FRESH
    };
    let kept = vec![io(keep, &[], 0), io(RD, &[], back(1))];
    let c = challenges(false, 1);
    let c64 = challenges(true, 1);
    let (pick, chk) = (c.pick, c.check);
    let data = data_challenges(false, 1);
    // Two data challenges, the second's OUT1 the op after the first's IN2.
    let data2 = data_challenges(false, 2);
    let second_out = data2.check + 2;
    // The FAMILY_128 challenge's PICKs over the block from `start`, and the
    // FAMILY_64 one's: every PICK of a challenge reads its one power block,
    // as rule 3 asks, so the admitted twin keeps rule 3 too.
    let picks_over = |c: &Challenges, start: u64| {
        (c.pick..c.check).fold(c.ops.clone(), |ops, t| over(&ops, t, start))
    };
    let block = |start: u64| picks_over(&c, start);
    let block64 = |start: u64| picks_over(&c64, start);
    let root = |start: u64| edit_chal(&c.ops, chk, |o, _| o.d = back(chk - start));
    holds(
        2,
        vec![
            // Operands.
            twin(
                "an operand before op 0",
                add(back(2), back(1), 0),
                add(back(3), back(1), 0),
                2,
                Operand,
            ),
            twin(
                "an operand at offset 0",
                add(back(2), back(1), 0),
                add(back(2), 0, 0),
                2,
                Operand,
            ),
            twin(
                "an operand between stamps",
                add(back(2), back(1), 0),
                add(back(2) - 1, back(1), 0),
                2,
                Operand,
            ),
            twin(
                "an operand of a later op",
                add(back(2), back(1), 0),
                add(sub(0, K), back(1), 0),
                2,
                Operand,
            ),
            twin(
                "an operand of an RX_IO op",
                add(back(2), back(1), 0),
                with(&add(back(2), back(1), 0), 0, load()),
                2,
                Operand,
            ),
            twin(
                "ADD's c",
                add(back(2), back(1), 0),
                add(back(2), back(1), back(1)),
                2,
                UnusedOperand,
            ),
            twin(
                "CONST's a",
                vec![konst(1), konst(2)],
                vec![konst(1), arith(Const, [back(1), 0, 0], 2, 0)],
                1,
                UnusedOperand,
            ),
            twin(
                "IN1's b",
                sent.clone(),
                with(
                    &sent,
                    1,
                    arith(In1, [0, back(1), 0], sub(K, lane_slot(0, 0)), 0),
                ),
                1,
                UnusedOperand,
            ),
            twin(
                "INV's b",
                vec![konst(3), arith(Inv, [back(1), 0, 0], 0, 0)],
                vec![konst(3), arith(Inv, [back(1), back(1), 0], 0, 0)],
                1,
                InverseOperand,
            ),
            twin(
                "a READ block reaching the READ",
                read(3, back(3)),
                read(4, back(3)),
                3,
                ReadBlock,
            ),
            twin(
                "a READ block before op 0",
                read(2, back(3)),
                read(2, back(4)),
                3,
                ReadBlock,
            ),
            twin(
                "a READ block between stamps",
                read(2, back(3)),
                read(2, back(3) - 1),
                3,
                ReadBlock,
            ),
            twin(
                "a READ block holding an RX_IO op",
                read(3, back(3)),
                with(&read(3, back(3)), 0, load()),
                3,
                ReadBlock,
            ),
            // Ports.
            twin(
                "a pin no op writes",
                stored.clone(),
                with(&stored, 1, konst(2)),
                2,
                PortRead,
            ),
            twin(
                "a pin written after it",
                stored.clone(),
                vec![
                    io(BARE, &[(0, STORE_PIN)], 0),
                    konst(1),
                    port_op(Out1, 2, back(1), lane_slot(0, 0)),
                ],
                0,
                PortRead,
            ),
            twin(
                "a pin two OUTs write",
                stored.clone(),
                vec![
                    konst(1),
                    port_op(Out1, 1, back(1), lane_slot(3, 0)),
                    port_op(Out1, 2, back(2), lane_slot(3, 0)),
                    io(BARE, &[(0, STORE_PIN)], 0),
                ],
                3,
                PortRead,
            ),
            twin(
                "an IN of an RX_ARITH op's slot",
                sent.clone(),
                vec![konst(1), port_op(In1, 1, 0, lane_slot(0, 0))],
                1,
                PortRead,
            ),
            twin(
                "an IN of a TABLE's third lane",
                tabled(),
                joined(&tabled(), &[port_op(In1, 3, 0, lane_slot(2, 2))]),
                3,
                PortRead,
            ),
            twin(
                "an IN of an output state's pair",
                kept.clone(),
                vec![
                    io(keep, &[], 0),
                    port_op(In1, 1, 0, 256),
                    io(RD, &[], back(2)),
                ],
                1,
                PortRead,
            ),
            twin(
                "a pout no op reads",
                sent.clone(),
                with(&sent, 1, konst(1)),
                0,
                PortWritten,
            ),
            twin(
                "a pout two INs read",
                sent.clone(),
                joined(&sent, &[port_op(In1, 2, 0, lane_slot(0, 0))]),
                0,
                PortWritten,
            ),
            twin(
                "a squeezed lane no op reads",
                squeezing.clone(),
                with(&squeezing, 1, konst(1)),
                0,
                PortWritten,
            ),
            twin(
                "an OUT to a squeezed lane",
                vec![
                    konst(1),
                    port_op(Out1, 1, back(1), lane_slot(2, 0)),
                    io(FRESH, &[], 0),
                    port_op(In1, 3, 0, lane_slot(2, 0)),
                ],
                vec![
                    konst(1),
                    port_op(Out1, 1, back(1), squeezed(2, 0)),
                    io(FRESH, &[], 0),
                    port_op(In1, 3, 0, squeezed(2, 0)),
                ],
                1,
                PortWritten,
            ),
            twin(
                "an OUT past the program",
                stored.clone(),
                with(&stored, 1, port_op(Out1, 1, back(1), lane_slot(3, 0))),
                1,
                PortWritten,
            ),
            twin(
                "a CHECK's value no op reads",
                c.ops.clone(),
                c.ops[..c.ops.len() - 1].to_vec(),
                chk,
                PortWritten,
            ),
            // The data mode's port, a CHECK's lane slot 2.
            twin(
                "a data CHECK's coordinate no op writes",
                c.ops.clone(),
                edit_chal(&c.ops, chk, |o, m| (o.i, m.data) = (0, true)),
                chk,
                PortRead,
            ),
            twin(
                "an OUT1 to a constant CHECK's lane slot 2",
                data.ops.clone(),
                edit_chal(&data.ops, data.check, |_, m| m.data = false),
                data.pick - 1,
                PortWritten,
            ),
            twin(
                "a data CHECK's coordinate read twice",
                data.ops.clone(),
                with(
                    &data.ops,
                    data.check + 1,
                    port_op(In1, data.check + 1, 0, lane_slot(data.check, 2)),
                ),
                data.pick - 1,
                PortWritten,
            ),
            twin(
                "a data CHECK's coordinate written twice",
                data2.ops.clone(),
                with(
                    &data2.ops,
                    second_out,
                    port_op(
                        Out1,
                        second_out,
                        back(second_out),
                        lane_slot(data2.check, 2),
                    ),
                ),
                data2.check,
                PortRead,
            ),
            // States.
            twin(
                "an rd before op 0",
                kept.clone(),
                joined(&kept, &[io(RD, &[], back(3))]),
                2,
                StateRead,
            ),
            twin(
                "an rd between stamps",
                kept.clone(),
                joined(&kept, &[io(RD, &[], back(1) + 1)]),
                2,
                StateRead,
            ),
            twin(
                "an rd of itself",
                kept.clone(),
                vec![io(RD, &[], 0)],
                0,
                StateRead,
            ),
            twin(
                "an rd of an op with no output",
                kept.clone(),
                vec![load(), io(RD, &[], back(1))],
                1,
                StateRead,
            ),
            twin(
                "an rd of an RX_ARITH op",
                kept.clone(),
                vec![konst(1), io(RD, &[], back(1))],
                1,
                StateRead,
            ),
            twin(
                "an rd of a CHECK",
                c.ops.clone(),
                joined(&c.ops, &[io(RD, &[], back(2))]),
                chk + 2,
                StateRead,
            ),
            twin(
                "a state no op reads",
                kept.clone(),
                vec![io(keep, &[], 0), load()],
                0,
                StateWritten,
            ),
            twin(
                "a state two ops read",
                kept.clone(),
                joined(&kept, &[io(RD, &[], back(2))]),
                0,
                StateWritten,
            ),
            // Blocks: FAMILY_128 128 powers, FAMILY_64 64, a CHECK 2.
            twin(
                "a FAMILY_128 block reaching its PICK",
                block(pick - 128),
                block(pick - 127),
                pick,
                StoreBlock,
            ),
            twin(
                "a FAMILY_128 block from an OUT2",
                block(c.powers),
                block(c.powers - 1),
                pick,
                StoreBlock,
            ),
            twin(
                "a FAMILY_64 block reaching its PICK",
                block64(c64.pick - 64),
                block64(c64.pick - 63),
                c64.pick,
                StoreBlock,
            ),
            twin(
                "a CHECK's block reaching a PICK",
                root(pick - 2),
                root(pick - 1),
                chk,
                StoreBlock,
            ),
            twin(
                "a CHECK's block between stamps",
                c.ops.clone(),
                edit_chal(&c.ops, chk, |o, _| o.d = back(chk - c.root) + 1),
                chk,
                StoreBlock,
            ),
        ],
    );
}

// ---------------------------------------------------------------------------
// Rule 3: the challenges
// ---------------------------------------------------------------------------

/// Rule 3: a challenge is a `PICK` marked `first`, its family's later
/// `PICK`s at `kb = 7r` and `w = 2^kb` using `min(7, P − kb)` slots, five of
/// `FAMILY_128`'s 31 positions and six of `FAMILY_64`'s 41, and a `CHECK` of
/// its family right after them; nothing else comes between.
#[test]
fn each_challenge_is_its_sequence() {
    use RxRefusal::*;
    let c = challenges(false, 1);
    let c64 = challenges(true, 1);
    // A FAMILY_64 challenge after the FAMILY_128 one, over the last 64 of
    // its powers, a block of its own: each challenge's PICKs read one block.
    let at = c.ops.len() as u64;
    let own = c.powers + 64;
    let mut two = c.ops.clone();
    for r in 0..6 {
        two.push(pick(true, r, back(at + r - own)));
    }
    let chk64 = two.len() as u64;
    two.push(check_op(true, back(chk64 - c.root)));
    two.push(port_op(ArithKind::In2, chk64 + 1, 0, lane_slot(chk64, 0)));
    let (pick, chk) = (c.pick, c.check);
    let edit = |t: u64, f: fn(&mut ChalOp, &mut ChalMask)| edit_chal(&c.ops, t, f);
    let edit64 = |t: u64, f: fn(&mut ChalOp, &mut ChalMask)| edit_chal(&c64.ops, t, f);
    // A sixth FAMILY_128 PICK, at the CHECK's place, and no CHECK.
    let sixth = chal(
        ChalMask {
            pick: true,
            bin: [true; 7],
            ..ChalMask::default()
        },
        back(chk - c.powers),
        35,
        1 << 35,
        0,
    );
    let mut lone = c.ops.clone();
    for r in 0..5 {
        lone[(pick + r) as usize] = load();
    }
    holds(
        3,
        vec![
            twin(
                "a first PICK unmarked",
                c.ops.clone(),
                edit(pick, |_, m| m.first = false),
                pick,
                FirstMark,
            ),
            twin(
                "a second PICK marked",
                c.ops.clone(),
                edit(pick + 1, |_, m| m.first = true),
                pick + 1,
                FirstMark,
            ),
            twin(
                "a second PICK at kb = 8",
                c.ops.clone(),
                edit(pick + 1, |o, _| {
                    o.kb = 8;
                    o.w = 1 << 8;
                }),
                pick + 1,
                PickOffset,
            ),
            twin(
                "a first PICK at kb = 7",
                c.ops.clone(),
                edit(pick, |o, _| {
                    o.kb = 7;
                    o.w = 1 << 7;
                }),
                pick,
                PickOffset,
            ),
            twin(
                "a second PICK's w",
                c.ops.clone(),
                edit(pick + 1, |o, _| o.w = 1 << 8),
                pick + 1,
                PickWeight,
            ),
            twin(
                "a first PICK's w",
                c.ops.clone(),
                edit(pick, |o, _| o.w = 0),
                pick,
                PickWeight,
            ),
            twin(
                "FAMILY_128's last PICK using four",
                c.ops.clone(),
                edit(pick + 4, |_, m| use_slots(m, 4)),
                pick + 4,
                SlotsUsed,
            ),
            twin(
                "FAMILY_128's last PICK using two",
                c.ops.clone(),
                edit(pick + 4, |_, m| use_slots(m, 2)),
                pick + 4,
                SlotsUsed,
            ),
            twin(
                "FAMILY_64's last PICK using seven",
                c64.ops.clone(),
                edit64(c64.pick + 5, |_, m| use_slots(m, 7)),
                c64.pick + 5,
                SlotsUsed,
            ),
            twin(
                "FAMILY_64's last PICK using five",
                c64.ops.clone(),
                edit64(c64.pick + 5, |_, m| use_slots(m, 5)),
                c64.pick + 5,
                SlotsUsed,
            ),
            twin(
                "a first PICK using six",
                c.ops.clone(),
                edit(pick, |_, m| use_slots(m, 6)),
                pick,
                SlotsUsed,
            ),
            twin(
                "a FAMILY_64 PICK in a FAMILY_128 challenge",
                c.ops.clone(),
                edit(pick + 2, |_, m| m.fam64 = true),
                pick + 2,
                MixedFamily,
            ),
            // Rule 2 holds each of these PICKs to 128 or 64 TABLEs; the
            // block one op on ends with the root's.
            twin(
                "a second PICK over the block one TABLE on",
                c.ops.clone(),
                over(&c.ops, pick + 1, c.powers + 1),
                pick + 1,
                PickBlocks,
            ),
            twin(
                "a FAMILY_64 PICK over the other challenge's block",
                two.clone(),
                over(&two, at + 2, c.powers),
                at + 2,
                PickBlocks,
            ),
            twin(
                "a first PICK over another block than the PICKs after it",
                two.clone(),
                over(&two, at, c.powers),
                at + 1,
                PickBlocks,
            ),
            twin(
                "an op in place of FAMILY_128's fifth PICK",
                c.ops.clone(),
                with(&c.ops, pick + 4, load()),
                pick + 4,
                Unfinished,
            ),
            twin(
                "an op in place of FAMILY_64's sixth PICK",
                c64.ops.clone(),
                with(&c64.ops, c64.pick + 5, load()),
                c64.pick + 5,
                Unfinished,
            ),
            twin(
                "a program ending after three PICKs",
                c.ops.clone(),
                c.ops[..(pick + 3) as usize].to_vec(),
                pick + 2,
                Unfinished,
            ),
            twin(
                "a FAMILY_64 CHECK after FAMILY_128's PICKs",
                c.ops.clone(),
                edit(chk, |_, m| {
                    m.k128 = false;
                    m.k64 = true;
                }),
                chk,
                NoCheck,
            ),
            twin(
                "a sixth FAMILY_128 PICK",
                c.ops.clone(),
                joined(&c.ops[..chk as usize], &[sixth]),
                chk,
                NoCheck,
            ),
            twin(
                "an op in place of the CHECK",
                c.ops.clone(),
                joined(&c.ops[..chk as usize], &[load()]),
                chk,
                NoCheck,
            ),
            twin(
                "a program ending after the last PICK",
                c.ops.clone(),
                c.ops[..chk as usize].to_vec(),
                chk - 1,
                NoCheck,
            ),
            twin("a CHECK after no PICK", c.ops.clone(), lone, chk, LoneCheck),
        ],
    );
}

/// A `PICK`'s mask using slots `0 … used − 1`.
fn use_slots(mask: &mut ChalMask, used: usize) {
    mask.bin = [false; 7];
    mask.bin[..used].fill(true);
}

/// `program` with its `PICK` at op `t` reading the power block from op
/// `block` on.
fn over(program: &[RxRecord], t: u64, block: u64) -> Vec<RxRecord> {
    edit_chal(program, t, |o, _| o.d = back(t - block))
}

// ---------------------------------------------------------------------------
// Which refusal, and derivation
// ---------------------------------------------------------------------------

/// The first program breaking a rule is named, its lowest rule broken at the
/// lowest rpc breaking it, rpcs running on across the programs; the error
/// carries its rule and says it.
#[test]
fn the_first_programs_lowest_rule_is_named_at_its_lowest_rpc() {
    use ArithKind::*;
    use RxRefusal::*;
    let no_kind = [family::RX_ARITH as u64, 0, 0, 0, 0, 0, 0];
    let before_0 = |t: u64| arith(Add, [back(t + 1), back(1), 0], 0, 0);
    // Rule 2 at op 1, rule 1 at op 2: rule 1's.
    assert_eq!(
        check(&[konst(1), before_0(1), no_kind]),
        refused(2, 1, ArithOneKind)
    );
    // Rule 2 at ops 1 and 2: op 1's.
    assert_eq!(
        check(&[konst(1), before_0(1), before_0(2)]),
        refused(1, 2, Operand)
    );
    // Rule 3 at the first PICK's successor, rule 2 at the last op: rule 2's.
    let c = challenges(false, 1);
    let mut late = with(&c.ops, c.pick, load());
    let at = late.len() as u64;
    late.push(before_0(at));
    assert_eq!(check(&late), refused(at, 2, Operand));
    late.pop();
    assert_eq!(check(&late), refused(c.pick + 1, 3, FirstMark));
    // Programs in section order, rpcs running on: the second's op 1 is rpc 4.
    let fine = vec![konst(1), konst(2), konst(3)];
    let bad = vec![konst(1), before_0(1)];
    assert_eq!(rx_check(&image(&[&fine, &bad])), refused(4, 2, Operand));
    assert_eq!(
        rx_check(&image(&[&fine, &[], &bad])),
        refused(4, 2, Operand)
    );
    // The first program breaking one, though a later one breaks rule 1.
    assert_eq!(
        rx_check(&image(&[&bad, &[no_kind]])),
        refused(1, 2, Operand)
    );
    let error = Operand.at(4);
    assert_eq!(Err(error), refused(4, 2, Operand));
    let said = error.to_string();
    assert!(
        said.contains("rpc 4") && said.contains("rule 2") && said.contains("§3.3"),
        "{said}"
    );
}

/// Derivation runs `rx_check` on an image declaring `RX_RUN`, before the
/// program tables: programs keeping §3.3 derive, one breaking it is refused
/// with its rpc among all the image's, and a program breaking it whose
/// table could not hold it either is refused for the program.
#[test]
fn derivation_refuses_what_rx_check_refuses() {
    use RxRefusal::*;
    let params = common::smallest();
    let c = challenges(true, 1);
    let kept = [every_arith_kind(), duplex(), c.ops];
    let kept: Vec<&[RxRecord]> = kept.iter().map(Vec::as_slice).collect();
    assert!(decode_program(&image(&kept), &params).is_ok());

    let bad = vec![konst(1), arith(ArithKind::Add, [back(2), back(1), 0], 0, 0)];
    let before = duplex().len() as u64;
    assert_eq!(
        decode_program(&image(&[&duplex(), &bad]), &params).unwrap_err(),
        Operand.at(before + 1)
    );

    let mut short: ProgramParams = params;
    short.heights[family::RX_ARITH as usize] = 1 << 12;
    let mut many: Vec<RxRecord> = (0..1u64 << 12).map(konst).collect();
    assert_eq!(
        decode_program(&image(&[&many]), &short).unwrap_err(),
        ProgramError::RxTableTooShort {
            family: family::RX_ARITH,
            ops: 1 << 12,
            height: 1 << 12,
        }
    );
    many.push(arith(
        ArithKind::Add,
        [back((1 << 12) + 1), back(1), 0],
        0,
        0,
    ));
    assert_eq!(
        decode_program(&image(&[&many]), &short).unwrap_err(),
        Operand.at(1 << 12)
    );
}
