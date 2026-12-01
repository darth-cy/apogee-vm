//! `RX_RUN` by what `docs/spec/rx.md` §2, §4.1 and §7 say of a call: each op
//! kind's value, the duplex against the transcript, a state saved and
//! restored across calls, every refusal of §4.1, the entries a traced call
//! records, which the archive checks against the log, and a challenge's
//! member against `pcs-verify`'s known answers and its native sampler. Every
//! program an honest call here runs keeps §3.3: derivation
//! (`program::rx_check`) admits it.

use super::*;
use crate::{trace_run, Execution, GuestIo};
use constants::{ecall, guest_memory};
use field::A64_C5;
use loader::{ProgramImage, Segment, Slot};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::powers;
use pcs_verify::sample::{binomial, Family, Member, Shell, Stream, CHALLENGE_DOMAIN, U192};
use program::rx::IoLane;
use trace::{CycleProfile, FamilyTraces, MemoryEventLog, PhaseTiming, TraceArchive};
use transcript::Transcript;

mod whole;

const KS: u64 = K as u64;
/// Where a test's frame is.
const FRAMES: u32 = guest_memory::RAM_ORIGIN + 0x4000;
/// The data pointer a test's frame carries.
const DATA: u32 = guest_memory::RAM_ORIGIN + 0x8000;

fn no_io() -> GuestIo {
    GuestIo {
        input: Vec::new(),
        advice: Vec::new(),
    }
}

/// An image declaring `RX_RUN`, holding `programs` and no code.
fn image(programs: Vec<Vec<RxRecord>>) -> ProgramImage {
    ProgramImage {
        entry: guest_memory::RAM_ORIGIN,
        segments: Vec::new(),
        slot_base: guest_memory::RAM_ORIGIN,
        slots: Vec::new(),
        delegations: vec![ecall::RX_RUN],
        rx: programs,
    }
}

/// The frame `[PROG, COUNT, DATA, ZERO]` written at `at`, and the call over
/// it: its entries, the frame's words written back.
fn call_at(machine: &mut Machine, at: u32, frame: [u32; 4]) -> Result<RxEntries, EmuError> {
    for (w, word) in (0..).zip(frame) {
        machine.set_word(at + 4 * w, word);
    }
    let call = machine.delegate(ecall::RX_RUN, family::RX_IO, 0, at as u64)?;
    let unchanged: Vec<(u32, u32, u32)> =
        (0..).zip(frame).map(|(w, v)| (at + 4 * w, v, v)).collect();
    assert_eq!(
        call.frame, unchanged,
        "a call writes nothing into its frame"
    );
    Ok(call.rx)
}

/// The call running ops `prog … prog + count − 1` over [`DATA`].
fn call(machine: &mut Machine, prog: u32, count: u32) -> Result<RxEntries, EmuError> {
    call_at(machine, FRAMES, [prog, count, DATA, 0])
}

/// An operand `n` ops back.
fn back(n: u64) -> u64 {
    KS * n
}

/// Op `op`'s lane slot `j`, a port.
fn lane_port(op: u64, j: u64) -> u64 {
    KS * op + LANE + j
}

/// The `k0` with which op `op`'s port op addresses port `at`: `s − at` in
/// `Fp`, so a later op's slot is a negative distance.
fn port_k0(op: u64, at: u64) -> u64 {
    shifted(KS * op, at, 0)
}

fn io(mask: IoMask, base: u64, prev: u64, ka: u64, kb: u64) -> RxRecord {
    let (mask_a, mask_b) = mask.pack();
    RxOp::Io(IoOp {
        mask_a,
        mask_b,
        base,
        prev,
        ka,
        kb,
    })
    .record()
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

fn konst(c0: u64, c1: u64) -> RxRecord {
    arith(ArithKind::Const, [0; 3], c0, c1)
}

/// A port op of `kind` at op `op` addressing port `at`.
fn port_op(kind: ArithKind, op: u64, a: u64, at: u64) -> RxRecord {
    arith(kind, [a, 0, 0], port_k0(op, at), 0)
}

fn table() -> RxRecord {
    let mask = ChalMask {
        table: true,
        ..ChalMask::default()
    };
    RxOp::Chal(ChalOp {
        mask: mask.pack(),
        ..ChalOp::default()
    })
    .record()
}

/// Lane slot `j` of a mask, `lane(j)` each.
fn lanes(lane: impl Fn(usize) -> IoLane) -> [IoLane; LANES] {
    std::array::from_fn(lane)
}

fn fp2(c0: u64, c1: u64) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(c0),
        c1: Fp::from_u64(c1),
    }
}

/// The lane in RAM at `at`, its two words.
fn lane_at(machine: &Machine, at: u32) -> u64 {
    machine.word(at) as u64 | (machine.word(at + 4) as u64) << 32
}

fn permuted(mut state: [Fp; WIDTH]) -> [Fp; WIDTH] {
    transcript::poseidon2_permute(&mut state);
    state
}

fn external(mut state: [Fp; WIDTH]) -> [Fp; WIDTH] {
    transcript::external(&mut state);
    state
}

/// Every `RX_ARITH` kind defines §2.2's value: the arithmetic over `Fp2`,
/// `INV`'s advice, the assertions, `RANGE`, `SPLIT`'s high part and `READ`
/// at its index; and the ports carry lanes between the families: `OUT2` and
/// `OUT1` into an `RX_IO` op's slots, which it stores, and its constants out
/// to `IN1` and `IN2`. An unused operand, read at offset 0, carries the op's
/// own value.
#[test]
fn every_arith_kind_defines_its_value_and_the_ports_carry_lanes() {
    use ArithKind::*;
    let (ka, kb) = (0x77, 0x88);
    let lane = |j| match j {
        0..=2 => IoLane {
            pin: true,
            acc: true,
            st: true,
            ..IoLane::NONE
        },
        3 | 5 => IoLane {
            ka: true,
            pout: true,
            ..IoLane::NONE
        },
        4 => IoLane {
            kb: true,
            pout: true,
            ..IoLane::NONE
        },
        _ => IoLane::NONE,
    };
    let program = vec![
        konst(3, 5),
        konst(7, 0),
        arith(Add, [back(2), back(1), 0], 0, 0),
        arith(Sub, [back(3), back(2), 0], 0, 0),
        arith(Mul, [back(4), back(3), 0], 0, 0),
        arith(MulAdd, [back(5), back(5), back(4)], 0, 0),
        arith(Inv, [back(6), 0, 0], 0, 0),
        arith(Mul, [back(7), back(1), 0], 0, 0),
        konst(1, 0),
        arith(AssertEq, [back(2), back(1), 0], 0, 0),
        arith(Sub, [back(10), back(10), 0], 0, 0),
        arith(AssertZero, [back(1), 0, 0], 0, 0),
        konst(0x1234_5678_9abc_def0, 0),
        konst(0x9abc_def0, 0),
        // `s = 32`: `k0 = 0` and `2^s`, `k1 = 2^(32 − s)`.
        arith(Range, [back(1), 0, 0], 0, 1),
        arith(Split, [back(3), 0, 0], 1 << 32, 1),
        konst(2, 0),
        // Value 2 of the block of three from op 0: op 2's.
        arith(Read, [back(1), back(17), 0], 3, 0),
        port_op(Out2, 18, back(18), lane_port(20, 0)),
        port_op(Out1, 19, back(6), lane_port(20, 2)),
        io(
            IoMask {
                lanes: lanes(lane),
                ..IoMask::default()
            },
            0,
            0,
            ka,
            kb,
        ),
        port_op(In1, 21, 0, lane_port(20, 3)),
        port_op(In2, 22, 0, lane_port(20, 4)),
    ];
    let n = program.len() as u32;
    let image = image(vec![program]);
    assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    let rx = call(&mut machine, 0, n).expect("a call it runs");

    let x = fp2(3, 5);
    let inv = x.inverse().expect("3 + 5x is not 0");
    assert_eq!(x * inv, Fp2::ONE);
    let want = [
        x,
        fp2(7, 0),
        fp2(10, 5),
        fp2(A64_C5 - 4, 5),
        fp2(21, 35),
        // (3 + 5x)² + 7 = 9 + 25·2 + 7 + 30x
        fp2(66, 30),
        inv,
        Fp2::ONE,
        Fp2::ONE,
        Fp2::ONE,
        Fp2::ZERO,
        Fp2::ZERO,
        fp2(0x1234_5678_9abc_def0, 0),
        fp2(0x9abc_def0, 0),
        fp2(0x9abc_def0, 0),
        fp2(0x1234_5678, 0),
        fp2(2, 0),
        fp2(10, 5),
        x,
        fp2(0x9abc_def0, 0),
        fp2(ka, 0),
        fp2(kb, ka),
    ];
    assert_eq!(rx.arith.len(), want.len());
    let ops = (0..20).chain([21, 22]);
    for ((carry, want), i) in rx.arith.iter().zip(want).zip(ops) {
        assert_eq!((carry.i, carry.rpc, carry.dp), (i, i, DATA as u64));
        assert_eq!(carry.o, pair(want), "op {i}'s value");
    }
    // Unused operands are the op's own value; INV's b is its value; READ's
    // a is its index and b the value it reads.
    let own = rx.arith[0].o;
    assert_eq!([rx.arith[0].a, rx.arith[0].b, rx.arith[0].c], [own; 3]);
    assert_eq!(
        [rx.arith[2].a, rx.arith[2].b, rx.arith[2].c],
        [pair(x), pair(fp2(7, 0)), pair(fp2(10, 5))]
    );
    assert_eq!([rx.arith[6].a, rx.arith[6].b], [pair(x), pair(inv)]);
    assert_eq!(
        [rx.arith[17].a, rx.arith[17].b],
        [pair(fp2(2, 0)), pair(fp2(10, 5))]
    );

    // The IO op read its three slots, stored them, and sent its constants.
    let [op] = &rx.io[..] else {
        panic!("one RX_IO op")
    };
    assert_eq!((op.base, op.carry.i, op.carry.op), (DATA, 20, true));
    assert_eq!(op.carry.x, [0; WIDTH], "no state");
    assert_eq!(op.carry.ports, [3, 5, 0x9abc_def0, 0, 0, 0, 0, 0]);
    for (j, value) in [3u64, 5, 0x9abc_def0].into_iter().enumerate() {
        let at = DATA + 8 * j as u32;
        assert_eq!(op.words[2 * j], Some((at, 0, value as u32)));
        assert_eq!(op.words[2 * j + 1], Some((at + 4, 0, 0)));
        assert_eq!(lane_at(&machine, at), value, "lane {j} stored");
    }
    assert!(op.words[6..].iter().all(Option::is_none));
    assert!(rx.chal.is_empty() && rx.rounds.is_empty());
}

/// An `RX_IO` op does a rate block of the duplex: from the initial state it
/// absorbs a message's tag and length from its constants and the rest from
/// RAM, and permutes, and the next op squeezes; the challenge two ports carry
/// to `IN2` is the transcript's own. Its `RX_ROUNDS` entry carries `M_E·Y`.
#[test]
fn io_ops_absorb_squeeze_and_permute_as_the_transcript_does() {
    let (tag, tag2) = (11, 12);
    let xs = [0x1111, A64_C5 - 1, 0x3333];
    let mut t = Transcript::new();
    t.append_scalars(tag, &xs.map(Fp::from_u64));
    let challenge = t.challenge(tag2);

    let absorb = |j| match j {
        0 => IoLane {
            ka: true,
            ar: true,
            ..IoLane::NONE
        },
        1 => IoLane {
            kb: true,
            ar: true,
            ..IoLane::NONE
        },
        2..=5 => IoLane {
            ar: true,
            ..IoLane::LOAD
        },
        _ => IoLane::NONE,
    };
    let squeeze = |j| IoLane {
        sq: j < 2,
        ..IoLane::NONE
    };
    let program = vec![
        io(
            IoMask {
                fresh: true,
                perm: true,
                lanes: lanes(absorb),
                ..IoMask::default()
            },
            0,
            0,
            tag,
            xs.len() as u64,
        ),
        io(
            IoMask {
                rd: true,
                lanes: lanes(squeeze),
                ..IoMask::default()
            },
            0,
            KS,
            0,
            0,
        ),
        port_op(ArithKind::In2, 2, 0, KS + SQUEEZE),
    ];
    let image = image(vec![program]);
    assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    let ram = [xs[0], xs[1], xs[2], tag2];
    for (j, lane) in (2u32..).zip(ram) {
        let (lo, hi) = lane_words(Fp::from_u64(lane));
        machine.set_word(DATA + 8 * j, lo);
        machine.set_word(DATA + 8 * j + 4, hi);
    }
    let rx = call(&mut machine, 0, 3).expect("a call it runs");

    let iv = transcript::initial_state();
    let mut y = iv;
    for (k, lane) in [tag, xs.len() as u64, xs[0], xs[1], xs[2], tag2]
        .into_iter()
        .enumerate()
    {
        y[k] = Fp::from_u64(lane);
    }
    assert_eq!(rx.arith.len(), 1);
    assert_eq!(rx.arith[0].o, pair(challenge), "the transcript's challenge");
    assert_eq!(
        rx.rounds,
        [RoundsCarry {
            i: 0,
            narrow: false,
            u: external(y).map(Fp::to_u64),
        }]
    );
    let [absorbing, squeezing] = &rx.io[..] else {
        panic!("two RX_IO ops")
    };
    assert_eq!(absorbing.carry.x, iv.map(Fp::to_u64));
    assert_eq!(squeezing.carry.x, permuted(y).map(Fp::to_u64));
    assert_eq!((absorbing.base, squeezing.base), (DATA, DATA));
    for (w, word) in absorbing.words.iter().enumerate() {
        let at = DATA + 4 * w as u32;
        let loaded = (4..12)
            .contains(&w)
            .then(|| (at, machine.word(at), machine.word(at)));
        assert_eq!(*word, loaded, "word {w}: loads, written back");
    }
    assert!(squeezing.words.iter().all(Option::is_none));
}

/// A state crosses calls through RAM (§2.3): saved by `xr` then `xc` with
/// `st`, restored by `fresh` and `ar` from RAM, then `rd` and `ac` from RAM.
/// The state the restoring call's last op reads is the saved one.
#[test]
fn a_state_saved_by_xr_and_xc_is_restored_by_ar_and_ac() {
    let (rate, capacity) = ((DATA + 0x100) as u64, (DATA + 0x140) as u64);
    let absorb = |j| match j {
        0 => IoLane {
            ka: true,
            ar: true,
            ..IoLane::NONE
        },
        1 => IoLane {
            kb: true,
            ar: true,
            ..IoLane::NONE
        },
        _ => IoLane::NONE,
    };
    let save = |xr: bool| {
        move |_| IoLane {
            acc: true,
            st: true,
            xr,
            xc: !xr,
            ..IoLane::NONE
        }
    };
    let restore = |rate: bool| {
        move |_| IoLane {
            ar: rate,
            ac: !rate,
            ..IoLane::LOAD
        }
    };
    let saving = vec![
        io(
            IoMask {
                fresh: true,
                perm: true,
                lanes: lanes(absorb),
                ..IoMask::default()
            },
            0,
            0,
            5,
            6,
        ),
        io(
            IoMask {
                rd: true,
                keep: true,
                abs: true,
                lanes: lanes(save(true)),
                ..IoMask::default()
            },
            rate,
            KS,
            0,
            0,
        ),
        io(
            IoMask {
                rd: true,
                abs: true,
                lanes: lanes(save(false)),
                ..IoMask::default()
            },
            capacity,
            KS,
            0,
            0,
        ),
    ];
    let restoring = vec![
        io(
            IoMask {
                fresh: true,
                keep: true,
                abs: true,
                lanes: lanes(restore(true)),
                ..IoMask::default()
            },
            rate,
            0,
            0,
            0,
        ),
        io(
            IoMask {
                rd: true,
                keep: true,
                abs: true,
                lanes: lanes(restore(false)),
                ..IoMask::default()
            },
            capacity,
            KS,
            0,
            0,
        ),
        io(
            IoMask {
                rd: true,
                ..IoMask::default()
            },
            0,
            KS,
            0,
            0,
        ),
    ];
    let image = image(vec![saving, restoring]);
    assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);

    let iv = transcript::initial_state();
    let mut y = iv;
    (y[0], y[1]) = (Fp::from_u64(5), Fp::from_u64(6));
    let state = permuted(y).map(Fp::to_u64);
    let saved = call(&mut machine, 0, 3).expect("the saving call");
    assert_eq!(saved.io[1].carry.x, state);
    assert_eq!(saved.io[2].carry.x, state, "op 1 kept what it read");
    for j in 0..LANES {
        assert_eq!(lane_at(&machine, rate as u32 + 8 * j as u32), state[j]);
        assert_eq!(
            lane_at(&machine, capacity as u32 + 8 * j as u32),
            state[LANES + j]
        );
    }

    let restored = call(&mut machine, 3, 3).expect("the restoring call");
    let half: [u64; WIDTH] = std::array::from_fn(|k| match k < LANES {
        true => state[k],
        false => iv[k].to_u64(),
    });
    let read: Vec<[u64; WIDTH]> = restored.io.iter().map(|op| op.carry.x).collect();
    assert_eq!(read, [iv.map(Fp::to_u64), half, state]);
    assert_eq!(restored.io[2].carry.rpc, 5);
    assert!(
        restored.rounds.is_empty(),
        "keep sends nothing to RX_ROUNDS"
    );
}

/// The frame's refusals (§4.1): `COUNT` at `2^20`, `ZERO` nonzero, an op
/// past the image's programs, and a frame reaching the advice. `n = 0` runs
/// nothing and names no op.
#[test]
fn the_frame_is_refused_where_its_caller_owes_otherwise() {
    let image = image(vec![vec![konst(1, 0)]]);
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    let refused = |detail| Err(EmuError::DelegationFrame { pc: 0, detail });
    let mut frame = |at: u32, words: [u32; 4]| call_at(&mut machine, at, words);

    assert_eq!(
        frame(FRAMES, [0, MAX_OPS, DATA, 0]),
        refused("rx_run's count is not below 2^20")
    );
    assert_eq!(
        frame(FRAMES, [0, 1, DATA, 1]),
        refused("rx_run's ZERO word is not 0")
    );
    for (prog, count) in [(0, 2), (1, 1), (u32::MAX, 1)] {
        assert_eq!(
            frame(FRAMES, [prog, count, DATA, 0]),
            refused("rx_run runs an op past the image's programs")
        );
    }
    assert_eq!(frame(FRAMES, [7, 0, DATA, 0]), Ok(RxEntries::default()));
    assert_eq!(
        frame(FRAMES, [0, 1, DATA, 0]).map(|rx| rx.arith.len()),
        Ok(1)
    );
    // The frame's last word must lie below the advice, as a store's.
    let at = guest_memory::ADVICE_ORIGIN - 12;
    assert_eq!(
        frame(at, [0, 1, DATA, 0]),
        Err(EmuError::OutOfBounds {
            pc: 0,
            addr: at as u64
        })
    );
    let at = guest_memory::ADVICE_ORIGIN - 16;
    assert_eq!(frame(at, [0, 1, DATA, 0]).map(|rx| rx.arith.len()), Ok(1));
}

/// A call refused: what for, its ops, from which op, how many, and the two
/// words at [`DATA`].
type Refusal = (&'static str, Vec<RxRecord>, u32, u32, [u32; 2]);

/// Each op the caller owes §4.1 otherwise is refused by name, before RAM
/// changes: reads of nothing written, writes nobody reads, `INV` of 0, the
/// assertions, the bounds, non-base values, the lanes' alignment,
/// canonicity and single access, and masks the executor cannot read; and a
/// lane no load could read as `OutOfBounds`.
#[test]
fn each_op_its_caller_owes_otherwise_is_refused() {
    use ArithKind::*;
    let load = |base: u64, abs: bool| {
        io(
            IoMask {
                abs,
                lanes: lanes(|j| if j == 0 { IoLane::LOAD } else { IoLane::NONE }),
                ..IoMask::default()
            },
            base,
            0,
            0,
            0,
        )
    };
    let only = |lane: IoLane, mask: IoMask| {
        io(
            IoMask {
                lanes: lanes(|j| if j == 0 { lane } else { IoLane::NONE }),
                ..mask
            },
            0,
            KS,
            1,
            2,
        )
    };
    let fresh_keep = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    let (s16, top) = (1u64 << 16, 1u64 << 16);
    let at_p = [0xFFFF_FFC5, 0xFFFF_FFFF];
    let cases: Vec<Refusal> = vec![
        (
            "rx_run reads a value no earlier op of the call defined",
            vec![konst(1, 0), arith(Add, [back(1), back(1), 0], 0, 0)],
            1,
            1,
            [0; 2],
        ),
        (
            "rx_run reads a value no earlier op of the call defined",
            vec![load(0, false), arith(Add, [back(1), back(1), 0], 0, 0)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's RX_ARITH op uses its own value as an operand",
            vec![konst(1, 0), arith(Add, [back(1), 0, 0], 0, 0)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run inverts 0",
            vec![konst(0, 0), arith(Inv, [back(1), 0, 0], 0, 0)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's INV reads b at an offset other than 0",
            vec![
                konst(2, 0),
                konst(3, 0),
                arith(Inv, [back(2), back(1), 0], 0, 0),
            ],
            0,
            3,
            [0; 2],
        ),
        (
            "rx_run's ASSERT_EQ fails",
            vec![
                konst(1, 0),
                konst(2, 0),
                arith(AssertEq, [back(2), back(1), 0], 0, 0),
            ],
            0,
            3,
            [0; 2],
        ),
        (
            "rx_run's ASSERT_ZERO fails",
            vec![konst(0, 1), arith(AssertZero, [back(1), 0, 0], 0, 0)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's RANGE value is outside its bound",
            vec![konst(top, 0), arith(Range, [back(1), 0, 0], 0, s16)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's RANGE value is not a base value",
            vec![konst(1, 1), arith(Range, [back(1), 0, 0], 0, s16)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's SPLIT value is not a base value",
            vec![konst(1, 1), arith(Split, [back(1), 0, 0], 1 << 16, s16)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's READ index is outside its block",
            vec![
                konst(5, 0),
                konst(6, 0),
                konst(2, 0),
                arith(Read, [back(1), back(3), 0], 2, 0),
            ],
            0,
            4,
            [0; 2],
        ),
        (
            "rx_run's OUT1 value is not a base value",
            vec![
                konst(1, 1),
                port_op(Out1, 1, back(1), lane_port(2, 0)),
                load(0, false),
            ],
            0,
            3,
            [0; 2],
        ),
        (
            "rx_run reads a tuple no earlier op of the call wrote",
            vec![port_op(In1, 0, 0, lane_port(0, 0))],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run reads a tuple no earlier op of the call wrote",
            vec![only(
                IoLane::NONE,
                IoMask {
                    rd: true,
                    ..IoMask::default()
                },
            )],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run writes a tuple no op of the call reads",
            vec![konst(1, 0), port_op(Out1, 1, back(1), lane_port(2, 0))],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run writes a tuple no op of the call reads",
            vec![only(IoLane::NONE, fresh_keep)],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run writes a tuple twice",
            vec![
                konst(1, 0),
                port_op(Out1, 1, back(1), lane_port(3, 0)),
                port_op(Out1, 2, back(2), lane_port(3, 0)),
                only(
                    IoLane {
                        pin: true,
                        ..IoLane::NONE
                    },
                    IoMask::default(),
                ),
            ],
            0,
            4,
            [0; 2],
        ),
        (
            // Pair 0 of an output state is `(ka, ka)`, not a lane.
            "rx_run reads a port whose tuple is not a lane",
            vec![
                io(
                    IoMask {
                        fresh: true,
                        keep: true,
                        lanes: lanes(|_| IoLane {
                            ka: true,
                            ar: true,
                            ..IoLane::NONE
                        }),
                        ..IoMask::default()
                    },
                    0,
                    0,
                    9,
                    0,
                ),
                port_op(In1, 1, 0, OUTPUT),
            ],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run's RX_IO lanes are not word-aligned",
            vec![load((DATA + 2) as u64, true)],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run loads a lane at or above p",
            vec![load(0, false)],
            0,
            1,
            at_p,
        ),
        (
            "rx_run accesses a word twice",
            vec![load(0, false), load(0, false)],
            0,
            2,
            [0; 2],
        ),
        (
            "rx_run accesses a word twice",
            vec![load(FRAMES as u64 + 8, true)],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_ARITH op is not one kind",
            vec![[
                family::RX_ARITH as u64,
                Add.mask() | Sub.mask(),
                0,
                0,
                0,
                0,
                0,
            ]],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_IO op reads two states",
            vec![only(
                IoLane::NONE,
                IoMask {
                    fresh: true,
                    rd: true,
                    ..IoMask::default()
                },
            )],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_IO op has two outputs",
            vec![only(
                IoLane::NONE,
                IoMask {
                    perm: true,
                    ..fresh_keep
                },
            )],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_IO op names two sources for one lane",
            vec![only(
                IoLane {
                    ka: true,
                    kb: true,
                    ..IoLane::NONE
                },
                IoMask::default(),
            )],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_IO mask has a bit past its packing",
            vec![[family::RX_IO as u64, 1 << 60, 0, 0, 0, 0, 0]],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_CHAL op is not one kind",
            vec![[family::RX_CHAL as u64, 0b11, 0, 0, 0, 0, 0]],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run's RX_CHAL mask has a bit past its packing",
            vec![[family::RX_CHAL as u64, 1 << 20, 0, 0, 0, 0, 0]],
            0,
            1,
            [0; 2],
        ),
        (
            "rx_run runs a record the loader refuses",
            vec![[family::RX_CHAL as u64, 1, 0, 0, 0, 0, 1]],
            0,
            1,
            [0; 2],
        ),
        (
            // A TABLE at `d = K` reads op 1's store, which is RX_ARITH's.
            "rx_run reads an entry no TABLE op of the call defined",
            vec![konst(3, 4), port_op(Out2, 1, back(1), lane_port(2, 0)), {
                let mut t = table();
                t[2] = KS;
                t
            }],
            0,
            3,
            [0; 2],
        ),
    ];
    for (detail, program, prog, count, data) in cases {
        let image = image(vec![program]);
        let io_ = no_io();
        let mut machine = Machine::new(&image, &io_);
        machine.set_word(DATA, data[0]);
        machine.set_word(DATA + 4, data[1]);
        assert_eq!(
            call(&mut machine, prog, count),
            Err(EmuError::DelegationFrame { pc: 0, detail }),
            "{detail}"
        );
    }

    // Each refusal's boundary runs: a lane of `p − 1`, `RANGE` at `2^16 − 1`
    // and `READ` at the block's last value.
    let runs = |program: Vec<RxRecord>, data: [u32; 2]| {
        let n = program.len() as u32;
        let image = image(vec![program]);
        assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
        let io_ = no_io();
        let mut machine = Machine::new(&image, &io_);
        machine.set_word(DATA, data[0]);
        machine.set_word(DATA + 4, data[1]);
        call(&mut machine, 0, n).expect("a call at its boundary")
    };
    let below_p = runs(vec![load(0, false)], [0xFFFF_FFC4, 0xFFFF_FFFF]);
    assert_eq!(
        below_p.io[0].words[..2],
        [
            Some((DATA, 0xFFFF_FFC4, 0xFFFF_FFC4)),
            Some((DATA + 4, 0xFFFF_FFFF, 0xFFFF_FFFF))
        ]
    );
    let range = runs(
        vec![konst(top - 1, 0), arith(Range, [back(1), 0, 0], 0, s16)],
        [0; 2],
    );
    assert_eq!(range.arith[1].o, pair(fp2(top - 1, 0)));
    let read = runs(
        vec![
            konst(5, 0),
            konst(6, 0),
            konst(1, 0),
            arith(Read, [back(1), back(3), 0], 2, 0),
        ],
        [0; 2],
    );
    assert_eq!(read.arith[3].o, pair(fp2(6, 0)));

    // A lane no load could read: address 0, and the advice past what the
    // host supplied.
    for at in [0, guest_memory::ADVICE_ORIGIN] {
        let image = image(vec![vec![load(at as u64, true)]]);
        let io_ = no_io();
        let mut machine = Machine::new(&image, &io_);
        assert_eq!(
            call(&mut machine, 0, 1),
            Err(EmuError::OutOfBounds {
                pc: 0,
                addr: at as u64
            })
        );
    }

    // A store before a refusal leaves RAM as it was.
    let store = only(
        IoLane {
            ka: true,
            st: true,
            ..IoLane::LOAD
        },
        IoMask::default(),
    );
    let image = image(vec![vec![store, port_op(In1, 1, 0, lane_port(1, 0))]]);
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    assert!(call(&mut machine, 0, 2).is_err());
    assert_eq!(lane_at(&machine, DATA), 0, "nothing stored");
    assert_eq!(call(&mut machine, 0, 1).map(|rx| rx.io.len()), Ok(1));
    assert_eq!(lane_at(&machine, DATA), 1, "ka stored");
}

/// A `TABLE` op's entry is the lanes an `OUT2` sends to its ports, and its
/// row reads its own entry at every slot.
#[test]
fn a_table_entry_is_the_lanes_its_ports_carry() {
    let program = vec![
        konst(3, 4),
        port_op(ArithKind::Out2, 1, back(1), lane_port(2, 0)),
        table(),
    ];
    let image = image(vec![program]);
    assert_eq!(program::rx_check(&image), Ok(()), "derivation admits it");
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    let rx = call(&mut machine, 0, 3).expect("a call it runs");
    let [entry] = &rx.chal[..] else {
        panic!("one RX_CHAL op")
    };
    assert_eq!((entry.i, entry.rpc, entry.dp), (2, 2, DATA as u64));
    assert_eq!(entry.reads, [[3, 4]; SLOTS]);
    assert_eq!(entry.sums, ChalSums::default());
    assert_eq!(
        entry.to_carry()[ChalCarry::SLOTS..],
        [0; ChalCarry::LEN - ChalCarry::SLOTS]
    );
}

// ---------------------------------------------------------------------------
// A traced call
// ---------------------------------------------------------------------------

/// The traced run's program (rx.md §2.3, §2.2): op 0 absorbs two RAM lanes
/// from the initial state and permutes, op 1 squeezes two lanes, `IN2`
/// takes them as `v`, `MULADD` makes `6v`, `OUT2` sends it to op 6, which
/// stores it at `DATA + 16`.
fn traced_program() -> Vec<RxRecord> {
    use ArithKind::*;
    vec![
        io(
            IoMask {
                fresh: true,
                perm: true,
                lanes: lanes(|j| match j < 2 {
                    true => IoLane {
                        ar: true,
                        ..IoLane::LOAD
                    },
                    false => IoLane::NONE,
                }),
                ..IoMask::default()
            },
            0,
            0,
            0,
            0,
        ),
        io(
            IoMask {
                rd: true,
                lanes: lanes(|j| IoLane {
                    sq: j < 2,
                    ..IoLane::NONE
                }),
                ..IoMask::default()
            },
            0,
            KS,
            0,
            0,
        ),
        port_op(In2, 2, 0, KS + SQUEEZE),
        konst(5, 0),
        arith(MulAdd, [back(2), back(1), back(2)], 0, 0),
        port_op(Out2, 5, back(1), lane_port(6, 0)),
        io(
            IoMask {
                lanes: lanes(|j| IoLane {
                    pin: j < 2,
                    acc: j < 2,
                    st: j < 2,
                    ..IoLane::NONE
                }),
                ..IoMask::default()
            },
            16,
            0,
            0,
            0,
        ),
    ]
}

/// The words at [`DATA`] the traced run's op 0 loads.
const TRACED_DATA: [u32; 4] = [0x10, 0x20, 0x30, 0x40];

/// A traced guest: its image, its I/O, and what the tracer returns.
type Traced = (
    ProgramImage,
    GuestIo,
    (FamilyTraces, MemoryEventLog, CycleProfile, Execution),
);

/// A guest whose one `RX_RUN` call runs [`traced_program`], traced.
fn traced() -> Traced {
    trace_program(traced_program(), &TRACED_DATA)
}

/// A guest whose one `RX_RUN` call runs `program` over [`DATA`], which holds
/// `data`, traced.
fn trace_program(program: Vec<RxRecord>, data: &[u32]) -> Traced {
    // `lui a0, FRAMES`, `li a7, RX_RUN`, the call, then `exit(0)`.
    let (a0, a7) = (10, 17);
    let addi = |rd: u32, rs1: u32, imm: u32| imm << 20 | rs1 << 15 | rd << 7 | 0x13;
    let code = [
        FRAMES | a0 << 7 | 0x37,
        addi(a7, 0, ecall::RX_RUN),
        0x73,
        addi(a7, 0, ecall::EXIT),
        addi(a0, 0, 0),
        0x73,
    ];
    let segment = |vaddr: u32, words: &[u32]| Segment {
        vaddr,
        mem_len: 4 * words.len() as u32,
        bytes: words.iter().flat_map(|w| w.to_le_bytes()).collect(),
    };
    let frame = [0, program.len() as u32, DATA, 0];
    let mut segments = vec![
        segment(guest_memory::RAM_ORIGIN, &code),
        segment(FRAMES, &frame),
    ];
    if !data.is_empty() {
        segments.push(segment(DATA, data));
    }
    let image = ProgramImage {
        entry: guest_memory::RAM_ORIGIN,
        segments,
        slot_base: guest_memory::RAM_ORIGIN,
        slots: code
            .iter()
            .flat_map(|&word| {
                let first = Slot::Instruction {
                    word,
                    compressed: false,
                };
                [first, Slot::MidInstruction]
            })
            .collect(),
        delegations: vec![ecall::RX_RUN],
        rx: vec![program],
    };
    let io = no_io();
    let params = program::ProgramParams::defaults();
    let (tables, config) = program::decode_program(&image, &params).expect("a program");
    let run = trace_run(&image, &io, &tables, &config).expect("a run");
    (image, io, run)
}

/// A traced call records §7's entries: `RX_IO` the frame's, its four words
/// and twelve absent slots, then each IO op's sixteen, absent where it
/// accesses none; `RX_ARITH` an entry an op; `RX_ROUNDS` one a permutation;
/// each its carry. The log balances, and the archive checks every `RX_IO`
/// word against it.
#[test]
fn a_traced_call_records_its_entries_and_the_archive_checks_their_words() {
    let (image, io, (traces, log, profile, execution)) = traced();
    assert_eq!(execution.exit_code, 0);
    let buffer = |f| traces.delegation(f).expect("RX_RUN's four buffers");
    let (io_buf, arith, chal, rounds) = (
        buffer(family::RX_IO),
        buffer(family::RX_ARITH),
        buffer(family::RX_CHAL),
        buffer(family::RX_ROUNDS),
    );
    assert_eq!(
        (io_buf.len(), arith.len(), chal.len(), rounds.len()),
        (4, 4, 0, 1)
    );
    assert_eq!(io_buf.words.len(), IO_WORDS);
    assert!(arith.words.is_empty() && rounds.words.is_empty());
    // The call is cycle 3's: `lui`, `addi`, then the ecall.
    for buf in [io_buf, arith, rounds] {
        assert!(buf.cycle.iter().all(|c| *c == 3));
    }
    assert_eq!(io_buf.base, [FRAMES, DATA, DATA, DATA + 16]);
    assert_eq!(arith.base, [0; 4]);
    let word = |e: usize, w: usize| {
        let q = &io_buf.words[w];
        (q.addr[e], q.read_value[e], q.write_value[e])
    };
    let absent = |e: usize, w: usize| {
        let q = &io_buf.words[w];
        Query {
            addr: q.addr[e],
            read_ts: q.read_ts[e],
            read_value: q.read_value[e],
            write_value: q.write_value[e],
        } == Query::ABSENT
    };
    let carry = |buf: &trace::DelegationTrace, e: usize| -> Vec<u64> {
        buf.carry.iter().map(|c| c[e]).collect()
    };

    // The frame: its words read and written back, nothing carried.
    let frame = [0, 7, DATA as u64, 0];
    for (w, v) in frame.into_iter().enumerate() {
        assert_eq!(word(0, w), (FRAMES + 4 * w as u32, v, v));
    }
    assert!((4..IO_WORDS).all(|w| absent(0, w)));
    assert_eq!(carry(io_buf, 0), IoCarry::FRAME.to_carry());

    // Op 0 loads two lanes; op 1 touches no word; op 6 stores `6v`.
    for (w, v) in TRACED_DATA.into_iter().enumerate() {
        assert_eq!(word(1, w), (DATA + 4 * w as u32, v as u64, v as u64));
    }
    assert!((4..IO_WORDS).all(|w| absent(1, w)));
    assert!((0..IO_WORDS).all(|w| absent(2, w)));
    let lane =
        |k: usize| Fp::from_u64(TRACED_DATA[2 * k] as u64 | (TRACED_DATA[2 * k + 1] as u64) << 32);
    let iv = transcript::initial_state();
    let mut y = iv;
    (y[0], y[1]) = (lane(0), lane(1));
    let out = permuted(y);
    let v = Fp2 {
        c0: out[0],
        c1: out[1],
    };
    let six = v * fp2(5, 0) + v;
    for (w, (lo, hi)) in [lane_words(six.c0), lane_words(six.c1)]
        .into_iter()
        .enumerate()
    {
        let at = DATA + 16 + 8 * w as u32;
        assert_eq!(word(3, 2 * w), (at, 0, lo as u64));
        assert_eq!(word(3, 2 * w + 1), (at + 4, 0, hi as u64));
    }
    assert!((4..IO_WORDS).all(|w| absent(3, w)));

    let ios: Vec<IoCarry> = (0..4)
        .map(|e| IoCarry::from_carry(&carry(io_buf, e)))
        .collect();
    assert_eq!(
        ios.iter()
            .map(|c| (c.i, c.rpc, c.dp, c.op))
            .collect::<Vec<_>>(),
        [
            (0, 0, 0, false),
            (0, 0, DATA as u64, true),
            (1, 1, DATA as u64, true),
            (6, 6, DATA as u64, true)
        ]
    );
    assert_eq!(ios[1].x, iv.map(Fp::to_u64));
    assert_eq!(ios[2].x, out.map(Fp::to_u64));
    assert_eq!(
        ios[3].ports,
        [six.c0.to_u64(), six.c1.to_u64(), 0, 0, 0, 0, 0, 0]
    );

    let ariths: Vec<ArithCarry> = (0..4)
        .map(|e| ArithCarry::from_carry(&carry(arith, e)))
        .collect();
    assert_eq!(
        ariths.iter().map(|c| (c.i, c.o)).collect::<Vec<_>>(),
        [
            (2, pair(v)),
            (3, pair(fp2(5, 0))),
            (4, pair(six)),
            (5, pair(six))
        ]
    );
    assert_eq!(
        RoundsCarry::from_carry(&carry(rounds, 0)),
        RoundsCarry {
            i: 0,
            narrow: false,
            u: external(y).map(Fp::to_u64),
        }
    );
    let counted = |f| {
        profile
            .counts
            .iter()
            .find(|(g, _)| *g == f)
            .map(|(_, n)| *n)
    };
    assert_eq!(
        [
            family::RX_IO,
            family::RX_ARITH,
            family::RX_CHAL,
            family::RX_ROUNDS
        ]
        .map(counted),
        [Some(4), Some(4), Some(0), Some(16)]
    );

    let initial = trace::InitialMemory {
        image: &image,
        public_input: &io.input,
        advice: &io.advice,
    };
    log.self_check(&initial).expect("one memory");
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        execution.io,
        io.advice.clone(),
        PhaseTiming { wall_nanos: 0 },
    );
}

/// An `RX_IO` entry's word moved to another address no longer matches the
/// log's event for it: the archive refuses the parts.
#[test]
#[should_panic(expected = "disagrees with the row")]
fn an_rx_io_word_moved_is_refused_by_the_archive() {
    let (_, io, (mut traces, log, profile, execution)) = traced();
    let buffer = traces
        .delegations
        .iter_mut()
        .find(|t| t.family == family::RX_IO)
        .expect("RX_IO's buffer");
    // Op 0's first word, entry 1, moved onto its second's address.
    buffer.words[0].addr[1] += 4;
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        execution.io,
        io.advice,
        PhaseTiming { wall_nanos: 0 },
    );
}

// ---------------------------------------------------------------------------
// The challenges
// ---------------------------------------------------------------------------

/// `pcs-verify`'s known answers for the whole-shell sampler, computed with
/// Python's integers by a script that shares no code with this workspace.
const SHELL_VECTORS: &str = include_str!("../../../pcs-verify/tests/vectors/shell.txt");

/// `FAMILY_64`, or `FAMILY_128`.
fn family_of(fam64: bool) -> Family {
    match fam64 {
        true => FAMILY_64,
        false => FAMILY_128,
    }
}

/// An `RX_CHAL` op of `mask`'s bits and these fields.
fn chal_op(mask: ChalMask, d: u64, kb: u64, w: u64, i: u64) -> RxRecord {
    RxOp::Chal(ChalOp {
        mask: mask.pack(),
        d,
        kb,
        w,
        i,
    })
    .record()
}

/// A `CHECK`'s mask, `FAMILY_64`'s or `FAMILY_128`'s.
fn check_mask(fam64: bool) -> ChalMask {
    ChalMask {
        k128: !fam64,
        k64: fam64,
        ..ChalMask::default()
    }
}

/// A challenge's `PICK`s by rx.md §3.3's rule 3: the `r`-th at `kb = 7r`,
/// `w = 2^kb`, `min(7, P − kb)` slots used, the first marked `first`; each
/// `d` 0, for its program to set.
fn picks(fam64: bool) -> Vec<(ChalOp, ChalMask)> {
    let positions = family_of(fam64).s() as u64;
    (0..positions)
        .step_by(SLOTS)
        .map(|kb| {
            let mut bin = [false; SLOTS];
            bin[..(positions - kb).min(SLOTS as u64) as usize].fill(true);
            let mask = ChalMask {
                pick: true,
                first: kb == 0,
                fam64,
                bin,
                ..ChalMask::default()
            };
            let op = ChalOp {
                mask: mask.pack(),
                d: 0,
                kb,
                w: 1 << kb,
                i: 0,
            };
            (op, mask)
        })
        .collect()
}

/// An RX program under construction, its ops by index.
#[derive(Default)]
struct Program(Vec<RxRecord>);

impl Program {
    /// The next op's index.
    fn next(&self) -> u64 {
        self.0.len() as u64
    }

    /// Append `op`, returning its index.
    fn push(&mut self, op: RxRecord) -> u64 {
        self.0.push(op);
        self.next() - 1
    }

    /// `values` as a block of consecutive `TABLE` entries, each a `CONST` an
    /// `OUT2` sends to its `TABLE`'s ports; returns the first `TABLE`'s op.
    fn entries(&mut self, values: &[Fp2]) -> u64 {
        let n = values.len() as u64;
        for v in values {
            self.push(konst(v.c0.to_u64(), v.c1.to_u64()));
        }
        let first = self.next() + n;
        for k in 0..n {
            let at = self.next();
            self.push(port_op(
                ArithKind::Out2,
                at,
                back(n),
                lane_port(first + k, 0),
            ));
        }
        for _ in 0..n {
            self.push(table());
        }
        first
    }

    /// A challenge of `fam64`'s family: its `PICK`s over the power block
    /// whose first `TABLE` is op `block`, its `CHECK` at `coordinate` reading
    /// the root and nonce `TABLE`s from op `fold`, then an `IN2` taking `c(α)`
    /// from the `CHECK`'s ports. Returns the first `PICK`'s op, the `CHECK`'s
    /// and the `IN2`'s.
    fn challenge(
        &mut self,
        fam64: bool,
        block: u64,
        fold: u64,
        coordinate: u64,
    ) -> (u64, u64, u64) {
        let first = self.next();
        for (op, mask) in picks(fam64) {
            let at = self.next();
            self.push(chal_op(mask, back(at - block), op.kb, op.w, 0));
        }
        let check = self.next();
        self.push(chal_op(
            check_mask(fam64),
            back(check - fold),
            0,
            0,
            coordinate,
        ));
        let take = self.push(port_op(ArithKind::In2, check + 1, 0, lane_port(check, 0)));
        (first, check, take)
    }
}

/// What `pcs_verify` draws natively for coordinate `coordinate` of a fold at
/// `root` and `nonce`: lanes 0–3 of block 0 of the coordinate's stream, the
/// quotient `⌊N/|C_0|⌋` and the member.
fn native(fam64: bool, root: Fp2, nonce: u64, coordinate: u64) -> ([Fp; 4], u64, Member) {
    let key = [
        root.c0,
        root.c1,
        Fp::from_u64(nonce),
        Fp::from_u64(coordinate),
    ];
    let block = Stream::block(key, CHALLENGE_DOMAIN, 0);
    let shell = Shell::new(family_of(fam64));
    let (k, index) = shell
        .split(U192::from_lanes([block[0], block[1], block[2]]))
        .expect("a coordinate refuses its nonce one time in 2^62.9");
    let k = k.to_u64().expect("k is below K, below 2^64");
    (
        [block[0], block[1], block[2], block[3]],
        k,
        shell.unrank(index),
    )
}

/// The sums a challenge's `PICK`s leave after its first `upto` positions,
/// from its member alone (rx.md §4.3, §5.4): `acc` over the powers `pows`;
/// each piece of the positions' binomial entries summed, the entries by
/// `pcs_verify`'s binomials; the positions' signs at their weights; the last
/// position a whole `PICK` took, 0 after one leaving slot 6 unused; the
/// twos; and the start before any position.
fn sums_after(member: &Member, fam64: bool, pows: &[Fp2], upto: usize) -> ChalSums {
    if upto == 0 {
        return ChalSums::START;
    }
    let sparse = member.sparse();
    let word = u128::from(u32::MAX);
    let mut acc = Fp2::ZERO;
    let (mut s, mut j) = ([0u64; 3], 0u64);
    for k in 1..=upto {
        let (c, coef) = (sparse.pos[k - 1] as usize, sparse.coef[k - 1]);
        let m = Fp::from_u64(u64::from(coef.unsigned_abs()));
        acc += pows[c] * if coef < 0 { -m } else { m };
        let two = member.twos.contains(&(k as u32 - 1));
        j += u64::from(two);
        let e = match fam64 {
            false => binomial(c, k).expect("C(c, k)"),
            true => {
                let places = binomial(41, 10).expect("C(41, 10)");
                let twos = match two {
                    true => binomial(k - 1, j as usize).expect("C(k − 1, j)"),
                    false => 0,
                };
                (places * binomial(c, k).expect("C(c, k)") + twos) << 9
            }
        };
        for (s, b) in s.iter_mut().zip([e & word, (e >> 32) & word, e >> 64]) {
            *s += b as u64;
        }
    }
    let last = match upto % SLOTS {
        0 => member.support[upto - 1] as u64,
        _ => 0,
    };
    ChalSums {
        acc: pair(acc),
        s,
        sb: member.signs & ((1 << upto) - 1),
        last,
        j,
    }
}

/// A decimal below `2^192`.
fn decimal(s: &str) -> U192 {
    s.bytes().fold(U192::ZERO, |n, d| {
        assert!(d.is_ascii_digit(), "a decimal: {s}");
        n.mul_add(10, u64::from(d - b'0')).expect("below 2^192")
    })
}

/// A comma-separated list, `-` for none.
fn list(s: &str) -> Vec<u32> {
    match s {
        "-" => Vec::new(),
        _ => s.split(',').map(|x| x.parse().expect("a number")).collect(),
    }
}

/// A call over no ops, through which a challenge's rows draw from lanes a
/// test gives.
fn idle<'m, 'a>(machine: &'m Machine<'a>) -> Call<'m, 'a> {
    Call {
        machine,
        pc: 0,
        rpc_0: 0,
        dp: DATA,
        ops: &[],
        stored: Vec::new(),
        pending: HashMap::new(),
        touched: HashSet::new(),
        current: None,
        entries: RxEntries::default(),
    }
}

/// `pcs-verify`'s shell vectors through a challenge's rows as `rx_run` runs
/// them (rx.md §2.4, §5.4): each line's lanes drawn as a first `PICK` and a
/// `CHECK` draw theirs, a refused line refusing the call; an accepted line's
/// quotient and member the line's; its `PICK`s, rule 3's, taking its
/// positions, signs and twos from the start, each once and in order, their
/// unused slots empty; the sums they leave holding its `CHECK`; and the
/// `CHECK`'s identity at the line's numbers: `Σ_r 2^{32r}·s_r =
/// 2^(s+δ−32)·rank`, `sb` the signs, `j` the twos, and
/// `N = k·|C_0| + 2^s·rank + sb`.
#[test]
fn the_shell_vectors_draw_through_the_challenge_rows() {
    let image = image(Vec::new());
    let io_ = no_io();
    let machine = Machine::new(&image, &io_);
    let call = idle(&machine);
    let (mut families, mut draws, mut refusals) = (0, 0, 0);
    let lines = SHELL_VECTORS
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty());
    for line in lines {
        let w: Vec<&str> = line.split_whitespace().collect();
        let fam64 = match w[1] {
            "FAMILY_128" => false,
            "FAMILY_64" => true,
            name => panic!("no family {name}"),
        };
        let (f, shell) = (family_of(fam64), chal::shell(fam64));
        if w[0] == "family" {
            assert_eq!(
                (shell.size(), shell.k()),
                (decimal(w[6]), decimal(w[7])),
                "{line}"
            );
            families += 1;
            continue;
        }
        assert_eq!(w[0], "draw", "{line}");
        let lanes = [w[2], w[3], w[4]]
            .map(|x| Fp::from_canonical(x.parse().expect("a number")).expect("a canonical lane"));
        if w[5] == "refuse" {
            assert_eq!(
                call.drawn(fam64, lanes),
                Err(EmuError::DelegationFrame {
                    pc: 0,
                    detail: chal::NONCE
                }),
                "{line}"
            );
            refusals += 1;
            continue;
        }
        let (k, member) = call
            .drawn(fam64, lanes)
            .unwrap_or_else(|e| panic!("{line}: {e:?}"));
        let (rank, signs) = (decimal(w[6]), w[7].parse::<u64>().expect("a number"));
        assert_eq!(U192::from(k), decimal(w[5]), "k: {line}");
        let want = Member {
            support: list(w[8]),
            twos: list(w[9]),
            signs,
        };
        assert_eq!(member, want, "{line}");

        let (mut ai, mut taken) = (chal::Sums::START, Vec::new());
        for (op, mask) in picks(fam64) {
            let (slots, ao) = chal::take(&member, fam64, &op, &mask, &ai)
                .unwrap_or_else(|e| panic!("{line}: {e}"));
            let used = mask.used();
            assert!(
                slots[used..].iter().all(|s| *s == ChalSlot::default()),
                "{line}: unused slots"
            );
            assert_eq!(ao.last, Fp::from_u64(slots[SLOTS - 1].c), "{line}");
            taken.extend_from_slice(&slots[..used]);
            ai = ao;
        }
        let positions: Vec<ChalSlot> = (0..f.s())
            .map(|at| ChalSlot {
                c: want.support[at] as u64,
                sg: (signs >> at) & 1 == 1,
                t: want.twos.contains(&(at as u32)),
            })
            .collect();
        assert_eq!(taken, positions, "{line}: each position once, in order");
        assert!(
            chal::holds(&member, fam64, &ai),
            "{line}: the CHECK holds the sums"
        );

        let delta = u32::from(!fam64);
        let pieces = (0..3).fold(U192::ZERO, |acc, r| {
            let piece = U192::from(ai.s[r].to_u64()).checked_shl(32 * r as u32);
            piece.and_then(|x| acc.checked_add(x)).expect("below 2^192")
        });
        assert_eq!(
            Some(pieces),
            rank.checked_shl(f.s() as u32 + delta - 32),
            "{line}: Σ 2^(32r)·s_r = 2^(s+δ−32)·rank"
        );
        assert_eq!(
            (ai.sb, ai.j),
            (Fp::from_u64(signs), Fp::from_u64(f.twos as u64)),
            "{line}"
        );
        let index = rank
            .checked_shl(f.s() as u32)
            .and_then(|x| x.checked_add(U192::from(signs)));
        let n = index.and_then(|x| shell.size().mul_add(k, 0)?.checked_add(x));
        assert_eq!(
            n,
            Some(U192::from_lanes(lanes)),
            "{line}: N = k·|C_0| + 2^s·rank + sb"
        );
        draws += 1;
    }
    assert_eq!((families, draws, refusals), (2, 61, 5));
}

/// A coordinate whose `N` reaches `K·|C_0|` refuses its nonce, and `rx_run`
/// refuses the call where a native verifier refuses the nonce (rx.md §2.4,
/// §4.1): from `K·|C_0| − 1`, the last index of quotient `K − 1`, the shell's
/// last member is drawn; `K·|C_0|`, `K·|C_0| + 1` and `p³ − 1` refuse. No
/// root and nonce whose stream reaches the bound can be searched for, one in
/// `2^62.9`, so the lanes a first `PICK` and a `CHECK` draw from are given.
#[test]
fn a_refused_nonce_refuses_the_call() {
    let image = image(Vec::new());
    let io_ = no_io();
    let machine = Machine::new(&image, &io_);
    let call = idle(&machine);
    let one = U192::from(1u64);
    let lanes = |n: U192| n.to_lanes().expect("below p³");
    let refused: Result<(u64, Member), EmuError> = Err(EmuError::DelegationFrame {
        pc: 0,
        detail: chal::NONCE,
    });
    for fam64 in [false, true] {
        let shell = Shell::new(family_of(fam64));
        let k = shell.k().to_u64().expect("K is below 2^64");
        let bound = shell.size().mul_add(k, 0).expect("K·|C_0| ≤ p³");
        let last = bound.checked_sub(one).expect("K·|C_0| > 0");
        let top = shell.size().checked_sub(one).expect("|C_0| > 0");
        assert_eq!(
            call.drawn(fam64, lanes(last)),
            Ok((k - 1, shell.unrank(top))),
            "{fam64}"
        );
        let past = [
            bound,
            bound.checked_add(one).expect("below p³"),
            U192::p_cubed().checked_sub(one).expect("p³ > 0"),
        ];
        for n in past {
            assert_eq!(call.drawn(fam64, lanes(n)), refused, "{fam64}: {n:?}");
        }
    }
}

/// A call's challenges draw the members `pcs_verify` draws natively for the
/// same root, nonce and coordinate (rx.md §2.4, §9), of both families at
/// several coordinates of one fold. Each `PICK`'s sums in are the member's
/// after the positions before it, chained from the start; its slots the
/// member's next positions, signs and twos, unused ones empty; its reads
/// `α^c` from its family's power block, `α^0` where unused. Each `CHECK`
/// reads the root, the nonce and the root again; its lanes are block 0 of
/// the coordinate's stream and its quotient `⌊N/|C_0|⌋`; its permutation is
/// narrow with `u = M_E·y`, `y = [root.c0, root.c1, nonce, i, 0, 2, 0, …]`;
/// and the `c(α)` it sends the `IN2` is the member evaluated at `α`.
#[test]
fn a_challenge_draws_the_native_member_and_sends_c_alpha() {
    let (alpha, beta) = (
        fp2(0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321),
        fp2(7, 11),
    );
    let (root, nonce) = (fp2(3, 5), 7);
    let pows = [powers(alpha, 128), powers(beta, 64)];
    let mut program = Program::default();
    let blocks = [program.entries(&pows[0]), program.entries(&pows[1])];
    let fold = program.entries(&[root, fp2(nonce, 0)]);
    let cases = [(false, 0), (true, 0), (false, 1), (true, 5)];
    let ops: Vec<(u64, u64, u64)> = cases
        .iter()
        .map(|&(fam64, i)| program.challenge(fam64, blocks[usize::from(fam64)], fold, i))
        .collect();
    let n = program.next() as u32;
    let image = image(vec![program.0]);
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    let rx = call(&mut machine, 0, n).expect("a call it runs");

    let entry = |at: u64| {
        rx.chal
            .iter()
            .find(|c| c.i == at)
            .expect("an entry an RX_CHAL op")
    };
    let value = |at: u64| {
        rx.arith
            .iter()
            .find(|c| c.i == at)
            .expect("an entry an RX_ARITH op")
            .o
    };
    assert_eq!(rx.rounds.len(), cases.len(), "one permutation a CHECK");
    let challenges = cases.iter().zip(&ops).zip(&rx.rounds);
    for ((&(fam64, coordinate), &(first, check, take)), rounds) in challenges {
        let (f, pows) = (family_of(fam64), &pows[usize::from(fam64)]);
        let (lanes, k, member) = native(fam64, root, nonce, coordinate);
        let sparse = member.sparse();
        assert_eq!(
            Some(sparse.clone()),
            Shell::new(f).coordinate(root, nonce as u32, coordinate as usize),
            "{f:?}: the native verifier's coordinate"
        );

        for (r, (op, mask)) in picks(fam64).into_iter().enumerate() {
            let at = first + r as u64;
            let carry = entry(at);
            assert_eq!((carry.rpc, carry.dp), (at, DATA as u64));
            let kb = op.kb as usize;
            assert_eq!(
                carry.sums,
                sums_after(&member, fam64, pows, kb),
                "{f:?}: PICK {r}'s sums in"
            );
            for q in 0..SLOTS {
                let (slot, read) = match mask.bin[q] {
                    true => {
                        let p = kb + q;
                        let c = member.support[p];
                        let slot = ChalSlot {
                            c: c as u64,
                            sg: (member.signs >> p) & 1 == 1,
                            t: member.twos.contains(&(p as u32)),
                        };
                        (slot, pows[c as usize])
                    }
                    false => (ChalSlot::default(), Fp2::ONE),
                };
                assert_eq!(
                    (carry.slots[q], carry.reads[q]),
                    (slot, pair(read)),
                    "{f:?}: PICK {r}, slot {q}"
                );
            }
            assert_eq!((carry.lanes, carry.k), ([0; 4], 0), "{f:?}: PICK {r}");
        }

        let carry = entry(check);
        let c_alpha = sparse.eval(pows);
        let ai = sums_after(&member, fam64, pows, f.s());
        assert_eq!(ai.acc, pair(c_alpha), "{f:?}: the sum is c(α)");
        assert_eq!(carry.sums, ai, "{f:?}: the CHECK's sums in");
        assert_eq!((carry.lanes, carry.k), (lanes.map(Fp::to_u64), k), "{f:?}");
        let mut reads = [pair(root); SLOTS];
        reads[1] = [nonce, 0];
        let mut slots = [ChalSlot::default(); SLOTS];
        slots[1].c = 1;
        assert_eq!((carry.reads, carry.slots), (reads, slots), "{f:?}");
        let mut y = [Fp::ZERO; WIDTH];
        [y[0], y[1], y[2], y[3]] = [
            root.c0,
            root.c1,
            Fp::from_u64(nonce),
            Fp::from_u64(coordinate),
        ];
        y[5] = Fp::from_u64(2);
        assert_eq!(
            permuted(y)[..4],
            lanes,
            "{f:?}: the CHECK permutes block 0 of the stream"
        );
        assert_eq!(
            *rounds,
            RoundsCarry {
                i: check,
                narrow: true,
                u: external(y).map(Fp::to_u64),
            },
            "{f:?}"
        );
        assert_eq!(value(take), pair(c_alpha), "{f:?}: the IN2 takes c(α)");
    }
}

/// Each challenge its rows cannot hold is refused by name (rx.md §4.1,
/// §5.4): a first `PICK` no `CHECK` ends, a `PICK` no first one began, a
/// `PICK` of the other family, a position past the member's, positions taken
/// again, a `CHECK` missing the last `PICK`'s sums, a `CHECK` whose root is
/// no `TABLE`'s, which the first `PICK` meets before any position, and a
/// `c(α)` no op reads. The challenge they change runs.
#[test]
fn each_challenge_its_rows_cannot_hold_is_refused() {
    type Edit = fn(&mut Vec<(ChalOp, ChalMask)>);
    // A FAMILY_128 challenge over a power block and a fold: its PICKs as
    // `edit` leaves them, then, unless `shift` is `None`, its CHECK, reading
    // its root `shift` further back, and, where `read`, the IN2 taking c(α).
    let build = |edit: Edit, shift: Option<u64>, read: bool| {
        let mut program = Program::default();
        let block = program.entries(&powers(fp2(9, 4), 128));
        let fold = program.entries(&[fp2(3, 5), fp2(7, 0)]);
        let mut ops = picks(false);
        edit(&mut ops);
        for (op, mask) in ops {
            let at = program.next();
            program.push(chal_op(mask, back(at - block), op.kb, op.w, 0));
        }
        if let Some(shift) = shift {
            let check = program.next();
            let d = back(check - fold) + shift;
            program.push(chal_op(check_mask(false), d, 0, 0, 0));
            if read {
                program.push(port_op(ArithKind::In2, check + 1, 0, lane_port(check, 0)));
            }
        }
        program.0
    };
    let cases: [(&'static str, Vec<RxRecord>); 8] = [
        (
            "rx_run's challenge ends in no CHECK",
            build(|_| {}, None, false),
        ),
        (
            "rx_run's PICK continues no challenge",
            build(|p| p[0].1.first = false, Some(0), true),
        ),
        (
            "rx_run's PICK is not of its challenge's family",
            build(|p| p[1].1.fam64 = true, Some(0), true),
        ),
        (
            // The last PICK, at kb = 28, takes seven positions of 31.
            "rx_run's PICK names a position past its challenge's",
            build(|p| p[4].1.bin = [true; SLOTS], Some(0), true),
        ),
        (
            // The second PICK takes positions 1 to 7 again.
            "rx_run's PICK's positions do not increase",
            build(
                |p| {
                    p[1].0.kb = 0;
                    p[1].0.w = 1;
                },
                Some(0),
                true,
            ),
        ),
        (
            "rx_run's CHECK's sums are not its member's",
            build(
                |p| {
                    p.pop();
                },
                Some(0),
                true,
            ),
        ),
        (
            // The root an op earlier, the fold's second OUT2.
            "rx_run reads an entry no TABLE op of the call defined",
            build(|_| {}, Some(KS), true),
        ),
        (
            "rx_run writes a tuple no op of the call reads",
            build(|_| {}, Some(0), false),
        ),
    ];
    for (detail, program) in cases {
        let n = program.len() as u32;
        let image = image(vec![program]);
        let io_ = no_io();
        let mut machine = Machine::new(&image, &io_);
        assert_eq!(
            call(&mut machine, 0, n),
            Err(EmuError::DelegationFrame { pc: 0, detail }),
            "{detail}"
        );
    }
    let program = build(|_| {}, Some(0), true);
    let n = program.len() as u32;
    let image = image(vec![program]);
    let io_ = no_io();
    let mut machine = Machine::new(&image, &io_);
    assert_eq!(
        call(&mut machine, 0, n).map(|rx| rx.rounds.len()),
        Ok(1),
        "the challenge they change runs"
    );
}

/// A traced call with a challenge records §7's entries (rx.md §7): `RX_CHAL`
/// one an op, its `TABLE`s', `PICK`s' and `CHECK`'s carries in op order as
/// the call returns them, with no words and base 0; `RX_ROUNDS` the `CHECK`'s
/// permutation, `narrow`, sixteen rows; all at the call's cycle. The log
/// balances and the archive takes the parts.
#[test]
fn a_traced_challenge_records_its_entries() {
    let mut program = Program::default();
    let block = program.entries(&powers(fp2(7, 11), 64));
    let fold = program.entries(&[fp2(3, 5), fp2(7, 0)]);
    let (_, check, _) = program.challenge(true, block, fold, 3);
    let program = program.0;
    let n = program.len() as u32;
    let count = |f: u32| program.iter().filter(|r| r[0] == f as u64).count();
    let direct = {
        let image = image(vec![program.clone()]);
        let io_ = no_io();
        let mut machine = Machine::new(&image, &io_);
        call(&mut machine, 0, n).expect("a call it runs")
    };
    let (image, io, (traces, log, profile, execution)) = trace_program(program.clone(), &[]);
    assert_eq!(execution.exit_code, 0);
    let buffer = |f| traces.delegation(f).expect("RX_RUN's four buffers");
    let carry = |buf: &trace::DelegationTrace, e: usize| -> Vec<u64> {
        buf.carry.iter().map(|c| c[e]).collect()
    };
    let (chal, rounds) = (buffer(family::RX_CHAL), buffer(family::RX_ROUNDS));
    assert_eq!((chal.len(), rounds.len()), (count(family::RX_CHAL), 1));
    assert_eq!(direct.chal.len(), chal.len());
    for (e, want) in direct.chal.iter().enumerate() {
        assert_eq!(ChalCarry::from_carry(&carry(chal, e)), *want, "entry {e}");
    }
    let last = ChalCarry::from_carry(&carry(chal, chal.len() - 1));
    assert_eq!((last.i, last.k), (check, direct.chal[chal.len() - 1].k));
    let permutation = RoundsCarry::from_carry(&carry(rounds, 0));
    assert_eq!((permutation.i, permutation.narrow), (check, true));
    assert_eq!(direct.rounds, [permutation]);
    for buf in [chal, rounds] {
        assert!(buf.words.is_empty() && buf.base.iter().all(|b| *b == 0));
        assert!(buf.cycle.iter().all(|c| *c == 3), "the call's cycle");
    }
    let counted = |f| {
        profile
            .counts
            .iter()
            .find(|(g, _)| *g == f)
            .map(|(_, n)| *n)
    };
    assert_eq!(
        [
            family::RX_IO,
            family::RX_ARITH,
            family::RX_CHAL,
            family::RX_ROUNDS
        ]
        .map(counted),
        [
            Some(1),
            Some(count(family::RX_ARITH) as u64),
            Some(chal.len() as u64),
            Some(16)
        ]
    );

    let initial = trace::InitialMemory {
        image: &image,
        public_input: &io.input,
        advice: &io.advice,
    };
    log.self_check(&initial).expect("one memory");
    TraceArchive::from_execution(
        traces,
        log,
        profile,
        execution.io,
        io.advice.clone(),
        PhaseTiming { wall_nanos: 0 },
    );
}
