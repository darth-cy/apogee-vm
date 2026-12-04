//! `recursion::emit`, the RX back end (`docs/spec/recursion.md` §6.3):
//!
//! - every op form records its family's records: values with their
//!   operands' distances and constants, loads, stores, a sponge's rate
//!   blocks with their squeezes and absorbs, saves and restores, a value's
//!   lanes across a permutation, and a challenge's `TABLE`s, `PICK`s and
//!   `CHECK`;
//! - every program the compiler admits passes `program::rx_check`, which
//!   `emit::program` runs;
//! - the compiler refuses, beside an admitted twin, a store not last, a
//!   phase program's second store, a store outside its targets or at a
//!   `dp`-relative address, a stored lane not computed from op 0, too many
//!   ops, a word touched twice, and what `rx_check` refuses, a challenge's
//!   `PICK`s over two blocks among it.
//!
//! Distances are spelled out: op `t` is at `K·t`, its lane slot `j` the port
//! `K·t + 8 + j` and its squeezed lane `j` the port `K·t + 272 + j`.

use constants::recursion::seal;
use constants::transcript_tags::NODE_SEAL;
use field::{Fp, Fp2, A64_C5};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use program::rx::{
    ArithKind, ArithOp, ChalKind, ChalMask, ChalOp, IoLane, IoMask, IoOp, RxOp, RxRefusal,
};
use program::ProgramError;
use recursion::emit::{self, check, EmitError, Limits, Program, Spec, Stores, Target};
use recursion::{At, Builder, Emit, Lane, Ledger};
use verifier_core::VerifyError;

const CLASS: VerifyError = VerifyError::Constraint { layer: 7 };
const P: u64 = A64_C5;
const K: u64 = 512;
const LEDGER: Ledger = Ledger {
    input: 0x1000,
    output: 0x2000,
    tag: NODE_SEAL,
    kind: seal::LEDGER,
};

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// `body`'s program with no store, which the compiler admits.
fn emitted(body: impl FnOnce(&mut Emit)) -> Program {
    emit::program("test", &Spec::new(Stores::None), body).expect("the compiler admits it")
}

fn ops(p: &Program) -> Vec<RxOp> {
    p.records.iter().map(RxOp::decode).collect()
}

fn arith(op: &RxOp) -> (ArithKind, ArithOp) {
    match op {
        RxOp::Arith(a) => (ArithKind::from_mask(a.mask).expect("one kind"), *a),
        other => panic!("not an RX_ARITH op: {other:?}"),
    }
}

fn io(op: &RxOp) -> (IoMask, IoOp) {
    match op {
        RxOp::Io(o) => (IoMask::unpack(o.mask_a, o.mask_b).expect("packed"), *o),
        other => panic!("not an RX_IO op: {other:?}"),
    }
}

fn chal(op: &RxOp) -> (ChalMask, ChalOp) {
    match op {
        RxOp::Chal(c) => (ChalMask::unpack(c.mask).expect("packed"), *c),
        other => panic!("not an RX_CHAL op: {other:?}"),
    }
}

fn kinds(ops: &[RxOp]) -> Vec<ArithKind> {
    ops.iter().map(|op| arith(op).0).collect()
}

/// `K·from − (K·to + slot)` in `Fp`.
fn back(from: u64, to: u64, slot: u64) -> u64 {
    (Fp::from_u64(K * from) - Fp::from_u64(K * to + slot)).to_u64()
}

/// A lane slot with the bits `on` names.
fn lane(on: &str) -> IoLane {
    let mut l = IoLane::NONE;
    for bit in on.split('+') {
        match bit {
            "acc" => l.acc = true,
            "st" => l.st = true,
            "pin" => l.pin = true,
            "xr" => l.xr = true,
            "xc" => l.xc = true,
            "ka" => l.ka = true,
            "kb" => l.kb = true,
            "ar" => l.ar = true,
            "ac" => l.ac = true,
            "pout" => l.pout = true,
            "sq" => l.sq = true,
            other => panic!("no lane bit {other}"),
        }
    }
    l
}

/// A mask whose op bits are `head`'s and whose slots `from..to` are `on`.
fn mask(head: IoMask, slots: &[(usize, usize, &str)]) -> IoMask {
    let mut m = head;
    for &(from, to, on) in slots {
        for l in &mut m.lanes[from..to] {
            *l = lane(on);
        }
    }
    m
}

fn fp2(c0: u64, c1: u64) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(c0),
        c1: Fp::from_u64(c1),
    }
}

// ---------------------------------------------------------------------------
// The forms
// ---------------------------------------------------------------------------

#[test]
fn values_record_their_kinds_distances_and_constants() {
    let p = emitted(|b| {
        let x = b.constant(fp2(3, 4)); // 0
        let y = b.base(5); // 1
        let again = b.base(5); // the same CONST, no op
        let s = b.add(x, y); // 2
        let d = b.sub(s, again); // 3
        let m = b.mul(d, x); // 4
        let f = b.muladd(m, y, s); // 5
        let i = b.inv(f, CLASS); // 6
        b.assert_eq(i, i, CLASS); // 7
        let z = b.sub(y, y); // 8
        b.assert_zero(z, CLASS); // 9
        b.range(y, 20, CLASS); // 10
        b.split(y, 24, CLASS); // 11
    });
    let ops = ops(&p);
    use ArithKind::*;
    assert_eq!(
        kinds(&ops),
        [Const, Const, Add, Sub, Mul, MulAdd, Inv, AssertEq, Sub, AssertZero, Range, Split]
    );
    let field = |t: usize| arith(&ops[t]).1;
    assert_eq!((field(0).k0, field(0).k1), (3, 4));
    assert_eq!((field(2).da, field(2).db, field(2).dc), (2 * K, K, 0));
    assert_eq!((field(3).da, field(3).db), (K, 2 * K));
    assert_eq!((field(5).da, field(5).db, field(5).dc), (K, 4 * K, 3 * K));
    assert_eq!((field(6).da, field(6).db, field(6).dc), (K, 0, 0));
    assert_eq!((field(7).da, field(7).db), (K, K));
    assert_eq!(
        (field(10).da, field(10).k0, field(10).k1),
        (9 * K, 0, 1 << 12)
    );
    assert_eq!(
        (field(11).da, field(11).k0, field(11).k1),
        (10 * K, 1 << 24, 1 << 8)
    );
    assert_eq!((p.counts.arith, p.counts.io, p.counts.chal), (12, 0, 0));
}

#[test]
fn a_read_block_is_consecutive_values_or_their_copies() {
    let p = emitted(|b| {
        let xs = b.load(At::Dp(0), 3); // 0 IO, 1–3 IN1
        let block = b.block(&xs); // the INs themselves
        let i = b.base(1); // 4
        b.read(&block, i, CLASS); // 5
        let block = b.block(&[xs[2], xs[0]]); // 6 CONST 0, 7–8 ADD
        b.read(&block, i, CLASS); // 9
    });
    let ops = ops(&p);
    let (kind, read) = arith(&ops[5]);
    assert_eq!(kind, ArithKind::Read);
    assert_eq!(
        (read.da, read.db, read.dc, read.k0, read.k1),
        (K, 4 * K, 0, 3, 0)
    );
    assert_eq!(
        arith(&ops[6]),
        (
            ArithKind::Const,
            ArithOp {
                mask: ArithKind::Const.mask(),
                ..ArithOp::default()
            }
        )
    );
    let copy = |t: usize| {
        let (kind, a) = arith(&ops[t]);
        (kind, a.da, a.db)
    };
    assert_eq!(copy(7), (ArithKind::Add, 4 * K, K));
    assert_eq!(copy(8), (ArithKind::Add, 7 * K, 2 * K));
    let (_, read) = arith(&ops[9]);
    assert_eq!((read.da, read.db, read.k0), (5 * K, 2 * K, 2));
}

#[test]
fn loads_are_rx_io_ops_of_eight_lanes_and_their_ins() {
    let p = emitted(|b| {
        b.load(At::Dp(16), 10); // 0–1 IO, 2–11 IN1
        b.load_ext(At::Abs(0x1000), 3); // 12 IO, 13–15 IN2
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 16);
    let (m, o) = io(&ops[0]);
    assert_eq!(m, mask(IoMask::default(), &[(0, 8, "acc+pout")]));
    assert_eq!((o.base, o.prev), (16, 0));
    let (m, o) = io(&ops[1]);
    assert_eq!(m, mask(IoMask::default(), &[(0, 2, "acc+pout")]));
    assert_eq!(o.base, 80);
    for k in 0..10u64 {
        let (kind, a) = arith(&ops[2 + k as usize]);
        assert_eq!(
            (kind, a.k0),
            (ArithKind::In1, back(2 + k, k / 8, 8 + k % 8)),
            "lane {k}"
        );
    }
    let (m, o) = io(&ops[12]);
    let abs = IoMask {
        abs: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(abs, &[(0, 6, "acc+pout")]));
    assert_eq!(o.base, 0x1000);
    for k in 0..3u64 {
        let (kind, a) = arith(&ops[13 + k as usize]);
        assert_eq!((kind, a.k0), (ArithKind::In2, back(13 + k, 12, 8 + 2 * k)));
    }
}

#[test]
fn a_rate_block_absorbs_lanes_where_they_lie_and_squeezes_past_its_permutation() {
    const TAG: u64 = 21;
    const CHALLENGE: u64 = 22;
    let p = emitted(|b| {
        let mut sp = b.fresh();
        b.append_ram(&mut sp, TAG, At::Dp(0), 6); // 8 lanes: a full rate
        let c = b.challenge(&mut sp, CHALLENGE); // permutes twice
        b.add(c, c); // uses it: its block's op keeps
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 6);
    // Op 0: the frame from `ka` and `kb`, the message where it lies.
    let (m, o) = io(&ops[0]);
    let head = IoMask {
        fresh: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(
        m,
        mask(head, &[(0, 1, "ka+ar"), (1, 2, "kb+ar"), (2, 8, "acc+ar")])
    );
    // Slot 2 holds `dp + 0`, so slot 0 is at `dp − 16`.
    assert_eq!((o.base, o.prev, o.ka, o.kb), (P - 16, 0, TAG, 6));
    // Op 1: the challenge's tag, then the permutation the squeeze asks for.
    let (m, o) = io(&ops[1]);
    let head = IoMask {
        rd: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 1, "ka+ar")]));
    assert_eq!((o.prev, o.ka), (K, CHALLENGE));
    // Op 2: the squeeze, kept because the value is used before the block ends.
    let (m, o) = io(&ops[2]);
    let head = IoMask {
        rd: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 2, "sq")]));
    assert_eq!(o.prev, K);
    assert_eq!(arith(&ops[3]).0, ArithKind::In2);
    assert_eq!(arith(&ops[3]).1.k0, K - 272);
    assert_eq!((arith(&ops[4]).1.da, arith(&ops[4]).1.db), (K, K));
    // Op 5: the close, reading the kept state and nothing else.
    let (m, o) = io(&ops[5]);
    assert_eq!(
        m,
        IoMask {
            rd: true,
            ..IoMask::default()
        }
    );
    assert_eq!(o.prev, 3 * K);
    assert_eq!((p.counts.io, p.counts.perms), (4, 2));
}

#[test]
fn values_a_block_loads_and_squeezes_wait_for_its_op() {
    let p = emitted(|b| {
        let mut sp = b.fresh();
        let xs = b.absorb_load(&mut sp, At::Dp(0), 3);
        let c = b.challenge(&mut sp, 9);
        b.add(xs[0], c);
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 8);
    let (m, o) = io(&ops[0]);
    let head = IoMask {
        fresh: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 3, "acc+ar+pout"), (3, 4, "ka+ar")]));
    assert_eq!((o.base, o.ka), (0, 9));
    for t in 1..4u64 {
        assert_eq!(arith(&ops[t as usize]).1.k0, back(t, 0, 8 + t - 1));
    }
    let (m, o) = io(&ops[4]);
    let head = IoMask {
        rd: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 2, "sq")]));
    assert_eq!(o.prev, 4 * K);
    assert_eq!(
        arith(&ops[5]),
        (
            ArithKind::In2,
            ArithOp {
                mask: ArithKind::In2.mask(),
                k0: K - 272,
                ..ArithOp::default()
            }
        )
    );
    assert_eq!((arith(&ops[6]).1.da, arith(&ops[6]).1.db), (5 * K, K));
    assert_eq!(io(&ops[7]).1.prev, 3 * K);
}

#[test]
fn a_seal_s_digest_is_squeezed_by_the_op_after_its_permutation() {
    let p = emitted(|b| {
        let xs = b.load(At::Dp(0), 2); // 0 IO, 1–2 IN1
        let d = b.seal(NODE_SEAL, seal::LEDGER, &xs);
        b.add(d[0], d[7]);
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 18);
    // The frame's tag and length are `ka` and `kb`; the kind, a third
    // constant, is sent as a value with the two lanes.
    assert_eq!(arith(&ops[3]).1.k0, seal::LEDGER);
    assert_eq!(
        kinds(&ops[3..7]),
        [
            ArithKind::Const,
            ArithKind::Out1,
            ArithKind::Out1,
            ArithKind::Out1
        ]
    );
    let (m, o) = io(&ops[7]);
    let head = IoMask {
        fresh: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(
        m,
        mask(head, &[(0, 1, "ka+ar"), (1, 2, "kb+ar"), (2, 5, "pin+ar")])
    );
    assert_eq!((o.ka, o.kb), (NODE_SEAL, 3));
    for (j, t) in (4..7u64).enumerate() {
        assert_eq!(
            arith(&ops[t as usize]).1.k0,
            back(t, 7, 10 + j as u64),
            "OUT1 to slot {}",
            2 + j
        );
    }
    // The digest: one op reading the permuted state, its eight lanes squeezed.
    let (m, o) = io(&ops[8]);
    let head = IoMask {
        rd: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 8, "sq")]));
    assert_eq!(o.prev, K);
    for j in 0..8u64 {
        let (kind, a) = arith(&ops[9 + j as usize]);
        assert_eq!((kind, a.k0), (ArithKind::In1, back(9 + j, 8, 272 + j)));
    }
    assert_eq!((arith(&ops[17]).1.da, arith(&ops[17]).1.db), (8 * K, K));
}

#[test]
fn a_saved_state_is_one_op_and_a_restored_one_two() {
    let p = emitted(|b| {
        let mut sp = b.fresh();
        b.absorb(
            &mut sp,
            &[
                Lane::Ram(At::Dp(0)),
                Lane::Ram(At::Dp(8)),
                Lane::Ram(At::Dp(16)),
            ],
        );
        let saved = b.save(sp); // 0 keep, 1 the save, 2–17 IN1
        assert_eq!((saved.absorbed, saved.squeezed), (3, 8));
        let mut sp = b.restore(&saved); // 18–25 OUT1, 26, 27–34 OUT1, 35
        b.challenge(&mut sp, 5); // 36 perm; closed: 37, 38 IN2
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 39);
    let keep = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!(io(&ops[0]).0, mask(keep, &[(0, 3, "acc+ar")]));
    let rd = IoMask {
        rd: true,
        ..IoMask::default()
    };
    assert_eq!(io(&ops[1]).0, mask(rd, &[(0, 8, "sq+xc+pout")]));
    for k in 0..16u64 {
        let slot = if k < 8 { 272 + k } else { 8 + k - 8 };
        assert_eq!(
            arith(&ops[2 + k as usize]).1.k0,
            back(2 + k, 1, slot),
            "lane {k}"
        );
    }
    assert_eq!(kinds(&ops[18..26]), [ArithKind::Out1; 8]);
    assert_eq!(io(&ops[26]).0, mask(keep, &[(0, 8, "pin+ar")]));
    assert_eq!(kinds(&ops[27..35]), [ArithKind::Out1; 8]);
    let rd_keep = IoMask {
        rd: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!(io(&ops[35]).0, mask(rd_keep, &[(0, 8, "pin+ac")]));
    assert_eq!(io(&ops[35]).1.prev, 9 * K);
    // The restored positions: the challenge's tag lands at lane 3.
    let rd_perm = IoMask {
        rd: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(io(&ops[36]).0, mask(rd_perm, &[(3, 4, "ka+ar")]));
    assert_eq!(io(&ops[37]).0, mask(rd, &[(0, 2, "sq")]));
    assert_eq!(arith(&ops[38]).0, ArithKind::In2);
}

#[test]
fn a_restored_load_touches_each_word_once() {
    let p = emitted(|b| {
        let (_sp, saved) = b.restore_load(At::Dp(0), 0, 8);
        assert_eq!((saved.absorbed, saved.squeezed), (0, 8));
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 19);
    let (m, o) = io(&ops[0]);
    let head = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!((m, o.base), (mask(head, &[(0, 8, "acc+ar+pout")]), 0));
    let (m, o) = io(&ops[1]);
    let head = IoMask {
        rd: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!(
        (m, o.base, o.prev),
        (mask(head, &[(0, 8, "acc+ac+pout")]), 64, K)
    );
    for k in 0..16u64 {
        assert_eq!(
            arith(&ops[2 + k as usize]).1.k0,
            back(2 + k, k / 8, 8 + k % 8)
        );
    }
    assert_eq!(io(&ops[18]).1.prev, 17 * K);
}

#[test]
fn a_lane_off_its_block_s_base_ends_the_block_s_op() {
    let p = emitted(|b| {
        let mut sp = b.fresh();
        b.absorb(&mut sp, &[Lane::Ram(At::Dp(0)), Lane::Ram(At::Abs(0x1000))]);
        b.challenge(&mut sp, 3);
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 4);
    let (m, o) = io(&ops[0]);
    let head = IoMask {
        fresh: true,
        keep: true,
        ..IoMask::default()
    };
    assert_eq!((m, o.base), (mask(head, &[(0, 1, "acc+ar")]), 0));
    let (m, o) = io(&ops[1]);
    let head = IoMask {
        rd: true,
        perm: true,
        abs: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(1, 2, "acc+ar"), (2, 3, "ka+ar")]));
    assert_eq!((o.base, o.ka, o.prev), (0x1000 - 8, 3, K));
}

#[test]
fn a_value_s_lanes_across_a_permutation_are_joined_or_split() {
    // Loaded: lane 7 of one block, lane 0 of the next, joined by a MULADD.
    let p = emitted(|b| {
        let mut sp = b.fresh();
        b.absorb(&mut sp, &[Lane::Const(Fp::ONE); 7]);
        let v = b.absorb_load_ext(&mut sp, At::Dp(0), 1);
        b.add(v[0], v[0]);
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 8);
    let (m, o) = io(&ops[0]);
    let head = IoMask {
        fresh: true,
        perm: true,
        ..IoMask::default()
    };
    assert_eq!(m, mask(head, &[(0, 7, "ka+ar"), (7, 8, "acc+ar+pout")]));
    assert_eq!(o.base, P - 56);
    assert_eq!(arith(&ops[1]).1.k0, back(1, 0, 15));
    assert_eq!(io(&ops[2]).1.base, 8);
    assert_eq!(arith(&ops[3]).1.k0, back(3, 2, 8));
    assert_eq!((arith(&ops[4]).1.k0, arith(&ops[4]).1.k1), (0, 1));
    let (kind, join) = arith(&ops[5]);
    assert_eq!(
        (kind, join.da, join.db, join.dc),
        (ArithKind::MulAdd, 2 * K, K, 4 * K)
    );
    // A value: its lanes squeezed apart by two ops, then sent one by one.
    emitted(|b| {
        let x = b.constant(fp2(5, 7));
        let mut sp = b.fresh();
        b.absorb(&mut sp, &[Lane::Const(Fp::ONE); 7]);
        b.absorb(&mut sp, &[Lane::Ext(x)]);
        b.challenge(&mut sp, 4);
    });
}

#[test]
fn a_challenge_is_tables_picks_and_a_check() {
    let p = emitted(|b| {
        let alpha = b.constant(fp2(11, 13)); // 0
        let powers = b.chal_powers(FAMILY_128, alpha); // 1 CONST, 2–127 MUL, 128–255 OUT2, 256–383 TABLE
        let root = b.constant(fp2(17, 19)); // 384
        let nonce = b.base(23); // 385
        b.chal_eval(root, nonce, 3, &powers, CLASS); // 386–387 OUT2, 388–389 TABLE, 390–394 PICK, 395, 396 IN2
        b.chal_eval(root, nonce, 4, &powers, CLASS); // 397–401 PICK, 402, 403
        let powers = b.chal_powers(FAMILY_64, alpha); // 404–465 MUL, 466–529 OUT2, 530–593 TABLE
        b.chal_eval(root, nonce, 5, &powers, CLASS); // 594–599 PICK, 600, 601
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 602);
    assert_eq!(arith(&ops[1]).1.k0, 1);
    assert!(ops[2..128].iter().all(|op| arith(op).0 == ArithKind::Mul));
    for t in 128..256u64 {
        let (kind, a) = arith(&ops[t as usize]);
        assert_eq!((kind, a.k0), (ArithKind::Out2, back(t, t + 128, 8)));
    }
    let table = |op: &RxOp| chal(op).0.kind() == Some(ChalKind::Table);
    assert!(ops[256..384].iter().all(table));
    assert!(ops[388..390].iter().all(table));
    // A challenge: its PICKs over one power block, then its CHECK.
    let challenge = |first: usize, picks: &[usize], powers: u64, fam64: bool, i: u64, root: u64| {
        for (r, &used) in picks.iter().enumerate() {
            let t = first + r;
            let (m, c) = chal(&ops[t]);
            assert_eq!(m.kind(), Some(ChalKind::Pick), "op {t}");
            assert_eq!(
                (m.first, m.fam64, m.used()),
                (r == 0, fam64, used),
                "op {t}"
            );
            let kb = 7 * r as u64;
            assert_eq!(
                (c.d, c.kb, c.w, c.i),
                (K * (t as u64 - powers), kb, 1 << kb, 0),
                "op {t}"
            );
        }
        let t = first + picks.len();
        let (m, c) = chal(&ops[t]);
        let kind = if fam64 {
            ChalKind::Check64
        } else {
            ChalKind::Check128
        };
        assert_eq!(m.kind(), Some(kind));
        assert_eq!((c.d, c.kb, c.w, c.i), (K * (t as u64 - root), 0, 0, i));
        assert_eq!(
            arith(&ops[t + 1]),
            (
                ArithKind::In2,
                ArithOp {
                    mask: ArithKind::In2.mask(),
                    k0: K - 8,
                    ..ArithOp::default()
                }
            )
        );
    };
    challenge(390, &[7, 7, 7, 7, 3], 256, false, 3, 388);
    challenge(397, &[7, 7, 7, 7, 3], 256, false, 4, 388);
    assert!(ops[530..594].iter().all(table));
    challenge(594, &[7, 7, 7, 7, 7, 6], 530, true, 5, 388);
    assert_eq!(
        (p.counts.chal, p.counts.perms),
        (128 + 2 + 6 + 6 + 64 + 7, 3)
    );
}

/// A data-mode challenge (rx.md §5.4): after the fold's root block, an
/// `OUT1` of the computed coordinate to the `CHECK`'s lane slot 2, then the
/// `PICK`s, the `CHECK` under `dyn` at `i = 0`, and the `IN2` of its value;
/// the compiler admits it, `program::rx_check` pairing the port.
#[test]
fn a_data_challenge_sends_its_coordinate_to_its_check() {
    let p = emitted(|b| {
        let alpha = b.constant(fp2(11, 13)); // 0
        let powers = b.chal_powers(FAMILY_64, alpha); // 1 CONST, 2–63 MUL, 64–127 OUT2, 128–191 TABLE
        let root = b.constant(fp2(17, 19)); // 192
        let nonce = b.base(23); // 193
        let (x, y) = (b.base(1 << 40), b.base(9)); // 194, 195
        let i = b.add(x, y); // 196
        b.chal_eval_at(root, nonce, i, &powers, CLASS); // 197–198 OUT2, 199–200 TABLE, 201 OUT1, 202–207 PICK, 208, 209 IN2
        b.chal_eval(root, nonce, 4, &powers, CLASS); // 210–215 PICK, 216, 217
    });
    let ops = ops(&p);
    assert_eq!(ops.len(), 218);
    let (kind, out) = arith(&ops[201]);
    assert_eq!(kind, ArithKind::Out1);
    assert_eq!(
        (out.da, out.k0),
        (K * (201 - 196), back(201, 208, 10)),
        "op 196's value to op 208's lane slot 2"
    );
    for (t, op) in ops.iter().enumerate().take(208).skip(202) {
        assert_eq!(chal(op).0.kind(), Some(ChalKind::Pick), "op {t}");
    }
    let (m, c) = chal(&ops[208]);
    assert_eq!((m.kind(), m.data), (Some(ChalKind::Check64), true));
    assert_eq!((c.d, c.kb, c.w, c.i), (K * (208 - 199), 0, 0, 0));
    assert_eq!(arith(&ops[209]).0, ArithKind::In2);
    let (m, c) = chal(&ops[216]);
    assert_eq!((m.kind(), m.data, c.i), (Some(ChalKind::Check64), false, 4));
}

#[test]
fn ledger_programs_are_admitted() {
    // A phase program: Σ at op 0, its record checked, Σ′ stored last.
    let phase = Spec::new(Stores::Phase(Target::anchored(LEDGER.output, 8)));
    let p = emit::program("phase", &phase, |b| {
        let sigma = b.ledger_load(&LEDGER);
        let record = b.load(At::Dp(0), 33);
        let anchor = b.ledger_check(&LEDGER, &sigma, &record, CLASS);
        let mut next = record.clone();
        let one = b.one();
        next[0] = b.add(record[0], one);
        b.ledger_store(&LEDGER, &next, anchor);
    })
    .expect("a phase program");
    let ops = ops(&p);
    let (m, o) = io(&ops[0]);
    let abs = IoMask {
        abs: true,
        ..IoMask::default()
    };
    assert_eq!(
        (m, o.base),
        (mask(abs, &[(0, 8, "acc+pout")]), LEDGER.input as u64)
    );
    let (m, o) = io(ops.last().expect("ops"));
    assert_eq!(
        (m, o.base),
        (mask(abs, &[(0, 8, "acc+st+pin")]), LEDGER.output as u64)
    );
    assert_eq!(
        kinds(&ops[ops.len() - 9..ops.len() - 1]),
        [ArithKind::Out1; 8]
    );
    // FLIP: LEDGER_OUT's lanes, loaded at op 0, stored at LEDGER_IN.
    let flip = Spec::new(Stores::Phase(Target::anchored(LEDGER.input, 8)));
    emit::program("flip", &flip, |b| {
        let sigma = b.load(At::Abs(LEDGER.output), 8);
        b.store(LEDGER.input, &sigma);
    })
    .expect("FLIP");
    // START: the frames, exempt from L5, and Σ_0 from the public input op 0
    // loads, stored after them.
    let start = Spec::new(Stores::Last(vec![
        Target {
            at: 0x4000,
            lanes: 4,
            anchored: false,
        },
        Target::anchored(LEDGER.input, 8),
    ]));
    emit::program("start", &start, |b| {
        let public = b.load(At::Abs(0x3000), 2);
        let frames = b.load(At::Dp(0), 4);
        let sigma = b.seal(LEDGER.tag, LEDGER.kind, &public);
        b.store(0x4000, &frames);
        b.store(LEDGER.input, &sigma);
    })
    .expect("START");
}

/// **The record absorbed where it lies is 33 `RX_ARITH` ops fewer**
/// (`docs/spec/recursion.md` §6.4 item 5): a phase program whose entry
/// absorbs `R` into the ledger's seal where it lies (`ledger_check_at`, as
/// `frame::enter` does) is admitted under the phase spec, op 0 the ledger's
/// load; it takes 33 `RX_ARITH` ops fewer than the same program loading `R`
/// and sealing the values, an `OUT1` a lane, and five `RX_IO` loads fewer,
/// the permutations the same.
#[test]
fn the_record_absorbed_where_it_lies_is_33_ops_fewer() {
    let phase = Spec::new(Stores::Phase(Target::anchored(LEDGER.output, 8))).loading(LEDGER.input);
    let program = |at: bool| {
        emit::program("phase", &phase, |b| {
            let sigma = b.ledger_load(&LEDGER);
            let (record, anchor) = match at {
                true => b.ledger_check_at(&LEDGER, &sigma, At::Dp(0), 33, CLASS),
                false => {
                    let record = b.load(At::Dp(0), 33);
                    let anchor = b.ledger_check(&LEDGER, &sigma, &record, CLASS);
                    (record, anchor)
                }
            };
            let mut next = record.clone();
            let one = b.one();
            next[0] = b.add(record[0], one);
            b.ledger_store(&LEDGER, &next, anchor);
        })
        .expect("a phase program")
    };
    let (held, loaded) = (program(true), program(false));
    assert_eq!(loaded.counts.arith - held.counts.arith, 33, "RX_ARITH");
    assert_eq!(loaded.counts.io - held.counts.io, 5, "RX_IO");
    assert_eq!(held.counts.perms, loaded.counts.perms, "permutations");
    // Op 0 loads Σ; every lane read at `dp` is absorbed where it lies, none
    // loaded alone.
    let ops = ops(&held);
    let (m, o) = io(&ops[0]);
    assert_eq!((m.abs, o.base), (true, LEDGER.input as u64));
    for op in ops.iter().filter(|op| matches!(op, RxOp::Io(_))) {
        let (m, _) = io(op);
        if !m.abs {
            assert!(
                m.lanes.iter().all(|l| !l.acc || l.ar),
                "a lane at dp loaded alone"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// The refusals
// ---------------------------------------------------------------------------

/// One loaded lane at op 0, stored at `0x2000`, then `after`.
fn store_then(
    spec: &Spec,
    after: impl FnOnce(&mut Emit, recursion::emit::Value),
) -> Result<Program, EmitError> {
    emit::program("store", spec, |b| {
        let x = b.load(At::Abs(0x1000), 1); // 0 IO, 1 IN1
        b.store(0x2000, &x); // 2 OUT1, 3 store
        after(b, x[0]);
    })
}

#[test]
fn a_store_is_last() {
    let spec = Spec::new(Stores::Last(vec![Target::anchored(0x2000, 2)]));
    store_then(&spec, |_, _| {}).expect("a store last");
    let r = store_then(&spec, |b, x| {
        b.add(x, x);
    });
    assert_eq!(r.unwrap_err(), EmitError::StoreNotLast { op: 4 });
    let r = store_then(&spec, |b, x| b.store(0x2008, &[x]));
    r.expect("a second store after the first");
}

#[test]
fn a_phase_program_stores_one_op_its_last() {
    let spec = Spec::new(Stores::Phase(Target::anchored(0x2000, 16)));
    store_then(&spec, |_, _| {}).expect("one store, last");
    let r = store_then(&spec, |b, x| b.store(0x2008, &[x]));
    assert_eq!(r.unwrap_err(), EmitError::NotOneStore { op: 5 });
    let r = emit::program("none", &spec, |b| {
        b.load(At::Abs(0x1000), 1);
    });
    assert_eq!(r.unwrap_err(), EmitError::NotOneStore { op: 2 });
}

#[test]
fn a_store_is_absolute_and_within_its_targets() {
    let spec = Spec::new(Stores::Last(vec![Target::anchored(0x2000, 1)]));
    let p = store_then(&spec, |_, _| {}).expect("within");
    let r = store_then(
        &Spec::new(Stores::Last(vec![Target::anchored(0x2008, 1)])),
        |_, _| {},
    );
    assert_eq!(
        r.unwrap_err(),
        EmitError::StoreOutside {
            op: 3,
            addr: 0x2000
        }
    );
    let r = store_then(&Spec::new(Stores::None), |_, _| {});
    assert_eq!(
        r.unwrap_err(),
        EmitError::StoreOutside {
            op: 3,
            addr: 0x2000
        }
    );
    // The builder stores at absolute addresses only; the records, edited.
    let mut records = p.records.clone();
    let (mut m, o) = io(&RxOp::decode(&records[3]));
    m.abs = false;
    let (mask_a, mask_b) = m.pack();
    records[3] = RxOp::Io(IoOp {
        mask_a,
        mask_b,
        ..o
    })
    .record();
    assert_eq!(
        check(&records, &spec).unwrap_err(),
        EmitError::StoreRelative { op: 3 }
    );
}

#[test]
fn a_stored_lane_is_computed_from_op_0() {
    let spec = |anchored| {
        Spec::new(Stores::Last(vec![Target {
            at: 0x2000,
            lanes: 1,
            anchored,
        }]))
    };
    // From the advice alone: refused, but where the target is exempt.
    let advice = |b: &mut Emit| {
        b.load(At::Abs(0x1000), 1); // 0, 1
        let x = b.load(At::Dp(0), 1); // 2, 3
        b.store(0x2000, &x); // 4, 5
    };
    let r = emit::program("advice", &spec(true), advice);
    assert_eq!(r.unwrap_err(), EmitError::Unanchored { op: 5, slot: 0 });
    emit::program("exempt", &spec(false), advice).expect("an exempt target");
    // A constant is no more computed from op 0.
    let r = emit::program("constant", &spec(true), |b| {
        b.load(At::Abs(0x1000), 1);
        let k = b.base(3);
        b.store(0x2000, &[k]);
    });
    assert_eq!(r.unwrap_err(), EmitError::Unanchored { op: 4, slot: 0 });
    // The advice plus a zero computed from op 0's lane: admitted.
    emit::program("anchored", &spec(true), |b| {
        let sigma = b.load(At::Abs(0x1000), 1);
        let x = b.load(At::Dp(0), 1);
        let zero = b.sub(sigma[0], sigma[0]);
        let y = b.add(x[0], zero);
        b.store(0x2000, &[y]);
    })
    .expect("anchored");
}

#[test]
fn too_many_ops_are_refused() {
    let body = |b: &mut Emit| {
        let x = b.base(1);
        let y = b.add(x, x);
        let z = b.add(y, y);
        b.add(z, z);
    };
    let limits = |limits: Limits| Spec {
        stores: Stores::None,
        limits,
        op0: None,
    };
    emit::program(
        "fits",
        &limits(Limits {
            ops: 4,
            ..Limits::CALL
        }),
        body,
    )
    .expect("4 ops");
    let r = emit::program(
        "long",
        &limits(Limits {
            ops: 3,
            ..Limits::CALL
        }),
        body,
    );
    assert_eq!(
        r.unwrap_err(),
        EmitError::TooManyOps {
            what: "ops",
            ops: 4,
            max: 3
        }
    );
    let r = emit::program(
        "arith",
        &limits(Limits {
            arith: 3,
            ..Limits::CALL
        }),
        body,
    );
    assert_eq!(
        r.unwrap_err(),
        EmitError::TooManyOps {
            what: "RX_ARITH ops",
            ops: 4,
            max: 3
        }
    );
    let r = emit::program(
        "perms",
        &limits(Limits {
            perms: 0,
            ..Limits::CALL
        }),
        |b| {
            let mut sp = b.fresh();
            b.challenge(&mut sp, 1);
        },
    );
    assert_eq!(
        r.unwrap_err(),
        EmitError::TooManyOps {
            what: "permutations",
            ops: 1,
            max: 0
        }
    );
}

#[test]
fn a_word_touched_twice_is_refused() {
    emitted(|b| {
        b.load(At::Dp(0), 1);
        b.load(At::Dp(8), 1);
    });
    let r = emit::program("twice", &Spec::new(Stores::None), |b| {
        b.load(At::Dp(0), 1); // words 0 and 4
        b.load(At::Dp(4), 1); // words 4 and 8
    });
    assert_eq!(
        r.unwrap_err(),
        EmitError::TouchedTwice {
            op: 2,
            abs: false,
            offset: 4
        }
    );
}

#[test]
fn a_challenge_s_picks_read_one_power_block() {
    let p = emitted(|b| {
        let a = b.constant(fp2(2, 0));
        let first = b.chal_powers(FAMILY_128, a);
        let c = b.constant(fp2(3, 0));
        b.chal_powers(FAMILY_128, c);
        let (root, nonce) = (b.base(5), b.base(6));
        b.chal_eval(root, nonce, 0, &first, CLASS);
    });
    let ops = ops(&p);
    let tables: Vec<usize> = (0..ops.len())
        .filter(|&t| matches!(ops[t], RxOp::Chal(c) if ChalMask::unpack(c.mask).and_then(|m| m.kind()) == Some(ChalKind::Table)))
        .collect();
    let picks: Vec<usize> = (0..ops.len())
        .filter(|&t| matches!(ops[t], RxOp::Chal(c) if ChalMask::unpack(c.mask).is_some_and(|m| m.pick)))
        .collect();
    assert_eq!((tables.len(), picks.len()), (2 * 128 + 2, 5));
    // The second PICK pointed at the other power block, a TABLE block of
    // its length as rx_check's rule 2 asks: its rule 3 refuses it, one power
    // block a challenge (rx.md §3.3).
    let (t, other) = (picks[1], tables[128]);
    let mut records = p.records.clone();
    let (_, c) = chal(&ops[t]);
    records[t] = RxOp::Chal(ChalOp {
        d: K * (t - other) as u64,
        ..c
    })
    .record();
    let r = check(&records, &Spec::new(Stores::None));
    let refusal = ProgramError::RxProgram {
        rpc: t as u64,
        rule: 3,
        refusal: RxRefusal::PickBlocks,
    };
    assert_eq!(r.unwrap_err(), EmitError::Rx(refusal));
}

#[test]
fn what_rx_check_refuses_is_a_compiler_error() {
    let p = emitted(|b| {
        let x = b.base(1);
        b.add(x, x);
    });
    let mut records = p.records.clone();
    records[1][2] = 0; // ADD's `da`: its own stamp, no earlier op
    let refusal = ProgramError::RxProgram {
        rpc: 1,
        rule: 2,
        refusal: RxRefusal::Operand,
    };
    assert_eq!(
        check(&records, &Spec::new(Stores::None)).unwrap_err(),
        EmitError::Rx(refusal)
    );
}

#[test]
fn a_sponge_used_after_the_first_store_is_a_misuse() {
    let spec = Spec::new(Stores::Last(vec![Target::anchored(0x2000, 1)]));
    let r = emit::program("late", &spec, |b| {
        let mut sp = b.fresh();
        let x = b.load(At::Abs(0x1000), 1);
        b.store(0x2000, &x);
        b.challenge(&mut sp, 1);
    });
    assert!(matches!(r.unwrap_err(), EmitError::Misuse { .. }));
}
