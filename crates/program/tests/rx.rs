//! RX's program tables, binomial table, masks and carries (`docs/spec/rx.md`
//! §3.2, §4.3, §5, §7), each against the page's own numbers spelled out here
//! rather than read from `constants`: a constant that moved would move both
//! sides of a test that read it.

mod common;

use constants::{delegation, ecall, family};
use field::Fp;
use loader::{ProgramImage, RxRecord};
use program::rx::{
    self, ArithCarry, ArithKind, ArithOp, ChalCarry, ChalKind, ChalMask, ChalOp, ChalSlot,
    ChalSums, IoCarry, IoLane, IoMask, IoOp, RoundsCarry, RxOp,
};
use program::{
    decode_program, delegation_carry, field_mask, lookup_tuple, ProgramError, ProgramParams,
    RowField,
};
use test_support::Rng;

const P: u64 = field::A64_C5;

/// `addi x0, x0, 0` at `RAM_ORIGIN`, declaring `RX_RUN` and holding
/// `programs`.
fn image(programs: &[&[RxRecord]]) -> ProgramImage {
    let mut image = common::image_of(0x1_0000, &[0x0000_0013]);
    image.delegations = vec![ecall::RX_RUN];
    image.rx = programs.iter().map(|p| p.to_vec()).collect();
    image
}

fn io(base: u64) -> RxRecord {
    [family::RX_IO as u64, 0x21, 0x400, base, 512, 9, 10]
}

fn arith(k0: u64) -> RxRecord {
    [family::RX_ARITH as u64, 1, 0, 0, 0, k0, P - 1]
}

fn chal(d: u64) -> RxRecord {
    [family::RX_CHAL as u64, 1, d, 0, 0, 0, 0]
}

/// A column's entries as integers.
fn entries(column: &poly::MultilinearPoly) -> Vec<u64> {
    (0..column.len())
        .map(|y| column.get_base(y).to_u64())
        .collect()
}

// ---------------------------------------------------------------------------
// The program tables
// ---------------------------------------------------------------------------

/// §3.2 at `2^16`: each family's ops ascending by rpc from row 0, the rpc
/// then the record's fields, `−1` in every column below; the rpcs are the
/// programs concatenated, interleaved across the families.
#[test]
fn each_program_table_holds_its_familys_ops_by_rpc() {
    // rpc:            0       1         2        3         4        5
    let image = image(&[
        &[io(64), arith(7), chal(512), arith(8)],
        &[],
        &[chal(1024), io(128)],
    ]);
    let params = common::smallest();
    // These records are rows to lay out, not programs `rx_check` admits (a
    // TABLE at `d ≠ 0`, an `rd` of no earlier op), and the families are
    // present by the declaration alone: the config is derived without them.
    let declared = ProgramImage {
        rx: Vec::new(),
        ..image.clone()
    };
    let (_, config) = decode_program(&declared, &params).expect("a declared program at 2^16");
    for f in [
        family::RX_IO,
        family::RX_ARITH,
        family::RX_CHAL,
        family::RX_ROUNDS,
    ] {
        assert!(
            config.families.contains(&(f, 1 << 16)),
            "{f} is present: the image declares RX_RUN"
        );
    }

    let expect: [(u32, &[(u64, RxRecord)]); 3] = [
        (family::RX_IO, &[(0, io(64)), (5, io(128))]),
        (family::RX_ARITH, &[(1, arith(7)), (3, arith(8))]),
        (family::RX_CHAL, &[(2, chal(512)), (4, chal(1024))]),
    ];
    for (f, ops) in expect {
        let width = [7, 7, 6][(f - family::RX_IO) as usize];
        let table = rx::program_table(&image, f, 1 << 16);
        assert_eq!(table.len(), width, "{f}: the table's width");
        assert_eq!(lookup_tuple(f).len(), width, "{f}: lookup_tuple's width");
        for (k, column) in table.iter().enumerate() {
            let values = entries(column);
            assert_eq!(values.len(), 1 << 16, "{f}: column {k} at the height");
            for (y, (rpc, record)) in ops.iter().enumerate() {
                let want = if k == 0 { *rpc } else { record[k] };
                assert_eq!(values[y], want, "{f}: row {y}, column {k}");
            }
            assert!(
                values[ops.len()..]
                    .iter()
                    .all(|&v| v == Fp::MINUS_ONE.to_u64()),
                "{f}: column {k} is -1 below its ops"
            );
        }
        assert_eq!(rx::op_count(&image, f), ops.len() as u64);
    }

    // The setup columns: the table, then RX_CHAL's binomial table; RX_ROUNDS none.
    let widths: Vec<usize> = [
        family::RX_IO,
        family::RX_ARITH,
        family::RX_CHAL,
        family::RX_ROUNDS,
    ]
    .into_iter()
    .map(|f| rx::setup_columns(&image, f, 1 << 16).len())
    .collect();
    assert_eq!(widths, [7, 7, 10, 0]);
    let chal_setup = rx::setup_columns(&image, family::RX_CHAL, 1 << 16);
    for (column, binomial) in chal_setup[6..].iter().zip(rx::binomial_table(1 << 16)) {
        assert_eq!(entries(column), entries(&binomial));
    }
}

/// An image declaring `RX_RUN` without programs has empty tables: every row
/// `−1`, the neutral tuple, and derivation is content.
#[test]
fn no_programs_is_empty_tables() {
    let image = image(&[]);
    decode_program(&image, &common::smallest()).expect("RX_RUN alone derives");
    for f in rx::PROGRAM_FAMILIES {
        for column in rx::program_table(&image, f, 1 << 16) {
            assert!(entries(&column).iter().all(|&v| v == P - 1));
        }
    }
}

/// `RxTableTooShort` at exactly the height: a table keeps a `−1` row, so
/// `h − 1` ops fit and `h` do not, each family counted alone.
#[test]
fn a_program_table_keeps_a_minus_one_row() {
    let h = 1u32 << 12;
    let mut params: ProgramParams = common::smallest();
    for f in [
        family::RX_IO,
        family::RX_ARITH,
        family::RX_CHAL,
        family::RX_ROUNDS,
    ] {
        params.heights[f as usize] = h;
    }
    let ariths = |n: u32| -> Vec<RxRecord> { (0..n).map(|k| arith(k as u64)).collect() };

    // Other families' ops do not count against RX_ARITH's table: a TABLE,
    // fed by an OUT2 of op 0's value in place of the last CONST, and a load,
    // each as `rx_check` admits it.
    let mut fits = ariths(h - 1);
    let out2 = [
        family::RX_ARITH as u64,
        1 << 14,
        512 * (h as u64 - 2),
        0,
        0,
        P - 520,
        0,
    ];
    *fits.last_mut().expect("h - 1 ops") = out2;
    fits.push(chal(0));
    let load = [family::RX_IO as u64, 1 << 5, 0, 0, 0, 0, 0];
    let fits_beside = [fits.as_slice(), &[load]];
    assert!(decode_program(&image(&fits_beside), &params).is_ok());

    let full = ariths(h);
    assert_eq!(
        decode_program(&image(&[&full[..2048], &full[2048..]]), &params).unwrap_err(),
        ProgramError::RxTableTooShort {
            family: family::RX_ARITH,
            ops: h as u64,
            height: h,
        }
    );
    // One menu step up, the same programs fit.
    params.heights[family::RX_ARITH as usize] = 1 << 16;
    assert!(decode_program(&image(&[&full[..]]), &params).is_ok());
}

/// The tables' tuples are the `DECODER` widths of `docs/spec/rx.md` §4.3, and
/// none is an instruction row's: an RX family has no decoded table.
#[test]
fn the_tuples_are_seven_seven_and_six() {
    use RowField::*;
    assert_eq!(
        lookup_tuple(family::RX_IO),
        [Rpc, MaskA, MaskB, Base, Prev, Ka, Kb]
    );
    assert_eq!(
        lookup_tuple(family::RX_ARITH),
        [Rpc, Mask, Da, Db, Dc, K0, K1]
    );
    assert_eq!(lookup_tuple(family::RX_CHAL), [Rpc, Mask, D, Kb, W, I]);
    assert!(lookup_tuple(family::RX_ROUNDS).is_empty());
    for f in [
        family::RX_IO,
        family::RX_ARITH,
        family::RX_CHAL,
        family::RX_ROUNDS,
    ] {
        assert_eq!(field_mask(f), 0, "{f}");
    }
    assert!(rx::PROGRAM_FAMILIES
        .iter()
        .all(|&f| rx::has_program_table(f)));
    assert!(!rx::has_program_table(family::RX_ROUNDS) && rx::is_rx(family::RX_ROUNDS));
    assert!(!rx::is_rx(family::MPT_ROUNDS));
}

/// A record and its op are one value: `decode` and `record` invert each
/// other, a row is the rpc and the record's fields, and the programs keep
/// their first rpcs.
#[test]
fn an_op_is_its_record() {
    let records = [io(64), arith(7), chal(512)];
    for record in records {
        let op = RxOp::decode(&record);
        assert_eq!(op.record(), record);
        assert_eq!(op.family() as u64, record[0]);
        let width = lookup_tuple(op.family()).len();
        let mut row = vec![99];
        row.extend_from_slice(&record[1..width]);
        assert_eq!(op.row(99), row);
    }
    assert_eq!(
        RxOp::decode(&io(64)),
        RxOp::Io(IoOp {
            mask_a: 0x21,
            mask_b: 0x400,
            base: 64,
            prev: 512,
            ka: 9,
            kb: 10,
        })
    );
    assert_eq!(
        RxOp::decode(&arith(7)),
        RxOp::Arith(ArithOp {
            mask: 1,
            da: 0,
            db: 0,
            dc: 0,
            k0: 7,
            k1: P - 1,
        })
    );
    assert_eq!(
        RxOp::decode(&chal(512)),
        RxOp::Chal(ChalOp {
            mask: 1,
            d: 512,
            kb: 0,
            w: 0,
            i: 0,
        })
    );

    let image = image(&[&[io(0), arith(1)], &[], &[chal(2)], &[arith(3), arith(4)]]);
    let firsts: Vec<(u64, usize)> = rx::programs(&image).map(|(at, p)| (at, p.len())).collect();
    assert_eq!(firsts, [(0, 2), (2, 0), (2, 1), (3, 2)]);
    let ops = rx::ops(&image);
    assert_eq!(ops.len(), 5);
    assert_eq!(ops[3], RxOp::decode(&arith(3)));
}

// ---------------------------------------------------------------------------
// The binomial table
// ---------------------------------------------------------------------------

/// Pascal's triangle to row 127: every binomial the table takes, by
/// addition alone, so nothing here shares `program`'s multiplications.
fn pascal() -> Vec<Vec<u128>> {
    let mut rows: Vec<Vec<u128>> = vec![vec![1]];
    for n in 1..128 {
        let above = &rows[n - 1];
        let mut row = vec![1u128; n + 1];
        for k in 1..n {
            row[k] = above[k - 1] + above[k];
        }
        rows.push(row);
    }
    rows
}

/// §4.3's table recomputed from the page: the zero row, then 3,968
/// `FAMILY_128` and 28,864 `FAMILY_64` entries ascending by key, keys unique
/// and none zero, pieces recombining to `e′` with two below `2^32`, and the
/// maxima the page states.
#[test]
fn the_binomial_table_is_the_pages() {
    let c = pascal();
    let choose = |n: u32, k: u32| -> u128 {
        if k > n {
            0
        } else {
            c[n as usize][k as usize]
        }
    };
    let mut want: Vec<(u64, u128, u64)> = Vec::new(); // (key, e', tag)
    for k in 1..=31u32 {
        for cc in 0..128u32 {
            let key = 1 + 4 * k as u64 + (1 << 8) * cc as u64;
            want.push((key, choose(cc, k), 1));
        }
    }
    for k in 1..=41u32 {
        for cc in 0..64u32 {
            for j in 0..=10u32 {
                let e = choose(41, 10) * choose(cc, k) + if j >= 1 { choose(k - 1, j) } else { 0 };
                let key = 2 + 4 * k as u64 + (1 << 8) * cc as u64 + (1 << 30) * j as u64;
                want.push((key, e << 9, 2));
            }
        }
    }
    assert_eq!(want.iter().filter(|w| w.2 == 1).count(), 3_968);
    assert_eq!(want.iter().filter(|w| w.2 == 2).count(), 28_864);
    want.sort_by_key(|w| w.0);
    assert!(
        want.windows(2).all(|w| w[0].0 < w[1].0),
        "the keys are unique"
    );
    assert!(want[0].0 > 0, "no entry has the neutral row's key");

    let rows = rx::binomial_rows();
    assert_eq!(rows.len(), 32_833);
    assert_eq!(rows.len(), delegation::rx::binomial::ROWS);
    assert_eq!(rows[0], [0, 0, 0, 0], "row 0 is the neutral entry");
    for (y, ((key, e, _), row)) in want.iter().zip(&rows[1..]).enumerate() {
        let [k, b0, b1, b2] = *row;
        assert_eq!(k, *key, "row {}", y + 1);
        assert!(
            b0 < 1 << 32 && b1 < 1 << 32,
            "row {}: two pieces are words",
            y + 1
        );
        assert_eq!(
            b0 as u128 + ((b1 as u128) << 32) + ((b2 as u128) << 64),
            *e,
            "row {}: the pieces recombine",
            y + 1
        );
    }

    // The maxima: e' below 2^98.3 for FAMILY_128 and 2^98.8 for FAMILY_64,
    // so b2 is below 2^35 and a challenge's sum of 41 of them below 2^41.
    let max = |tag: u64| {
        want.iter()
            .filter(|w| w.2 == tag)
            .map(|w| w.1)
            .max()
            .unwrap()
    };
    let (m128, m64) = (max(1), max(2));
    assert_eq!(m128, choose(127, 31));
    assert_eq!(m64, (choose(41, 10) * choose(63, 32) + choose(31, 10)) << 9);
    let log = |x: u128| (x as f64).log2();
    assert!(log(m128) > 98.2 && log(m128) < 98.3, "2^{}", log(m128));
    assert!(log(m64) > 98.7 && log(m64) < 98.8, "2^{}", log(m64));
    assert!(rows.iter().all(|r| r[3] < 1 << 35));

    // At a height the rows fill the top and zeros the rest.
    let table = rx::binomial_table(1 << 16);
    assert_eq!(table.len(), 4);
    for (k, column) in table.iter().enumerate() {
        let values = entries(column);
        assert_eq!(values.len(), 1 << 16);
        for (y, row) in rows.iter().enumerate() {
            assert_eq!(values[y], row[k], "column {k}, row {y}");
        }
        assert!(values[rows.len()..].iter().all(|&v| v == 0), "column {k}");
    }
}

/// The key, entry and pieces one at a time, against the page's formulas.
#[test]
fn a_binomial_entry_is_its_positions_share() {
    let c = pascal();
    // FAMILY_128: e' = C(c, k).
    assert_eq!(rx::binomial_key(false, 3, 100, 0), 1 + 12 + 25_600);
    assert_eq!(rx::binomial_entry(false, 3, 100, 0), c[100][3]);
    assert_eq!(rx::binomial_entry(false, 31, 30, 0), 0, "C(30, 31) = 0");
    // FAMILY_64: e' = 2^9·(C(41,10)·C(c, k) + [j ≥ 1]·C(k − 1, j)).
    assert_eq!(
        rx::binomial_key(true, 41, 63, 10),
        2 + 164 + (63 << 8) + (10 << 30)
    );
    assert_eq!(
        rx::binomial_entry(true, 41, 63, 10),
        (c[41][10] * c[63][41] + c[40][10]) << 9
    );
    assert_eq!(
        rx::binomial_entry(true, 5, 9, 0),
        (c[41][10] * c[9][5]) << 9
    );
    assert_eq!(rx::binomial_entry(true, 1, 0, 1), 0, "C(0, 1) twice");
    let e = (1u128 << 98) + (5 << 64) + (7 << 32) + 9;
    assert_eq!(rx::binomial_pieces(e), [9, 7, (1 << 34) + 5]);
}

// ---------------------------------------------------------------------------
// The masks
// ---------------------------------------------------------------------------

/// `RX_IO`'s masks at §5.2's weights: the op's bits 1 to 16, lane slot `j`'s
/// bit `b` at `2^{5+11j+b}` in `mask_a` for `j < 4` and `2^{11(j−4)+b}` in
/// `mask_b` after, the bits in the order acc st pin xr xc ka kb ar ac pout sq.
#[test]
fn the_io_masks_are_at_the_pages_weights() {
    let op = |set: fn(&mut IoMask)| {
        let mut m = IoMask::default();
        set(&mut m);
        m.pack()
    };
    assert_eq!(op(|m| m.rd = true), (1, 0));
    assert_eq!(op(|m| m.fresh = true), (2, 0));
    assert_eq!(op(|m| m.perm = true), (4, 0));
    assert_eq!(op(|m| m.keep = true), (8, 0));
    assert_eq!(op(|m| m.abs = true), (16, 0));

    let bits: [fn(&mut IoLane); 11] = [
        |l| l.acc = true,
        |l| l.st = true,
        |l| l.pin = true,
        |l| l.xr = true,
        |l| l.xc = true,
        |l| l.ka = true,
        |l| l.kb = true,
        |l| l.ar = true,
        |l| l.ac = true,
        |l| l.pout = true,
        |l| l.sq = true,
    ];
    for j in 0..8 {
        for (b, set) in bits.iter().enumerate() {
            let mut m = IoMask::default();
            set(&mut m.lanes[j]);
            let want = if j < 4 {
                (1u64 << (5 + 11 * j + b), 0)
            } else {
                (0, 1u64 << (11 * (j - 4) + b))
            };
            assert_eq!(m.pack(), want, "lane slot {j}, bit {b}");
            assert_eq!(IoMask::unpack(want.0, want.1), Some(m));
        }
    }
    // The frame row's: acc_0 and acc_1.
    assert_eq!(IoMask::FRAME.pack(), ((1 << 5) + (1 << 16), 0));

    // Every pair below 2^49 and 2^44 is one mask, and nothing above.
    let mut rng = Rng::new(0x5eed_0029);
    for _ in 0..10_000 {
        let (a, b) = (rng.next_u64() >> 15, rng.next_u64() >> 20);
        let m = IoMask::unpack(a, b).expect("below the packing's bits");
        assert_eq!(m.pack(), (a, b));
    }
    assert_eq!(IoMask::unpack(1 << 49, 0), None);
    assert_eq!(IoMask::unpack(0, 1 << 44), None);
    assert_eq!(IoLane::from_bits(1 << 11), None);
    assert_eq!(IoLane::from_bits(IoLane::LOAD.bits()), Some(IoLane::LOAD));
}

/// `RX_ARITH`'s mask is one bit, the kinds in §5.3's order from bit 0, named
/// as the circuit names them.
#[test]
fn an_arith_mask_is_one_kinds_bit() {
    let names: Vec<&str> = ArithKind::ALL.iter().map(|k| k.name()).collect();
    assert_eq!(
        names,
        [
            "const", "add", "sub", "mul", "muladd", "inv", "eq", "zero", "range", "split", "read",
            "in1", "in2", "out1", "out2"
        ]
    );
    for (b, kind) in ArithKind::ALL.into_iter().enumerate() {
        assert_eq!(kind.mask(), 1 << b, "{kind:?}");
        assert_eq!(ArithKind::from_mask(1 << b), Some(kind));
    }
    for mask in [0, 3, 1 << 15, (1 << 15) - 1, P - 1] {
        assert_eq!(ArithKind::from_mask(mask), None, "{mask:#x}");
    }
}

/// `RX_CHAL`'s mask at §5.4's weights, `dyn` at `2^13`, every value below
/// `2^14` one mask.
#[test]
fn the_chal_mask_is_at_the_pages_weights() {
    let one = |set: fn(&mut ChalMask)| {
        let mut m = ChalMask::default();
        set(&mut m);
        m.pack()
    };
    assert_eq!(one(|m| m.table = true), 1);
    assert_eq!(one(|m| m.pick = true), 2);
    assert_eq!(one(|m| m.k128 = true), 4);
    assert_eq!(one(|m| m.k64 = true), 8);
    assert_eq!(one(|m| m.first = true), 16);
    assert_eq!(one(|m| m.fam64 = true), 32);
    for q in 0..7 {
        let mut m = ChalMask::default();
        m.bin[q] = true;
        assert_eq!(m.pack(), 1 << (6 + q), "bin_{q}");
    }
    assert_eq!(one(|m| m.data = true), 1 << 13);
    for mask in 0..1u64 << 14 {
        let m = ChalMask::unpack(mask).expect("below 2^14");
        assert_eq!(m.pack(), mask);
    }
    assert_eq!(ChalMask::unpack(1 << 14), None);
    let data = ChalMask::unpack(4 + (1 << 13)).unwrap();
    assert_eq!((data.kind(), data.data), (Some(ChalKind::Check128), true));

    let pick = ChalMask::unpack(2 + 16 + (0b111 << 6)).unwrap();
    assert_eq!(
        (pick.kind(), pick.first, pick.used()),
        (Some(ChalKind::Pick), true, 3)
    );
    assert_eq!(ChalMask::unpack(1).unwrap().kind(), Some(ChalKind::Table));
    assert_eq!(
        ChalMask::unpack(4).unwrap().kind(),
        Some(ChalKind::Check128)
    );
    assert_eq!(ChalMask::unpack(8).unwrap().kind(), Some(ChalKind::Check64));
    assert_eq!(ChalMask::unpack(3).unwrap().kind(), None);
    assert_eq!(ChalMask::unpack(0).unwrap().kind(), None);
}

// ---------------------------------------------------------------------------
// The carries
// ---------------------------------------------------------------------------

/// §7's layouts: each family's length is `delegation_carry`'s, the values sit
/// where the page lists them, and a carry reads back as it was written.
#[test]
fn the_carries_are_laid_out_as_the_page_lists() {
    assert_eq!(
        [
            family::RX_IO,
            family::RX_ARITH,
            family::RX_CHAL,
            family::RX_ROUNDS
        ]
        .map(delegation_carry),
        [28, 11, 52, 18]
    );
    let mut rng = Rng::new(0x5eed_0007);
    let mut lane = || rng.next_u64() % P;

    let io = IoCarry {
        i: 3,
        rpc: 17,
        dp: 0x2_0000,
        op: true,
        x: std::array::from_fn(|_| lane()),
        ports: std::array::from_fn(|_| lane()),
    };
    let v = io.to_carry();
    assert_eq!(v[..4], [3, 17, 0x2_0000, 1]);
    assert_eq!(v[4..20], io.x);
    assert_eq!(v[20..28], io.ports);
    assert_eq!(IoCarry::from_carry(&v), io);
    assert_eq!(
        IoCarry::FRAME.to_carry(),
        [0; 28],
        "the frame carries nothing"
    );

    let arith = ArithCarry {
        i: 4,
        rpc: 18,
        dp: 0x2_0000,
        a: [lane(), lane()],
        b: [lane(), lane()],
        c: [lane(), lane()],
        o: [lane(), lane()],
    };
    let v = arith.to_carry();
    assert_eq!(
        v,
        [
            4, 18, 0x2_0000, arith.a[0], arith.a[1], arith.b[0], arith.b[1], arith.c[0],
            arith.c[1], arith.o[0], arith.o[1]
        ]
    );
    assert_eq!(ArithCarry::from_carry(&v), arith);

    let chal = ChalCarry {
        i: 5,
        rpc: 19,
        dp: 0x2_0000,
        sums: ChalSums {
            acc: [lane(), lane()],
            s: [lane(), lane(), lane()],
            sb: lane(),
            last: lane(),
            j: 9,
        },
        reads: std::array::from_fn(|_| [lane(), lane()]),
        slots: std::array::from_fn(|q| ChalSlot {
            c: 10 + q as u64,
            sg: q % 2 == 0,
            t: q % 3 == 0,
        }),
        lanes: [lane(), lane(), lane(), lane()],
        k: lane(),
        ic: lane(),
    };
    let v = chal.to_carry();
    assert_eq!(v.len(), 52, "rx.md §7: an RX_CHAL entry carries 52 values");
    assert_eq!(v[..3], [5, 19, 0x2_0000]);
    let s = &chal.sums;
    assert_eq!(
        v[3..11],
        [s.acc[0], s.acc[1], s.s[0], s.s[1], s.s[2], s.sb, s.last, 9]
    );
    for q in 0..7 {
        assert_eq!(v[11 + 2 * q..13 + 2 * q], chal.reads[q], "read {q}");
        assert_eq!(
            v[25 + 3 * q..28 + 3 * q],
            [10 + q as u64, (q % 2 == 0) as u64, (q % 3 == 0) as u64],
            "slot {q}"
        );
    }
    assert_eq!(v[46..50], chal.lanes);
    assert_eq!(v[50], chal.k);
    assert_eq!(v[51], chal.ic);
    assert_eq!(ChalCarry::from_carry(&v), chal);
    assert_eq!(
        ChalSums::START.to_values(),
        [0, 0, 0, 0, 0, 0, P - 1, 0],
        "a first PICK starts at position -1"
    );

    let rounds = RoundsCarry {
        i: 6,
        narrow: true,
        u: std::array::from_fn(|_| lane()),
    };
    let v = rounds.to_carry();
    assert_eq!(v[..2], [6, 1]);
    assert_eq!(v[2..], rounds.u);
    assert_eq!(RoundsCarry::from_carry(&v), rounds);
}

/// A carry of the wrong length is not the family's.
#[test]
#[should_panic(expected = "carries 28 values")]
fn a_short_carry_is_refused() {
    IoCarry::from_carry(&[0; 27]);
}

/// A flag is 0 or 1, never a field element at large.
#[test]
#[should_panic(expected = "a carried flag is 0 or 1")]
fn a_flag_carried_as_two_is_refused() {
    let mut v = RoundsCarry::default().to_carry();
    v[RoundsCarry::NARROW] = 2;
    RoundsCarry::from_carry(&v);
}
