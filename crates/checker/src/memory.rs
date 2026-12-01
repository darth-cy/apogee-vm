//! The memory frame's columns, built **from the memory event log**: the
//! independent reading of `docs/spec/memory.md` §2.1 and §2.4 that
//! `crates/trace`'s production builders are held to.
//!
//! `trace::build_memory_columns` and `trace::build_frame_witness` read a
//! shard's **rows**, because that is what a streaming prover has in hand — it
//! never materializes the log at all (`docs/spec/streaming.md` §3). This module
//! is the same two tables computed from the log instead, sharing no code with
//! them, so that "a shard's columns are its execution's memory queries" stays a
//! claim something checks rather than a claim the one implementation defines.
//! `crates/checker/tests/memory.rs` is where the two are compared, over every
//! fixture guest's real execution.
//!
//! It is a validator and not a prover path: nothing here is reachable from
//! `crates/prover`, and it is `O(events)` per shard by design, the log being
//! the thing it reads.

use constants::address_space;
use constants::lookup_channel;
use constants::memory::TS_STEP;
use constraints::memory::{
    frame, frame_hi, frame_query_takes, gap_c0, gap_c1, gap_hi, rd_inv, rd_is_zero, rd_selected,
    rd_selected_hi, FrameForm, CYCLE, FIELD_ADDR, FIELD_MASK, FIELD_READ_TS, FIELD_READ_VALUE,
    FIELD_WRITE_VALUE, FRAME_DELTA, FRAME_MIN_ADVANCE, FRAME_SPACE, RD,
};
use constraints::PolyAddress;
use field::Fp;
use poly::{MultilinearPoly, PolyBacking};
use trace::{MemoryEvent, MemoryEventLog};

/// `values`, zero-padded to `height`, in the narrowest backing that holds its
/// largest entry — `docs/spec/memory.md`'s column convention, written out here
/// rather than shared, because a column that differed only in its backing would
/// be a difference this comparison must catch.
fn column(mut values: Vec<u64>, height: usize) -> MultilinearPoly {
    values.resize(height, 0);
    let max = values.iter().copied().max().unwrap_or(0);
    let backing = if max <= 1 {
        let mut limbs = vec![0u64; height.div_ceil(64)];
        for (i, v) in values.iter().enumerate() {
            limbs[i / 64] |= v << (i % 64);
        }
        PolyBacking::U1(limbs, height)
    } else if max <= u8::MAX as u64 {
        PolyBacking::U8(values.into_iter().map(|v| v as u8).collect())
    } else if max <= u16::MAX as u64 {
        PolyBacking::U16(values.into_iter().map(|v| v as u16).collect())
    } else if max <= u32::MAX as u64 {
        PolyBacking::U32(values.into_iter().map(|v| v as u32).collect())
    } else {
        PolyBacking::Fp(values.into_iter().map(Fp::from_u64).collect())
    };
    MultilinearPoly::new(backing)
}

/// Each of `cycles`' frame queries, `None` where the cycle has none, from one
/// pass over the log.
///
/// An event takes the first slot of its row still free whose space and slot are
/// its own — the routing rule of `docs/spec/memory.md` §2.1, which is exact, no
/// two queries sharing a space and a slot. An unmatched event panics.
fn frame_rows(
    log: &MemoryEventLog,
    queries: &[usize],
    cycles: &[u64],
    height: usize,
) -> Vec<Vec<Option<MemoryEvent>>> {
    assert!(
        cycles.len() <= height,
        "memory columns: {} cycles do not fit {height} rows",
        cycles.len()
    );
    let top = cycles.iter().copied().max().unwrap_or(0);
    let mut row_of: Vec<Option<usize>> = vec![None; top as usize + 1];
    for (i, &cycle) in cycles.iter().enumerate() {
        assert!(
            row_of[cycle as usize].replace(i).is_none(),
            "memory columns: cycle {cycle} is asked for twice"
        );
    }
    let mut rows = vec![vec![None; queries.len()]; cycles.len()];
    for event in log.events() {
        let Some(&Some(i)) = row_of.get(event.cycle() as usize) else {
            continue;
        };
        let row = &mut rows[i];
        let at = (0..queries.len())
            .find(|&at| {
                let q = queries[at];
                row[at].is_none() && frame_query_takes(q, event.space.tag(), event.delta())
            })
            .unwrap_or_else(|| {
                panic!(
                    "memory columns: cycle {} has a {:?} query at slot {} that no free frame \
                     query of {queries:?} takes",
                    event.cycle(),
                    event.space,
                    event.delta()
                )
            });
        row[at] = Some(*event);
    }
    for (row, cycle) in rows.iter().zip(cycles) {
        assert!(
            row[0].is_some(),
            "memory columns: the log has no cycle {cycle}"
        );
    }
    rows
}

/// An execution family's frame columns from the log, `docs/spec/memory.md`
/// §2.1 — five per query, a register's values by their low words, then each
/// register query's two high words: the independent reading of
/// `trace::build_memory_columns`.
pub fn memory_columns_from_log(
    log: &MemoryEventLog,
    queries: &[usize],
    cycles: &[u64],
    height: usize,
) -> Vec<(PolyAddress, MultilinearPoly)> {
    let rows = frame_rows(log, queries, cycles, height);
    let mut out = vec![(CYCLE, column(cycles.to_vec(), height))];
    for at in 0..queries.len() {
        let field = |f: fn(&MemoryEvent) -> u64| {
            let values = rows.iter().map(|row| row[at].as_ref().map_or(0, f));
            column(values.collect(), height)
        };
        out.push((frame(at, FIELD_MASK), field(|_| 1)));
        out.push((frame(at, FIELD_ADDR), field(|e| e.addr as u64)));
        out.push((frame(at, FIELD_READ_TS), field(|e| e.read_ts)));
        out.push((
            frame(at, FIELD_READ_VALUE),
            field(|e| e.read_value % (1 << 32)),
        ));
        out.push((
            frame(at, FIELD_WRITE_VALUE),
            field(|e| e.write_value % (1 << 32)),
        ));
    }
    for (at, &q) in queries.iter().enumerate() {
        if FRAME_SPACE[q] != address_space::REG {
            continue;
        }
        // A register value's high word: the read's, then the write's.
        for write in [false, true] {
            let values = rows.iter().map(|row| {
                row[at].as_ref().map_or(0, |e| {
                    let value = if write { e.write_value } else { e.read_value };
                    value >> 32
                })
            });
            out.push((
                frame_hi(queries, at, write),
                column(values.collect(), height),
            ));
        }
    }
    out
}

/// A `TIMESTAMP` chunk's width: the standard frame's high gap chunk is the gap
/// above it.
const TIMESTAMP_CHUNK: u32 = lookup_channel::BITS[lookup_channel::TIMESTAMP as usize];

/// `2^16`, a `RANGE16` chunk's range: the compact frame's gap chunks are the
/// gap's base-`2^16` digits 1 and 2 (`docs/spec/memory.md` §2.4).
const HALFWORD: u64 = 1 << lookup_channel::BITS[lookup_channel::RANGE16 as usize];

/// The frame's witness columns in `form` from the log,
/// `docs/spec/memory.md` §2.4: the independent reading of
/// `trace::build_frame_witness`. A query's gap columns are `W[s] <q>_gap_hi`
/// in the standard frame, and `W[2s] <q>_gap_c0`, `W[2s + 1] <q>_gap_c1` in
/// the compact frame, the gap's second and third 16-bit digits; the x0
/// gadget's four follow every query's. The form is the caller's, never read
/// off `height`.
pub fn frame_witness_from_log(
    log: &MemoryEventLog,
    queries: &[usize],
    form: FrameForm,
    cycles: &[u64],
    height: usize,
) -> Vec<(PolyAddress, MultilinearPoly)> {
    let rows = frame_rows(log, queries, cycles, height);
    let mut out = Vec::new();
    for (at, &q) in queries.iter().enumerate() {
        // The gap below the query's write, 0 where the cycle has no query.
        let gap = |digit: fn(u64) -> u64| {
            let values = rows.iter().map(|row| {
                row[at].map_or(0, |e| {
                    let ts = TS_STEP * e.cycle() + FRAME_DELTA[q];
                    digit(ts - e.read_ts - FRAME_MIN_ADVANCE[q])
                })
            });
            column(values.collect(), height)
        };
        match form {
            FrameForm::Standard => out.push((gap_hi(at), gap(|g| g >> TIMESTAMP_CHUNK))),
            FrameForm::Compact => {
                out.push((gap_c0(at), gap(|g| g / HALFWORD % HALFWORD)));
                out.push((gap_c1(at), gap(|g| g / (HALFWORD * HALFWORD))));
            }
        }
    }
    let Some(at) = queries.iter().position(|&q| q == RD) else {
        return out;
    };
    let width = form.gap_columns(queries.len());
    let named = rows.iter().map(|row| row[at].filter(|e| e.addr != 0));
    let mut inv: Vec<Fp> = named
        .clone()
        .map(|e| {
            e.map_or(Fp::ZERO, |e| {
                let addr = Fp::from_u64(e.addr as u64);
                addr.inverse()
                    .expect("a nonzero register index is invertible")
            })
        })
        .collect();
    inv.resize(height, Fp::ZERO);
    out.push((rd_inv(width), MultilinearPoly::new(PolyBacking::Fp(inv))));
    let is_zero = rows
        .iter()
        .map(|row| row[at].map_or(0, |e| (e.addr == 0) as u64));
    out.push((rd_is_zero(width), column(is_zero.collect(), height)));
    let selected = named
        .clone()
        .map(|e| e.map_or(0, |e| e.write_value % (1 << 32)));
    out.push((rd_selected(width), column(selected.collect(), height)));
    let selected_hi = named.map(|e| e.map_or(0, |e| e.write_value / (1 << 32)));
    out.push((rd_selected_hi(width), column(selected_hi.collect(), height)));
    out
}
