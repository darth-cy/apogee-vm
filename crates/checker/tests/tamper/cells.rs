//! The tamper harness's cell writer: a shard's committed columns with cells
//! written into them, and its channels recounted as the honest prover would.
//! `harness.rs` re-proves through it, and `host::check`'s twins include this
//! file by path.

use std::slice;

use constraints::PolyAddress;
use field::Fp;
use poly::{MultilinearPoly, PolyBacking};
use program::FamilyId;
use prover::ProverSetup;
use trace::build_multiplicities;

/// One committed cell of one shard, and the value it is set to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    pub family: FamilyId,
    pub shard: u32,
    pub address: PolyAddress,
    pub row: usize,
    pub value: Fp,
}

/// `column` with `row` set to `value`.
fn with_cell(column: &MultilinearPoly, row: usize, value: Fp) -> MultilinearPoly {
    let mut values: Vec<Fp> = (0..column.len()).map(|i| column.get_base(i)).collect();
    values[row] = value;
    MultilinearPoly::new(PolyBacking::Fp(values))
}

/// Shard `(family, index)`'s committed columns with `cells`' for that shard
/// written into them, and its channels recounted as the honest prover would:
/// a channel whose counts are the tamper keeps them, and one whose table does
/// not hold a tampered tuple has no count and keeps its honest one — neither
/// stops another channel's recount. The harness's own tamper of a shard, for
/// any path that holds a shard's columns: `host::check`'s twins use it. Cells
/// of other shards are ignored; a cell naming a column the shard lacks
/// panics.
pub fn tamper_columns(
    setup: &ProverSetup,
    (family, index): (FamilyId, u32),
    columns: &mut [(PolyAddress, MultilinearPoly)],
    cells: &[Cell],
) {
    let mine: Vec<&Cell> = cells
        .iter()
        .filter(|c| (c.family, c.shard) == (family, index))
        .collect();
    if mine.is_empty() {
        return;
    }
    for c in &mine {
        let column = columns
            .iter_mut()
            .find(|(a, _)| *a == c.address)
            .unwrap_or_else(|| panic!("shard ({family}, {index}) has no {}", c.address));
        column.1 = with_cell(&column.1, c.row, c.value);
    }
    let circuit = &setup
        .families
        .iter()
        .find(|f| f.family == family)
        .expect("a registered family")
        .circuit;
    for spec in &circuit.channels {
        if mine.iter().any(|c| c.address == spec.multiplicity) {
            continue;
        }
        let Ok(recount) = build_multiplicities(&circuit.artifact, columns, slice::from_ref(spec))
        else {
            continue;
        };
        for (address, column) in recount {
            let slot = columns
                .iter_mut()
                .find(|(a, _)| *a == address)
                .expect("a count");
            slot.1 = column;
        }
    }
}
