//! A recursion node's numbers (`docs/spec/recursion.md` §1, §3.4, §4.7)
//! against the tables that name them and the layouts they size, because each
//! is a claim about another constant.

use constants::guest_memory::PUBLIC_PAYLOAD_BYTES;
use constants::recursion::{phase, seal, FAM_MAX, NODE_INPUT_BYTES, NODE_JOURNAL_BYTES};

/// §3.4: the nine seal kinds are 1 to 9 in the page's order, each named at
/// `kind − 1`, and none is 0.
#[test]
fn the_seal_kinds_are_1_to_9_in_order() {
    let kinds = [
        (seal::LEDGER, "LEDGER"),
        (seal::NODE, "NODE"),
        (seal::CONTEXT, "CONTEXT"),
        (seal::BATCH, "BATCH"),
        (seal::CLAIM, "CLAIM"),
        (seal::LINK, "LINK"),
        (seal::KEY, "KEY"),
        (seal::LIST, "LIST"),
        (seal::CURSOR, "CURSOR"),
    ];
    for (i, (kind, name)) in kinds.iter().enumerate() {
        assert_eq!(*kind, i as u64 + 1, "{name}");
        assert_eq!(seal::NAMES[*kind as usize - 1], *name);
    }
    assert_eq!(seal::NAMES.len(), kinds.len());
}

/// §4.7: the phases are 0 to 4, `IDLE` first and `OPEN_k` at `1 + k`, each
/// named at its number, every one below `COUNT`.
#[test]
fn the_phases_are_numbered_from_idle() {
    let phases = [
        (phase::IDLE, "IDLE"),
        (phase::OPEN_0, "OPEN_0"),
        (phase::OPEN_1, "OPEN_1"),
        (phase::BATCH, "BATCH"),
        (phase::TAKE, "TAKE"),
    ];
    for (i, (number, name)) in phases.iter().enumerate() {
        assert_eq!(*number, i as u64, "{name}");
        assert_eq!(phase::NAMES[*number as usize], *name);
    }
    assert_eq!(phase::COUNT as usize, phases.len());
    assert_eq!(phase::OPEN_1, phase::OPEN_0 + 1);
}

/// §1.1 and §1.2: the public input is two `u32`s and `FAM_MAX` identities of
/// 8 lanes, the journal its fields' bytes at a 22-variable setup claim, and
/// each fits a public window's payload.
#[test]
fn the_node_forms_have_their_layouts_sizes() {
    const LANE: usize = 8;
    const DIGEST: usize = 8 * LANE;
    const EXT: usize = 2 * LANE;
    assert_eq!(FAM_MAX, 16);
    assert_eq!(NODE_INPUT_BYTES, 4 + 4 + FAM_MAX * DIGEST);
    // layer, fam, ρ and s, nblocks and nsegs, h_start, h_end and segs: with
    // the window's length word, 80 lanes.
    assert_eq!(
        NODE_JOURNAL_BYTES,
        4 + DIGEST + (22 * EXT + EXT) + 4 + 4 + 3 * DIGEST
    );
    assert_eq!(4 + NODE_JOURNAL_BYTES, 80 * LANE);
    const {
        assert!(NODE_INPUT_BYTES <= PUBLIC_PAYLOAD_BYTES as usize);
        assert!(NODE_JOURNAL_BYTES <= PUBLIC_PAYLOAD_BYTES as usize);
    }
}
