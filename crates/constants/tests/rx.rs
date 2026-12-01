//! RX's numbers (`docs/spec/rx.md` §1, §4) and the retired channel against the
//! constants they are defined beside, because each is a claim about another
//! constant.

use constants::delegation::{rx, Per, TYPES};
use constants::{ecall, family, lookup_channel};

/// §1: `RX_RUN` is four families in family order, `RX_IO` its frame family
/// and the one whose entries have words, a frame's among them.
#[test]
fn rx_run_is_four_families_and_rx_io_alone_has_words() {
    let rows: Vec<_> = TYPES.iter().filter(|t| t.1 == ecall::RX_RUN).collect();
    let families: Vec<u32> = rows.iter().map(|t| t.0).collect();
    assert_eq!(
        families,
        [
            family::RX_IO,
            family::RX_ARITH,
            family::RX_CHAL,
            family::RX_ROUNDS
        ]
    );
    let shapes: Vec<(usize, u32)> = rows.iter().map(|t| (t.2, t.3)).collect();
    assert_eq!(shapes, [(rx::IO_WORDS, 1), (0, 1), (0, 1), (0, 16)]);
    const { assert!(rx::FRAME <= rx::IO_WORDS, "a frame is an RX_IO entry") }
    let kinds: Vec<Per> = rows.iter().map(|t| t.4).collect();
    assert_eq!(kinds, [Per::RxIo, Per::RxOp, Per::RxOp, Per::RxPermutation]);
}

/// §4.2: an op's stamp `K·i` is below `2^29` for every op a call runs, and
/// the frame's words are distinct.
#[test]
fn every_op_stamp_is_below_2_29() {
    assert_eq!(rx::K as u64 * rx::MAX_OPS as u64, 1 << 29);
    let mut words = [rx::PROG, rx::COUNT, rx::DATA, rx::ZERO];
    words.sort_unstable();
    assert_eq!(words, [0, 1, 2, 3]);
    assert_eq!(rx::FRAME, words.len());
}

/// §4.3: `RX_CHAL`'s cap is a menu height below the menu's top, at or above
/// its `RANGE16` floor and its default.
#[test]
fn rx_chal_is_capped_below_the_menus_top() {
    let cap = family::RX_CHAL_MAX_HEIGHT;
    let top = family::HEIGHT_MENU[family::HEIGHT_MENU.len() - 1];
    assert!(family::HEIGHT_MENU.contains(&cap) && cap < top);
    assert!(cap.trailing_zeros() >= lookup_channel::BITS[lookup_channel::RANGE16 as usize]);
    assert!(family::DEFAULT_HEIGHTS[family::RX_CHAL as usize] <= cap);
}

/// A retired channel keeps an inert entry in every table indexed by channel:
/// no range, no bound, named so.
#[test]
fn a_retired_channel_is_inert() {
    for c in lookup_channel::RETIRED {
        assert!(c < lookup_channel::COUNT);
        assert!(!lookup_channel::IS_RANGE[c as usize]);
        assert_eq!(lookup_channel::BITS[c as usize], 0);
        assert_eq!(lookup_channel::NAMES[c as usize], "retired");
    }
}
