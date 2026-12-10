//! The address spaces: the tags and which addresses each space has — the gate
//! `record`, `from_events`, `self_check` and the archive's check all pass every
//! event through.

use constants::{address_space, guest_memory};
use trace::AddressSpace;

#[test]
fn the_tags_are_the_frozen_constants() {
    for (space, tag) in [
        (AddressSpace::Reg, address_space::REG),
        (AddressSpace::Ram, address_space::RAM),
        (AddressSpace::Pc, address_space::PC),
    ] {
        assert_eq!(space.tag(), tag);
        assert_eq!(AddressSpace::from_tag(tag), Some(space));
    }
    assert_eq!(
        [address_space::REG, address_space::RAM, address_space::PC],
        [1, 2, 3]
    );
    // Every tag is nonzero, so no real tuple is all zeros, and 4 is the tag
    // the next space takes.
    for tag in [0u8, 4, 255] {
        assert_eq!(AddressSpace::from_tag(tag), None, "tag {tag}");
    }
}

#[test]
fn each_space_has_exactly_its_addresses() {
    assert!(AddressSpace::Reg.holds(0) && AddressSpace::Reg.holds(31));
    assert!(!AddressSpace::Reg.holds(32));
    assert!(AddressSpace::Pc.holds(0));
    assert!(!AddressSpace::Pc.holds(4));

    let (origin, top) = (
        guest_memory::RAM_ORIGIN,
        guest_memory::RAM_ORIGIN + guest_memory::RAM_LENGTH,
    );
    let space = AddressSpace::Ram;
    assert!(space.holds(origin) && space.holds(top - 4));
    for addr in [origin + 1, origin + 2, origin + 3, top - 1] {
        assert!(!space.holds(addr), "{addr:#x} is not a word address");
    }
    assert!(!space.holds(0), "0 is below RAM and in no public window");

    // **`Ram` is wider than ordinary RAM**: the two public windows sit below
    // `RAM_ORIGIN` and the advice region above RAM, and all three are
    // `address_space::RAM` tuples (`docs/spec/public-values.md` §4).
    for addr in [
        guest_memory::PUBLIC_INPUT_ORIGIN,
        guest_memory::PUBLIC_OUTPUT_ORIGIN,
        origin - 4,
        guest_memory::ADVICE_ORIGIN,
        0xffff_fffc,
    ] {
        assert!(AddressSpace::Ram.holds(addr), "Ram: {addr:#x}");
    }
    // And the hole stays a hole. **The hole is only below the windows**: at
    // `2^12` the two of them fill `[0x8000, RAM_ORIGIN)` exactly, so there is
    // no gap above them and the geometry is asserted instead — that equality
    // is what makes `2^12` the ceiling, and it is the thing a constant change
    // would silently break.
    assert_eq!(
        guest_memory::PUBLIC_OUTPUT_ORIGIN + guest_memory::PUBLIC_WINDOW_BYTES,
        origin,
        "the two public windows end flush against RAM_ORIGIN"
    );
    for addr in [0, guest_memory::PUBLIC_INPUT_ORIGIN - 4] {
        assert!(!AddressSpace::Ram.holds(addr), "Ram: {addr:#x} is the hole");
    }
}

/// The running count of touched windows is `init_windows`' length at every
/// height of the menu, as the state grows: pass 1's running row cap counts
/// the zero windows its exit will add from it (`docs/spec/streaming.md` §2).
#[test]
fn the_running_window_count_is_the_window_lists_length() {
    use constants::family::HEIGHT_MENU;
    use trace::{init_windows, MemoryState};

    let mut state = MemoryState::new();
    let origin = guest_memory::RAM_ORIGIN;
    // Addresses in ordinary RAM spread over windows of every height, some
    // twice, and the public windows and the advice region, which are no zero
    // window's.
    let addresses = [
        origin,
        origin + 4,
        origin + (1 << 14),
        origin + (1 << 16) + 8,
        origin + (1 << 20),
        origin + (1 << 20) + 4,
        origin + (3 << 22),
        origin + (5 << 24) + 12,
        guest_memory::PUBLIC_INPUT_ORIGIN,
        guest_memory::ADVICE_ORIGIN,
    ];
    let mut ts = 4;
    for (i, addr) in addresses.iter().enumerate() {
        state.record(AddressSpace::Ram, *addr, ts, 0, i as u64 + 1);
        ts += 4;
        for h in HEIGHT_MENU {
            assert_eq!(
                state.touched_ram_window_count(h),
                init_windows(&state, h).len() as u64,
                "after {} addresses, at height {h}",
                i + 1
            );
        }
    }
    // A height off the menu is counted the slow way, alike.
    assert_eq!(
        state.touched_ram_window_count(3 << 12),
        init_windows(&state, 3 << 12).len() as u64
    );
}
