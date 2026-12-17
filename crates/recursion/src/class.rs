//! The node's one class (`docs/spec/orchestration.md` §1,
//! `docs/spec/recursion.md` §2.1, §5.1), once named `N22`: its numbers are
//! constants.
//!
//! It fixes a node's R-profile heights ([`HEIGHTS`]), its slot count `T`
//! ([`SLOTS`]), its advice windows `k` ([`WINDOWS`]) and its window height,
//! and so its statement's one shape, `𝔫` ([`shape`]). Its table
//! ([`crate::table`]) is a function of the standard pairs and
//! `K` (the leaf's) or of the node statement and the pairs (the join's), its
//! image ([`crate::image`]) of its table.

use constants::delegation::rx::MAX_OPS;
use constants::family;
use program::ProgramParams;
use verifier_core::{Kind, Profile};

use crate::emit::Limits;

/// The window families' height (`docs/spec/orchestration.md` §1):
/// `INIT_TEARDOWN`, `ZERO_WINDOWS` and `ADVICE_WINDOWS`.
pub const WINDOW_HEIGHT: u32 = 1 << 18;

/// Rows of each RX family, or what a table or a run takes of them:
/// `RX_IO`, `RX_ARITH`, `RX_CHAL` ops, and `RX_ROUNDS`' sixteen rows a
/// permutation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rows {
    pub io: u64,
    pub arith: u64,
    pub chal: u64,
    pub rounds: u64,
}

impl Rows {
    /// A program's rows: its counts, a permutation sixteen `RX_ROUNDS` rows.
    pub fn of(counts: &crate::emit::Counts) -> Rows {
        Rows {
            io: counts.io,
            arith: counts.arith,
            chal: counts.chal,
            rounds: 16 * counts.perms,
        }
    }

    /// `self + other`, family by family.
    pub fn plus(&self, other: &Rows) -> Rows {
        Rows {
            io: self.io + other.io,
            arith: self.arith + other.arith,
            chal: self.chal + other.chal,
            rounds: self.rounds + other.rounds,
        }
    }

    /// The families by name, `RX_IO` first.
    pub fn named(&self) -> [(&'static str, u64); 4] {
        [
            ("RX_IO", self.io),
            ("RX_ARITH", self.arith),
            ("RX_CHAL", self.chal),
            ("RX_ROUNDS", self.rounds),
        ]
    }
}

/// The heights of `RX_IO`, `RX_ARITH`, `RX_CHAL` and `RX_ROUNDS`, as
/// measured (`docs/spec/orchestration.md` §1): each on the trace-height
/// menu (`constants::family::HEIGHT_MENU`), the leaf's table keeps a `−1`
/// row below each, and its worst run lies within them
/// (`tests/capacity.rs`). A height off the menu derives no
/// image (`HeightNotOnMenu`).
pub const HEIGHTS: Rows = Rows {
    io: 1 << 20,
    arith: 1 << 22,
    chal: 1 << 20,
    rounds: 1 << 22,
};

/// `T`, the slots: frames of the driver's calls.
pub const SLOTS: u32 = 1 << 12;

/// `k`, the advice windows: the host pads a node's advice to exactly these
/// (`docs/spec/orchestration.md` §1.1).
pub const WINDOWS: u32 = 16;

/// The advice's bytes at most, its payload as the host hands it to the
/// executor (`docs/spec/recursion.md` §2.4): `k` windows of
/// `WINDOW_HEIGHT` words less word 0, the payload's length, which the
/// executor writes before it. A payload of exactly this many bytes fills
/// the `k` windows, as the host pads a node's (`crate::prove::io`).
pub const ADVICE_BYTES: u64 = 4 * (WINDOWS as u64 * WINDOW_HEIGHT as u64 - 1);

/// The most ops a program has (`docs/spec/recursion.md` §5): fewer than
/// `2^20` in all; `RX_ARITH`'s and `RX_CHAL`'s, whose calls fill one shard
/// each, and `RX_IO`'s and the permutations', a run's one shard of each,
/// within the heights.
pub const LIMITS: Limits = Limits {
    ops: MAX_OPS as u64 - 1,
    io: HEIGHTS.io,
    arith: HEIGHTS.arith,
    chal: HEIGHTS.chal,
    perms: HEIGHTS.rounds / 16,
};

/// A class's own numbers: its RX families' heights and its advice windows
/// `k`. The tree's one class, [`NODE`], and W's, [`WRAP`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class {
    pub heights: Rows,
    pub windows: u32,
}

/// The tree's class, `N22`.
pub const NODE: Class = Class {
    heights: HEIGHTS,
    windows: WINDOWS,
};

/// W's class (`docs/spec/recursion.md` §4.8), from its table and its worst
/// run (`tests/capacity.rs`), each on the menu: `RX_IO` and `RX_CHAL` at
/// `2^18`, `RX_ARITH` and `RX_ROUNDS` at `2^22`; four advice windows.
pub const WRAP: Class = Class {
    heights: Rows {
        io: 1 << 18,
        arith: 1 << 22,
        chal: 1 << 18,
        rounds: 1 << 22,
    },
    windows: 4,
};

impl Class {
    /// The R-profile at its heights, the config its image derives
    /// (`docs/spec/recursion.md` §2.1): the window families, the compact
    /// `ADD_SUB_LUI_AUIPC`, the public pair and the four RX families,
    /// ascending.
    pub fn config(&self) -> Vec<(u32, u32)> {
        let h = self.heights;
        let mut families = vec![
            (family::INIT_TEARDOWN, WINDOW_HEIGHT),
            (family::ZERO_WINDOWS, WINDOW_HEIGHT),
            (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            (family::ADVICE_WINDOWS, WINDOW_HEIGHT),
            (family::ADD_SUB_LUI_AUIPC, family::ADD_SUB_COMPACT_HEIGHT),
            (family::RX_IO, h.io as u32),
            (family::RX_ARITH, h.arith as u32),
            (family::RX_CHAL, h.chal as u32),
            (family::RX_ROUNDS, h.rounds as u32),
        ];
        families.sort_unstable();
        families
    }

    /// Its statement as a profile (`docs/spec/orchestration.md` §1.1,
    /// §1.2): one shard of every family but `ADVICE_WINDOWS`, `k` of it,
    /// and `ZERO_WINDOWS`, at 0, as a profile names a family of no shard.
    pub fn profile(&self) -> Profile {
        let families = self
            .config()
            .into_iter()
            .map(|(f, h)| {
                let count = match f {
                    family::ADVICE_WINDOWS => self.windows,
                    family::ZERO_WINDOWS => 0,
                    _ => 1,
                };
                (f, h, count)
            })
            .collect();
        Profile { families }
    }

    /// What derivation takes besides the image (`program::decode_program`):
    /// the defaults, each R-profile family at its height.
    pub fn params(&self) -> ProgramParams {
        let mut params = ProgramParams::defaults();
        for (f, h) in self.config() {
            params.heights[f as usize] = h;
        }
        params
    }

    /// The advice's bytes at most, as [`ADVICE_BYTES`] is the tree's.
    pub fn advice_bytes(&self) -> u64 {
        4 * (u64::from(self.windows) * u64::from(WINDOW_HEIGHT) - 1)
    }
}

/// [`NODE`]'s config.
pub fn config() -> Vec<(u32, u32)> {
    NODE.config()
}

/// [`NODE`]'s profile.
pub fn profile() -> Profile {
    NODE.profile()
}

/// `𝔫`, the node shape: the profile's statement order, each position its
/// family's kind. The R-profile's families have circuits at its heights, so
/// this is never `None` once the registry holds them.
pub fn shape() -> Option<Vec<Kind>> {
    profile().shape()
}

/// [`NODE`]'s derivation parameters.
pub fn params() -> ProgramParams {
    NODE.params()
}
