//! The node's classes and their menus, `docs/spec/orchestration.md` §1 and
//! `docs/spec/recursion.md` §2.1, §5.1.
//!
//! A [`Class`] fixes a node's R-profile heights, its slot count `K`, its
//! advice windows `k` and its window height, and so its statement's one
//! shape, `𝔫(c)` ([`Class::shape`]). A [`Menu`] is what a class verifies: the
//! node shapes of the deployment's classes, which it joins, and the profiles
//! whose leaf class it is. A class's table ([`crate::table`]) is a function
//! of the two, its image ([`crate::image`]) of its table.

use constants::delegation::rx::MAX_OPS;
use constants::family;
use pcs_verify::params::GROUPING;
use program::ProgramParams;
use verifier_core::{Kind, Profile};

use crate::emit::Limits;
use crate::node::batch::root_class;
use crate::node::Layout;
use crate::programs::opening::Root;

/// Every class's window families' height (`docs/spec/orchestration.md` §1):
/// `INIT_TEARDOWN`, `ZERO_WINDOWS` and `ADVICE_WINDOWS`.
pub const WINDOW_HEIGHT: u32 = 1 << 18;

/// A node class (`docs/spec/orchestration.md` §1's table), each fixed as it
/// is built here: its four RX families' heights, `K` and `k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
    N20,
    N22,
}

/// A class's rows of each RX family, or what a table or a run takes of them:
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

impl Class {
    /// The two classes, the smaller first.
    pub const ALL: [Class; 2] = [Class::N20, Class::N22];

    /// Its name, as orchestration.md writes it.
    pub fn name(self) -> &'static str {
        match self {
            Class::N20 => "N20",
            Class::N22 => "N22",
        }
    }

    /// The heights of `RX_IO`, `RX_ARITH`, `RX_CHAL` and `RX_ROUNDS`, as
    /// measured (`docs/spec/orchestration.md` §1): each on the trace-height
    /// menu (`constants::family::HEIGHT_MENU`), the reference deployment's
    /// tables keep a `−1` row below each, and the reference leaf's run and a
    /// join's of its fan-in lie within them (`tests/capacity.rs`). A height
    /// off the menu derives no image (`HeightNotOnMenu`): `N20`'s `RX_ARITH`
    /// and `RX_ROUNDS` are `2^22`, where `2^21` would hold them.
    pub fn heights(self) -> Rows {
        let [io, arith, chal, rounds]: [u32; 4] = match self {
            Class::N20 => [1 << 18, 1 << 22, 1 << 18, 1 << 22],
            Class::N22 => [1 << 20, 1 << 22, 1 << 20, 1 << 22],
        };
        Rows {
            io: io.into(),
            arith: arith.into(),
            chal: chal.into(),
            rounds: rounds.into(),
        }
    }

    /// `K`, its slots: frames of the driver's calls.
    pub fn slots(self) -> u32 {
        match self {
            Class::N20 => 1 << 11,
            Class::N22 => 1 << 12,
        }
    }

    /// `k`, its advice windows: the host pads a node's advice to exactly
    /// these (`docs/spec/orchestration.md` §1.1). `N20`'s are the owner's 6
    /// (§1 there): at 4 they bound its joins, at five children, and at 6 its
    /// `RX_ARITH` does, at six (`tests/capacity.rs`).
    pub fn windows(self) -> u32 {
        match self {
            Class::N20 => 6,
            Class::N22 => 16,
        }
    }

    /// The advice's bytes at most, its payload as the host hands it to the
    /// executor (`docs/spec/recursion.md` §2.4): `k` windows of
    /// `WINDOW_HEIGHT` words less word 0, the payload's length, which the
    /// executor writes before it. A payload of exactly this many bytes fills
    /// the `k` windows, as the host pads a node's (`crate::prove::io`).
    pub fn advice_bytes(self) -> u64 {
        4 * (u64::from(self.windows()) * u64::from(WINDOW_HEIGHT) - 1)
    }

    /// The R-profile at its heights, the config a node image derives
    /// (`docs/spec/recursion.md` §2.1): the window families, the compact
    /// `ADD_SUB_LUI_AUIPC`, the public pair and the four RX families,
    /// ascending.
    pub fn config(self) -> Vec<(u32, u32)> {
        let h = self.heights();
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

    /// Its node's statement as a profile (`docs/spec/orchestration.md`
    /// §1.1, §1.2): one shard of every family but `ADVICE_WINDOWS`, `k` of
    /// it, and `ZERO_WINDOWS`, at 0, as a profile names a family of no shard;
    /// `Profile::of` its config at a node's shard counts.
    pub fn profile(self) -> Profile {
        let families = self
            .config()
            .into_iter()
            .map(|(f, h)| {
                let count = match f {
                    family::ADVICE_WINDOWS => self.windows(),
                    family::ZERO_WINDOWS => 0,
                    _ => 1,
                };
                (f, h, count)
            })
            .collect();
        Profile { families }
    }

    /// `𝔫(c)`, its node shape: its profile's statement order, each position
    /// its family's kind. Every class's families have circuits at its
    /// heights, so this is never `None` once the registry holds them.
    pub fn shape(self) -> Option<Vec<Kind>> {
        self.profile().shape()
    }

    /// What derivation takes besides the image (`program::decode_program`):
    /// the defaults, each R-profile family at the class's height.
    pub fn params(self) -> ProgramParams {
        let mut params = ProgramParams::defaults();
        for (f, h) in self.config() {
            params.heights[f as usize] = h;
        }
        params
    }

    /// The most ops a program of the class has (`docs/spec/recursion.md`
    /// §5): fewer than `2^20` in all; `RX_ARITH`'s and `RX_CHAL`'s, whose
    /// calls fill one shard each, and `RX_IO`'s and the permutations', its
    /// run's one shard of each, within the heights.
    pub fn limits(self) -> Limits {
        let h = self.heights();
        Limits {
            ops: u64::from(MAX_OPS) - 1,
            io: h.io,
            arith: h.arith,
            chal: h.chal,
            perms: h.rounds / 16,
        }
    }

    /// Where its image puts the frames and the ledger
    /// (`docs/spec/recursion.md` §2.2): [`crate::image::layout`].
    pub fn layout(self) -> Layout {
        crate::image::layout(self)
    }
}

/// A class's menu (`docs/spec/orchestration.md` §1.2): the deployment's
/// classes, whose node shapes every class joins, and the profiles whose leaf
/// class this one is, each a base config's mix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Menu {
    /// Smallest first, each once.
    pub classes: Vec<Class>,
    /// By ascending root class, then in the order the deployment names them.
    pub profiles: Vec<Profile>,
}

impl Menu {
    /// The menu of `classes` and `profiles`, in §1.2's order.
    pub fn new(classes: &[Class], profiles: &[Profile]) -> Menu {
        let mut classes = classes.to_vec();
        classes.sort_unstable();
        classes.dedup();
        let mut profiles = profiles.to_vec();
        // Stable: equal root classes keep the deployment's order.
        profiles.sort_by_key(|p| p.shape().as_deref().map_or(usize::MAX, class_of));
        Menu { classes, profiles }
    }

    /// The reference deployment's (`docs/spec/orchestration.md` §1.2), which
    /// runs `N20` and `N22` and names one profile, the reference block's,
    /// whose leaf class is `N20`: `N20`'s menu is `𝔫(N20)`, `𝔫(N22)` and the
    /// reference shape, `N22`'s the two node shapes.
    pub fn reference(class: Class) -> Menu {
        match class {
            Class::N20 => Menu::new(&[Class::N20, Class::N22], &[Profile::reference()]),
            Class::N22 => Menu::new(&[Class::N20, Class::N22], &[]),
        }
    }

    /// Its shapes, in order, each once: the node shapes, then the profiles'.
    /// `ROOT(𝔰)`, `PROFILE(𝔰)`, `GROUP(𝔰, g)` and `ROOT_END(𝔰)` are named by
    /// a shape's index here (`crate::table::names`). A class or profile with
    /// no shape (a family the registry has no circuit for at its height) is
    /// left out; the table refuses it.
    pub fn shapes(&self) -> Vec<Vec<Kind>> {
        let mut out: Vec<Vec<Kind>> = Vec::new();
        let all = self
            .classes
            .iter()
            .map(|c| c.shape())
            .chain(self.profiles.iter().map(Profile::shape));
        for shape in all.flatten() {
            if !out.contains(&shape) {
                out.push(shape);
            }
        }
        out
    }
}

/// The root class `2^μ` of a batch of `kinds` grouped by shard, or
/// `usize::MAX` where no table plans it.
pub fn class_of(kinds: &[Kind]) -> usize {
    Root::new(kinds, GROUPING).map_or(usize::MAX, |r| root_class(&r.plan.schedule))
}
