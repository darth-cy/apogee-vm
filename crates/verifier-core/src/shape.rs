//! A shard's [`Kind`] (`docs/spec/proof.md` §5.1): its trace variables and its
//! circuit's `M`, `W` and `S` column counts, which alone fix its commitments'
//! shapes and root level, and whose sequence fixes a batch's groups and
//! schedule.
//!
//! Every kind is held to its bounds ([`Kind::bounded`]) before anything is
//! sized from it. And a deployment's [`Profile`]: an app config's families
//! at their heights and counts, whose statement order at those counts is a
//! node class's shape.

use alloc::vec;
use alloc::vec::Vec;
use core::ops::RangeInclusive;

use constants::family;
use constraints::CircuitArtifact;
use field::Fp;
use pcs_verify::Shape;

use crate::types::{committed_groups, VerifyingKey};

/// The most committed columns a kind has, `|M| + |W| + |S|`
/// (`docs/spec/proof.md` §5.3): Akita's widest commitment at `2^22` rows,
/// `constraints::delegation::MAX_COMMITTED`, which every family's circuit
/// keeps at every height of the menu. [`Kind::bounded`] refuses a wider
/// kind before anything is sized from it.
pub const MAX_KIND_COLUMNS: usize = constraints::delegation::MAX_COMMITTED;

/// A kind's trace variables, `v` (`docs/spec/proof.md` §5.3): from the
/// height menu's least height's to its greatest's, 12 to 22, the menu
/// ascending. Every config's heights are on the menu.
const KIND_VARS: RangeInclusive<u32> = family::HEIGHT_MENU[0].trailing_zeros()
    ..=family::HEIGHT_MENU[family::HEIGHT_MENU.len() - 1].trailing_zeros();

/// A shard's **kind**, `κ = (v, |M|, |W|, |S|)` (`docs/spec/proof.md` §5.3):
/// its columns' variable count and its circuit's `M`, `W` and `S` column
/// counts, 0 for a group it has not. A family's circuit at a height fixes it,
/// and it alone fixes the shard's commitments' shapes and root level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Kind {
    /// `v`: every committed column has `2^v` rows.
    pub num_vars: u32,
    /// `[|M|, |W|, |S|]`, in layout order.
    pub columns: [usize; 3],
}

impl Kind {
    /// The kind of a shard of `artifact`'s circuit: its trace height and its
    /// committed groups' column counts.
    pub fn of(artifact: &CircuitArtifact) -> Kind {
        Kind {
            num_vars: artifact.trace_vars,
            columns: committed_groups(artifact),
        }
    }

    /// The kind of a shard of `family` under `vk`, by the key's circuit for
    /// it; `None` for a family the key has no circuit for.
    pub fn of_family(vk: &VerifyingKey, family: u32) -> Option<Kind> {
        let at = vk.config.families.iter().position(|(f, _)| *f == family)?;
        vk.circuits.get(at).map(|c| Kind::of(&c.artifact))
    }

    /// Its shape (`docs/spec/pcs.md` §5): its nonempty groups in layout
    /// order.
    pub fn shape(&self) -> Shape {
        Shape {
            num_vars: self.num_vars,
            columns: self.columns.iter().copied().filter(|&c| c > 0).collect(),
        }
    }

    /// Its nonempty groups, as indices `0` (`M`), `1` (`W`), `2` (`S`).
    pub fn present(&self) -> Vec<usize> {
        (0..3).filter(|&k| self.columns[k] > 0).collect()
    }

    /// Its committed columns, every group's.
    pub fn width(&self) -> usize {
        self.columns
            .iter()
            .fold(0usize, |a, c| a.saturating_add(*c))
    }

    /// Whether it is **bounded** (`docs/spec/proof.md` §5.3): `v` from 12
    /// to 22, the height menu's least and greatest heights' variables, and
    /// at most [`MAX_KIND_COLUMNS`] committed columns. Every family's kind
    /// at a height of the menu is. A kind is held to it before anything is
    /// sized from it: the schedule and the root's layout grow with its rows
    /// and columns.
    pub fn bounded(&self) -> Result<(), &'static str> {
        if !KIND_VARS.contains(&self.num_vars) {
            return Err("a batch shape's kind has fewer rows than 2^12 or more than 2^22");
        }
        if self.width() > MAX_KIND_COLUMNS {
            return Err("a batch shape's kind has more than MAX_KIND_COLUMNS columns");
        }
        Ok(())
    }

    /// Its four lanes in O2a's message, `[v, |M|, |W|, |S|]`.
    pub fn lanes(&self) -> [Fp; 4] {
        let [m, w, s] = self.columns.map(|c| Fp::from_u64(c as u64));
        [Fp::from_u64(u64::from(self.num_vars)), m, w, s]
    }
}

/// A deployment's **profile** (`docs/spec/orchestration.md` §1.2): an app
/// config's families, each at its height with a count, a family of no shard
/// at 0. Its [`Profile::shape`] is its statement order at those counts, each
/// position the kind of its family's circuit at its height: a batch shape a
/// block of that config bound for recursion is cut by.
///
/// A family at 0 has no position but stays: a block's `OPEN` walks every
/// family of its config, so a class's table opens each of a profile's
/// families (`docs/spec/recursion.md` §6.4), and a profile that left one out
/// would name another config, whose programs no block of this one reaches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    /// `(family, height, count)`, a count of 0 a family of no shard.
    pub families: Vec<(u32, u32, u32)>,
}

impl Profile {
    /// The profile of `config` at `counts`, one count per config family:
    /// every family of the config at its height and count, a family of no
    /// shard at 0. Counts that are not one per family are a caller's error
    /// and panic.
    pub fn of(config: &crate::VmConfig, counts: &[u32]) -> Profile {
        assert_eq!(
            config.families.len(),
            counts.len(),
            "Profile::of: one count per config family"
        );
        let families = config
            .families
            .iter()
            .zip(counts)
            .map(|(&(f, h), &c)| (f, h, c))
            .collect();
        Profile { families }
    }

    /// The reference deployment's one profile, the reference block's
    /// statement (`docs/spec/orchestration.md` §1.2, the recursion design's
    /// `data/reference-block-model.py`): 43 shards, its shape's leaf class
    /// `N20`. It serves the reference run's config, which is these 21
    /// families at these heights and no other ([`Profile::serves`]).
    pub fn reference() -> Profile {
        use family as x;
        const W: u32 = 1 << 16;
        let families = vec![
            (x::INIT_TEARDOWN, W, 1),
            (x::ZERO_WINDOWS, W, 6),
            (x::ADD_SUB_LUI_AUIPC, 1 << 22, 1),
            (x::JUMP_BRANCH_SLT, 1 << 20, 1),
            (x::BITWISE, 1 << 20, 1),
            (x::MUL_DIV, 1 << 20, 1),
            (x::MEM_WORD, 1 << 20, 2),
            (x::MEM_SUBWORD, 1 << 20, 1),
            (x::PUBLIC_INPUT, x::PUBLIC_WINDOW_HEIGHT, 1),
            (x::PUBLIC_OUTPUT, x::PUBLIC_WINDOW_HEIGHT, 1),
            (x::ADVICE_WINDOWS, W, 6),
            (x::POSEIDON2, W, 1),
            (x::POSEIDON2_ROUNDS, W, 9),
            (x::FALCON, W, 1),
            (x::FALCON_SPLIT, W, 1),
            (x::FALCON_PRODUCT, W, 1),
            (x::FALCON_SAMPLE, W, 1),
            (x::FALCON_DECODE, W, 4),
            (x::MPT, W, 1),
            (x::MPT_NODES, W, 1),
            (x::MPT_ROUNDS, W, 1),
        ];
        Profile { families }
    }

    /// Whether it **serves** `config`, a profile of it
    /// (`docs/spec/orchestration.md` §1.2): it names exactly `config`'s
    /// families, each once and at `config`'s height for it, a family of no
    /// shard at 0 among them — none left out, none `config` lacks, none at
    /// another height. A block of `config` is cut by the shapes of the
    /// profiles that serve it alone: one of a family more or fewer names
    /// another config, whose `OPEN` walks other families
    /// (`docs/spec/recursion.md` §6.4), even where the two shapes agree.
    pub fn serves(&self, config: &crate::VmConfig) -> bool {
        let mut named: Vec<(u32, u32)> = self.families.iter().map(|&(f, h, _)| (f, h)).collect();
        let mut families = config.families.clone();
        named.sort_unstable();
        families.sort_unstable();
        named == families
    }

    /// Its shard count: its counts' sum.
    pub fn shards(&self) -> u64 {
        self.families.iter().map(|&(.., c)| u64::from(c)).sum()
    }

    /// Its shape: its statement order at its counts (`docs/spec/proof.md`
    /// §1.2) — `INIT_TEARDOWN`, `ZERO_WINDOWS`, then every other family
    /// ascending — each position the kind of its family's registered circuit
    /// at its height (`VmConfig::circuit`). `None` for a family with no
    /// circuit at its height, or a height not a power of two.
    pub fn shape(&self) -> Option<Vec<Kind>> {
        let lead = |f: u32| match f {
            family::INIT_TEARDOWN => 0,
            family::ZERO_WINDOWS => 1,
            _ => 2,
        };
        let mut families = self.families.clone();
        families.sort_by_key(|&(f, ..)| (lead(f), f));
        let mut shape = Vec::new();
        for (f, h, count) in families {
            if !h.is_power_of_two() {
                return None;
            }
            let circuit = constraints::family_circuit(f, h.trailing_zeros())?;
            let kind = Kind::of(&circuit.artifact);
            shape.extend(core::iter::repeat_n(kind, count as usize));
        }
        Some(shape)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pcs_verify::{Schedule, GROUPING};

    fn kind(v: u32, m: usize, w: usize, s: usize) -> Kind {
        Kind {
            num_vars: v,
            columns: [m, w, s],
        }
    }

    /// **A kind is bounded** (`docs/spec/proof.md` §5.3): `v` from 12 to
    /// 22 and at most `MAX_KIND_COLUMNS` columns, each bound refused by
    /// name at one past it, at `2^40` rows and at `u32::MAX` and `usize::MAX`
    /// of either — two of the cases ones the planner would plan.
    #[test]
    fn a_kind_out_of_bounds_is_refused_before_anything_is_sized() {
        let rows = Err("a batch shape's kind has fewer rows than 2^12 or more than 2^22");
        let columns = Err("a batch shape's kind has more than MAX_KIND_COLUMNS columns");
        let most = MAX_KIND_COLUMNS;
        for k in [
            kind(12, 3, 0, 0),
            kind(13, 3, 0, 1),
            kind(22, 1, 0, 0),
            kind(12, most, 0, 0),
            kind(22, 124, 124, 124),
        ] {
            assert_eq!(k.bounded(), Ok(()), "{k:?}");
        }
        for (k, want) in [
            (kind(0, 1, 0, 0), rows),
            (kind(11, 3, 0, 0), rows),
            (kind(23, 3, 0, 0), rows),
            (kind(40, 1, 0, 0), rows),
            (kind(u32::MAX, 1, 0, 0), rows),
            (kind(12, most + 1, 0, 0), columns),
            (kind(16, 124, 124, 125), columns),
            (kind(12, 1 << 28, 0, 0), columns),
            (kind(12, 1 << 40, 0, 0), columns),
            (kind(22, u32::MAX as usize, 0, 0), columns),
            (kind(22, usize::MAX, usize::MAX, 0), columns),
        ] {
            assert_eq!(k.bounded(), want, "{k:?}");
        }

        // Two the planner plans, which bounds alone refuse: `2^30` rows of
        // one column, and 400 columns at `2^12`.
        for k in [kind(30, 1, 0, 0), kind(12, 400, 0, 0)] {
            assert!(Schedule::new(&[k.shape()], GROUPING).is_some(), "{k:?}");
            assert!(k.bounded().is_err(), "{k:?}");
        }
    }

    /// Every family's kind at every height of the menu it has a circuit at
    /// is bounded (`docs/spec/proof.md` §5.3), so B3 refuses no shard's.
    #[test]
    fn every_family_kind_at_a_menu_height_is_bounded() {
        let mut kinds = 0;
        for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
            for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
                if let Some(c) = constraints::family_circuit(f, vars) {
                    let k = Kind::of(&c.artifact);
                    assert_eq!(k.bounded(), Ok(()), "family {f} at 2^{vars}: {k:?}");
                    kinds += 1;
                }
            }
        }
        assert!(kinds > 0, "the registry has circuits");
    }

    /// A profile names its config's every family, one of no shard at 0
    /// (`docs/spec/orchestration.md` §1.2): `Profile::of` keeps it in config
    /// order, where it adds no position to the shape and no shard to the
    /// count, and the profile still serves the config.
    #[test]
    fn a_profile_keeps_a_family_of_no_shard() {
        let config = crate::VmConfig {
            families: vec![
                (family::ADD_SUB_LUI_AUIPC, 1 << 20),
                (family::BITWISE, 1 << 20),
                (family::INIT_TEARDOWN, 1 << 16),
                (family::ZERO_WINDOWS, 1 << 16),
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            ],
            bytecode_size_words: 1 << 20,
        };
        let p = Profile::of(&config, &[2, 0, 1, 0, 1, 1]);
        assert_eq!(
            p.families,
            [
                (family::ADD_SUB_LUI_AUIPC, 1 << 20, 2),
                (family::BITWISE, 1 << 20, 0),
                (family::INIT_TEARDOWN, 1 << 16, 1),
                (family::ZERO_WINDOWS, 1 << 16, 0),
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT, 1),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT, 1),
            ]
        );
        assert_eq!(p.shards(), 5);
        assert!(p.serves(&config));
        // The counted families alone place positions: the shape is the one
        // of the profile without the families at 0.
        let counted = Profile {
            families: p.families.iter().copied().filter(|f| f.2 > 0).collect(),
        };
        let shape = p.shape().expect("the registry's circuits");
        assert_eq!(Some(&shape), counted.shape().as_ref());
        assert_eq!(shape.len(), 5);
    }

    /// **A profile serves exactly its config** (`docs/spec/orchestration.md`
    /// §1.2): `Profile::of`'s serves its config, its families in any order,
    /// and no profile serves the config with a family left out — one of no
    /// shard among them, whose shape is the same — or with a family the
    /// config lacks, at another height or named twice. The reference
    /// profile serves the config of its 21 families at its heights, one
    /// `VmConfig::from_bytes` admits, and not that config with `ATOMICS`
    /// beside them, though each of its families is one of that config's.
    #[test]
    fn a_profile_serves_exactly_its_config() {
        let config = crate::VmConfig {
            families: vec![
                (family::ADD_SUB_LUI_AUIPC, 1 << 20),
                (family::BITWISE, 1 << 20),
                (family::INIT_TEARDOWN, 1 << 16),
                (family::ZERO_WINDOWS, 1 << 16),
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
            ],
            bytecode_size_words: 1 << 20,
        };
        let p = Profile::of(&config, &[2, 0, 1, 0, 1, 1]);
        assert!(p.serves(&config));
        let mut reversed = p.clone();
        reversed.families.reverse();
        assert!(reversed.serves(&config));

        let without = |f: u32| Profile {
            families: p.families.iter().copied().filter(|g| g.0 != f).collect(),
        };
        assert_eq!(without(family::BITWISE).shape(), p.shape());
        assert!(!without(family::BITWISE).serves(&config));
        assert!(!without(family::ADD_SUB_LUI_AUIPC).serves(&config));
        let mut extra = p.clone();
        extra.families.push((family::MUL_DIV, 1 << 20, 0));
        assert!(!extra.serves(&config));
        let mut taller = p.clone();
        taller.families[1].1 = 1 << 22;
        assert!(!taller.serves(&config));
        let mut twice = p.clone();
        twice.families.push(p.families[0]);
        assert!(!twice.serves(&config));

        let reference = Profile::reference();
        let mut families: Vec<(u32, u32)> =
            reference.families.iter().map(|&(f, h, _)| (f, h)).collect();
        families.sort_unstable();
        let own = crate::VmConfig {
            families,
            bytecode_size_words: family::DEFAULT_BYTECODE_SIZE_WORDS,
        };
        assert_eq!(
            crate::VmConfig::from_bytes(&own.to_bytes()).as_ref(),
            Some(&own)
        );
        assert!(reference.serves(&own));
        let mut more = own.clone();
        more.families.push((family::ATOMICS, 1 << 20));
        more.families.sort_unstable();
        assert!(reference
            .families
            .iter()
            .all(|&(f, h, _)| more.height(f) == Some(h)));
        assert!(!reference.serves(&more));
    }
}
