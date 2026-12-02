//! Batch shapes and padding, `docs/spec/proof.md` §5.3: a shard's [`Kind`],
//! a [`BatchShape`] a batch may be opened under with the mask of its shards,
//! its wire form and O2a's message (§5.2, §9), and a deployment's [`Profile`],
//! whose shape a block bound for recursion is cut by
//! (`docs/spec/orchestration.md` §1.2).
//!
//! A batch `[a, b)` opened under a shape of `G` positions runs its opening
//! over all `G`: each marked position is the batch's next shard, and every
//! other a **padding shard** of the kind there, its commitments the kind's
//! zero commitments, its point `0^v` and its values 0. Padding shards are
//! ordinary shards to `pcs` and `pcs-verify`; the caller builds the list.
//!
//! An unmarked position's kind is the prover's to write, and the planner and
//! the padding shards are sized from it: every kind of a shape is held to
//! its bounds ([`Kind::bounded`]) before anything is formed from it.

use alloc::vec;
use alloc::vec::Vec;
use core::ops::RangeInclusive;

use constants::family;
use constraints::CircuitArtifact;
use field::{Fp, Fp2};
use pcs_verify::{Commitment, Schedule, Shape, GROUPING};

use crate::block::MAX_BATCH_SHARDS;
use crate::types::{committed_groups, VerifyingKey};
use crate::wire::{Read, Reader, Writer};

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
    /// at a height of the menu is. A shape's kinds are held to it before
    /// anything is sized from them ([`BatchShape::holds`],
    /// [`Padding::new`]): an unmarked position's is the prover's to write,
    /// and the schedule, the root's layout and the padding shards grow with
    /// its rows and columns.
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

/// A batch's **shape** and **mask** (`docs/spec/proof.md` §5.3): the kinds
/// `𝔰 = [κ_0, …, κ_{G−1}]` its opening runs over, and which positions are its
/// shards. The shards of batch `[a, b)` are at the `b − a` marked positions,
/// in order, each of the kind there; every unmarked position is a padding
/// shard of its kind.
///
/// `kinds` alone is a shape of a menu; with the mask it is what a batch is
/// opened under, O2a's message and the wire's `BatchShape`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchShape {
    /// Each position's kind, in order.
    pub kinds: Vec<Kind>,
    /// Each position's mask bit: `true` for a shard of the batch.
    pub mask: Vec<bool>,
}

impl BatchShape {
    /// `kinds` with every position marked: a batch whose shards are the shape
    /// exactly, as a node's own block is (`docs/spec/orchestration.md` §1.1).
    pub fn whole(kinds: Vec<Kind>) -> BatchShape {
        let mask = vec![true; kinds.len()];
        BatchShape { kinds, mask }
    }

    /// `G`, its positions.
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    /// Whether it has no position, which no batch is opened under.
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    /// The marked positions: the batch's shard count.
    pub fn marked(&self) -> usize {
        self.mask.iter().filter(|&&m| m).count()
    }

    /// The unmarked positions' kinds, in order: its padding shards.
    pub fn padding(&self) -> impl Iterator<Item = &Kind> {
        self.kinds
            .iter()
            .zip(&self.mask)
            .filter(|(_, m)| !**m)
            .map(|(k, _)| k)
    }

    /// The mask as O2a packs it: `⌈G/32⌉` lanes, lane `j` holding
    /// `Σ_{i<32} m_{32j+i}·2^i`, 0 past `G` (`docs/spec/proof.md` §5.2).
    pub fn mask_lanes(&self) -> Vec<u32> {
        self.mask
            .chunks(32)
            .map(|bits| {
                bits.iter()
                    .enumerate()
                    .fold(0u32, |lane, (i, &m)| lane | (u32::from(m) << i))
            })
            .collect()
    }

    /// O2a's message under `BATCH_SHAPE` (`docs/spec/proof.md` §5.2): `G`,
    /// the mask's lanes, then each position's kind, four lanes a kind.
    pub fn lanes(&self) -> Vec<Fp> {
        let mut lanes = Vec::with_capacity(1 + self.len().div_ceil(32) + 4 * self.len());
        lanes.push(Fp::from_u64(self.len() as u64));
        lanes.extend(
            self.mask_lanes()
                .into_iter()
                .map(|l| Fp::from_u64(l.into())),
        );
        lanes.extend(self.kinds.iter().flat_map(Kind::lanes));
        lanes
    }

    /// The checks a shape owes its batch of `shards` shards without the key
    /// (`docs/spec/proof.md` §5.3, B3): at most [`MAX_BATCH_SHARDS`]
    /// positions, one mask bit a position, every position's kind bounded
    /// ([`Kind::bounded`]), and exactly `shards` bits set. Nothing is sized
    /// from a shape before these hold: they read its lists and nothing else.
    pub fn holds(&self, shards: u32) -> Result<(), &'static str> {
        if self.len() > MAX_BATCH_SHARDS as usize {
            return Err("a batch shape has more than MAX_BATCH_SHARDS positions");
        }
        if self.mask.len() != self.len() {
            return Err("a batch shape has not one mask bit a position");
        }
        for kind in &self.kinds {
            kind.bounded()?;
        }
        if self.marked() as u64 != u64::from(shards) {
            return Err("a batch shape's mask has not one bit set a shard of its batch");
        }
        Ok(())
    }

    /// Whether the shape **embeds** a batch of shards of `kinds`, in order
    /// (`docs/spec/proof.md` §5.3, B3): [`BatchShape::holds`] for
    /// `kinds.len()` shards, and the kinds at the marked positions, in order,
    /// are `kinds`.
    pub fn embeds(&self, kinds: &[Kind]) -> Result<(), &'static str> {
        let shards = u32::try_from(kinds.len())
            .map_err(|_| "a batch shape's batch has more shards than a u32")?;
        self.holds(shards)?;
        let marked = self.kinds.iter().zip(&self.mask).filter(|(_, m)| **m);
        if marked.zip(kinds).any(|((at, _), shard)| at != shard) {
            return Err("a batch shape's marked kind is not its shard's");
        }
        Ok(())
    }
}

/// A shape's **padding shards** as `pcs_verify` reads them
/// (`docs/spec/proof.md` §5.3): per padding kind, its commitments — each to
/// its columns at `2^v` rows, all zero, under the kind's root level, so every
/// payload is zero lanes — its point `0^v` and its values 0. Formed once a
/// distinct kind, and shared by every position of it.
#[derive(Clone, Debug)]
pub struct Padding {
    /// Each distinct padding kind, with its zero commitments, one a nonempty
    /// group in layout order, and their column counts.
    kinds: Vec<(Kind, Vec<(Commitment, usize)>)>,
    /// Zeros enough for every padding kind's point and values.
    zeros: Vec<Fp2>,
}

impl Padding {
    /// The padding of `shape`, or `None` where it has none: a shape of more
    /// than [`MAX_BATCH_SHARDS`] positions or with a kind not bounded
    /// ([`Kind::bounded`]), refused before anything is sized from it; or one
    /// the planner does not plan (`docs/spec/pcs.md` §5), a kind with no root
    /// level or a batch past every table, which no opening could take.
    ///
    /// The planner sizes its root's layout from the kinds before it refuses
    /// a batch, so the bounds come first (`docs/spec/proof.md` §5.3): a
    /// bounded shape of `G` positions sizes no more than `G` kinds of
    /// [`MAX_KIND_COLUMNS`] columns at `2^22` do. Each zero commitment is
    /// then sized in checked arithmetic before it is allocated.
    pub fn new(shape: &BatchShape) -> Option<Padding> {
        if shape.len() > MAX_BATCH_SHARDS as usize
            || shape.kinds.iter().any(|k| k.bounded().is_err())
        {
            return None;
        }
        let shapes: Vec<Shape> = shape.kinds.iter().map(Kind::shape).collect();
        Schedule::new(&shapes, GROUPING)?;
        let mut kinds: Vec<(Kind, Vec<(Commitment, usize)>)> = Vec::new();
        let mut zeros = 0;
        for kind in shape.padding() {
            if kinds.iter().any(|(k, _)| k == kind) {
                continue;
            }
            let at = kind.shape();
            let mut commitments = Vec::with_capacity(at.columns.len());
            for &columns in &at.columns {
                let (payloads, lanes) = at.commitment_shape(columns);
                // Its `payloads·lanes` zero lanes, sized before allocated.
                payloads.checked_mul(lanes)?;
                let zero = Commitment(vec![vec![Fp::ZERO; lanes]; payloads]);
                commitments.push((zero, columns));
            }
            zeros = core::cmp::max(zeros, core::cmp::max(kind.num_vars as usize, kind.width()));
            kinds.push((*kind, commitments));
        }
        Some(Padding {
            kinds,
            zeros: vec![Fp2::ZERO; zeros],
        })
    }

    /// The padding shard of `kind`, an unmarked kind of the shape this was
    /// formed for; any other is a caller's error and panics.
    pub fn shard(&self, kind: &Kind) -> pcs_verify::Shard<'_> {
        let (_, commitments) = self
            .kinds
            .iter()
            .find(|(k, _)| k == kind)
            .expect("Padding::shard: a padding kind of its shape");
        pcs_verify::Shard {
            commitments: commitments.iter().map(|(c, n)| (c, *n)).collect(),
            point: &self.zeros[..kind.num_vars as usize],
            values: &self.zeros[..kind.width()],
        }
    }
}

/// A [`BatchShape`]'s wire form (`docs/spec/proof.md` §9):
/// `list<(v u32, m u32, w u32, s u32, marked u8)>`. A column count is a
/// `u32`: a kind of a wider group is a caller's error and panics.
pub fn write_batch_shape(w: &mut Writer, shape: &BatchShape) {
    w.count(shape.len());
    for (kind, &marked) in shape.kinds.iter().zip(&shape.mask) {
        w.u32(kind.num_vars);
        for c in kind.columns {
            w.u32(u32::try_from(c).expect("a kind's column count is a u32"));
        }
        w.u8(u8::from(marked));
    }
}

/// [`write_batch_shape`]'s inverse: a count the bytes left cannot hold is
/// refused, and so is one above [`MAX_BATCH_SHARDS`], before anything is
/// reserved; and a mask bit other than 0 or 1. Every kind's bounds and the
/// mask's count are `BlockProof::shape`'s, after decoding
/// ([`BatchShape::holds`]), before anything is sized from them.
pub fn read_batch_shape(r: &mut Reader) -> Read<BatchShape> {
    // A position is four `u32`s and its mask byte.
    let n = r.count(4 * 4 + 1)?;
    if n > MAX_BATCH_SHARDS as usize {
        return Err("a batch shape has more than MAX_BATCH_SHARDS positions");
    }
    let mut kinds = Vec::with_capacity(n);
    let mut mask = Vec::with_capacity(n);
    for _ in 0..n {
        let num_vars = r.u32()?;
        let columns = [r.u32()? as usize, r.u32()? as usize, r.u32()? as usize];
        kinds.push(Kind { num_vars, columns });
        mask.push(match r.u8()? {
            0 => false,
            1 => true,
            _ => return Err("a batch shape's mask bit is not 0 or 1"),
        });
    }
    Ok(BatchShape { kinds, mask })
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

    fn kind(v: u32, m: usize, w: usize, s: usize) -> Kind {
        Kind {
            num_vars: v,
            columns: [m, w, s],
        }
    }

    /// O2a's message is `G`, the mask packed 32 positions a lane, low bit
    /// first, 0 past `G`, then four lanes a kind; every mask bit and every
    /// kind field moves it.
    #[test]
    fn o2a_packs_the_mask_and_lists_the_kinds() {
        let kinds: Vec<Kind> = (0..33)
            .map(|i| kind(12 + i % 3, 2, i as usize, 1))
            .collect();
        let mut mask = vec![false; 33];
        mask[0] = true;
        mask[31] = true;
        mask[32] = true;
        let shape = BatchShape {
            kinds: kinds.clone(),
            mask,
        };
        assert_eq!(shape.mask_lanes(), [1 | (1 << 31), 1]);
        let lanes = shape.lanes();
        assert_eq!(lanes.len(), 1 + 2 + 4 * 33);
        assert_eq!(lanes[0], Fp::from_u64(33));
        assert_eq!(lanes[1], Fp::from_u64(1 | (1 << 31)));
        assert_eq!(lanes[2], Fp::from_u64(1));
        assert_eq!(lanes[3..7], kinds[0].lanes());
        assert_eq!(
            kinds[5].lanes(),
            [14, 2, 5, 1].map(|x| Fp::from_u64(x as u64))
        );
        for g in 0..33 {
            let mut flipped = shape.clone();
            flipped.mask[g] = !flipped.mask[g];
            assert_ne!(flipped.lanes(), lanes, "mask bit {g}");
        }
        for g in [0, 17, 32] {
            for field in 0..4 {
                let mut moved = shape.clone();
                match field {
                    0 => moved.kinds[g].num_vars += 1,
                    f => moved.kinds[g].columns[f - 1] += 1,
                }
                assert_ne!(moved.lanes(), lanes, "kind {g}, field {field}");
            }
        }
    }

    /// A shape embeds a batch whose kinds are the marked positions', in
    /// order, and refuses one past the ceiling, a mask of another length or
    /// count, and a marked kind that is not its shard's.
    #[test]
    fn a_shape_embeds_its_batch_and_nothing_else() {
        let (a, b, c) = (kind(16, 3, 0, 0), kind(16, 2, 0, 1), kind(20, 9, 4, 0));
        let shape = BatchShape {
            kinds: vec![a, b, b, c],
            mask: vec![true, false, true, true],
        };
        assert_eq!(shape.embeds(&[a, b, c]), Ok(()));
        assert_eq!(shape.padding().copied().collect::<Vec<_>>(), [b]);
        assert_eq!(
            shape.embeds(&[a, c, b]),
            Err("a batch shape's marked kind is not its shard's")
        );
        assert_eq!(
            shape.embeds(&[a, b]),
            Err("a batch shape's mask has not one bit set a shard of its batch")
        );
        let mut short = shape.clone();
        short.mask.pop();
        assert_eq!(
            short.embeds(&[a, b]),
            Err("a batch shape has not one mask bit a position")
        );
        let wide = BatchShape::whole(vec![a; MAX_BATCH_SHARDS as usize + 1]);
        assert_eq!(
            wide.holds(MAX_BATCH_SHARDS + 1),
            Err("a batch shape has more than MAX_BATCH_SHARDS positions")
        );
        assert_eq!(BatchShape::whole(vec![a, b]).embeds(&[a, b]), Ok(()));
    }

    /// The wire form reads back what it wrote, `4 + 17·G` bytes, and a mask
    /// byte other than 0 or 1 is refused; so are a count past the bytes
    /// left, `u32::MAX` among them, and one of `MAX_BATCH_SHARDS + 1`
    /// positions whose bytes are all there, before anything is reserved.
    #[test]
    fn the_wire_form_reads_back() {
        let shape = BatchShape {
            kinds: vec![kind(16, 3, 0, 1), kind(22, 40, 70, 0)],
            mask: vec![false, true],
        };
        let mut w = Writer::new();
        write_batch_shape(&mut w, &shape);
        assert_eq!(w.bytes.len(), 4 + 17 * 2);
        let mut r = Reader::new(&w.bytes);
        assert_eq!(read_batch_shape(&mut r), Ok(shape));
        assert_eq!(r.finish(), Ok(()));
        let mut bad = w.bytes.clone();
        bad[4 + 16] = 2;
        assert_eq!(
            read_batch_shape(&mut Reader::new(&bad)),
            Err("a batch shape's mask bit is not 0 or 1")
        );
        assert!(read_batch_shape(&mut Reader::new(&w.bytes[..20])).is_err());

        let mut huge = w.bytes.clone();
        huge[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            read_batch_shape(&mut Reader::new(&huge)),
            Err("a count is longer than the bytes left")
        );
        let wide = BatchShape::whole(vec![kind(16, 3, 0, 1); MAX_BATCH_SHARDS as usize + 1]);
        let mut w = Writer::new();
        write_batch_shape(&mut w, &wide);
        assert_eq!(
            read_batch_shape(&mut Reader::new(&w.bytes)),
            Err("a batch shape has more than MAX_BATCH_SHARDS positions")
        );
    }

    /// **A kind is bounded** (`docs/spec/proof.md` §5.3): `v` from 12 to
    /// 22 and at most `MAX_KIND_COLUMNS` columns, each bound refused by
    /// name at one past it, at `2^40` rows and at `u32::MAX` and `usize::MAX`
    /// of either; a shape with such a kind at any position, marked or not,
    /// is refused by `holds` before its mask's count is read, and
    /// `Padding::new` refuses it, and a shape of more than
    /// `MAX_BATCH_SHARDS` positions, before the planner sees them — two of
    /// the cases one the planner would plan. Bounded kinds pad as before.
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
            let marked = kind(12, 3, 0, 0);
            for (kinds, mask) in [
                (vec![marked, k], vec![true, false]),
                (vec![k, marked], vec![true, false]),
            ] {
                let shape = BatchShape { kinds, mask };
                assert_eq!(shape.holds(1), want, "{k:?}");
                assert_eq!(shape.holds(2), want, "{k:?}, a count wrong too");
                assert!(Padding::new(&shape).is_none(), "{k:?}");
            }
        }

        // Two the planner plans: `2^30` rows of one column, and 400 columns
        // at `2^12`. And a shape a position past the ceiling.
        for k in [kind(30, 1, 0, 0), kind(12, 400, 0, 0)] {
            assert!(Schedule::new(&[k.shape()], GROUPING).is_some(), "{k:?}");
            let shape = BatchShape {
                kinds: vec![kind(12, 3, 0, 0), k],
                mask: vec![true, false],
            };
            assert!(Padding::new(&shape).is_none(), "{k:?}");
        }
        let small = kind(12, 3, 0, 0);
        let mut long = BatchShape::whole(vec![small; MAX_BATCH_SHARDS as usize + 1]);
        long.mask[0] = false;
        assert!(Padding::new(&long).is_none());

        let padded = BatchShape {
            kinds: vec![small, kind(12, most, 0, 0), kind(16, 2, 0, 1)],
            mask: vec![true, false, false],
        };
        assert_eq!(padded.holds(1), Ok(()));
        let padding = Padding::new(&padded).expect("bounded kinds pad");
        let shard = padding.shard(&kind(12, most, 0, 0));
        assert_eq!((shard.point.len(), shard.values.len()), (12, most));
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
