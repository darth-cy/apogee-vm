//! The block: one execution's shards as one object. `docs/spec/proof.md`
//! specifies it.
//!
//! A statement is proven by one `ShardProof` per shard of every family, every
//! one of them against one `PublicInputs`, and by one opening per **opening
//! batch**, a range of its shards whose column claims one Akita proof opens
//! (`docs/spec/proof.md` §1, §5.1). A [`BlockProof`] is that set, closed: the
//! static `VmConfig` it was proven under, the statement, the proofs in
//! statement order, and the batches in order, which partition the shards.
//! The openings are the one evidence a block adds to its shard proofs:
//! `verify_block` is the shard checks of `verify_shard` over every shard,
//! each batch's opening and its setup claim, and the block's own structural
//! checks. Its public-data API is what the block verifier's time-window check
//! and the proving suites' occupancy assertions read.
//!
//! [`BlockReconciliation`] is the cross-shard record set as a named type, with
//! a wire form of its own (`docs/spec/proof.md` §9).

use alloc::vec::Vec;

use constants::family;
use field::Fp2;

use crate::shape::{read_batch_shape, write_batch_shape, BatchShape, Kind};
use crate::statement::{check_statement_rows, statement_shards, VmConfig};
use crate::types::{read_opening, write_opening, Opening, PublicInputs, ShardProof, VerifyingKey};
use crate::wire::{Read, Reader, Writer};

/// The most shards one opening batch holds, `docs/spec/proof.md` §5.1: 256
/// groups for the opening at one group a shard (`docs/spec/pcs.md` §7).
/// [`BlockProof::shape`] refuses a longer batch, and the prover cuts no
/// longer one, however much its machine could hold.
///
/// What bounds it: every batch within it plans — the planner plans a root
/// successor's class of at most `2^36` entries, past which the root
/// terminal's Euclidean bound leaves the rank table, and 256 of the menu's
/// costliest shard are 3.3·10^10 entries at one group a shard and 4.4·10^10
/// at three (`tests/plan.rs`); one batch's verification draws at most about
/// 3·10^5 root challenges; and the recursion design's largest leaf verifies
/// about that many shards.
pub const MAX_BATCH_SHARDS: u32 = 256;

/// An opening batch, `docs/spec/proof.md` §5.1: the statement positions
/// `[start, end)`, the batch shape it is opened under if it has one (§5.3),
/// and the one opening of every column claim of their shards, and of its
/// padding shards, made in the batch's own transcript (§5.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningBatch {
    /// `a`, the batch's first statement position.
    pub start: u32,
    /// `b`, one past its last.
    pub end: u32,
    /// The shape and mask the batch is opened under: its shards at the marked
    /// positions, a padding shard at every other, all absorbed at O2a. `None`
    /// for a batch opened as its shards alone, `verify_shard`'s among them.
    pub shape: Option<BatchShape>,
    pub opening: Opening,
}

/// A block's `openings` on the wire, `docs/spec/proof.md` §9: a count, then
/// per batch `start` and `end` as `u32`s, its shape as an `opt<BatchShape>`,
/// and its `Opening` as a length-prefixed byte string. What
/// [`BlockProof::to_bytes`] writes, and the prover's archive with it.
pub fn write_openings(w: &mut Writer, openings: &[OpeningBatch]) {
    w.count(openings.len());
    for batch in openings {
        w.u32(batch.start);
        w.u32(batch.end);
        w.flag(batch.shape.is_some());
        if let Some(shape) = &batch.shape {
            write_batch_shape(w, shape);
        }
        let mut opening = Writer::new();
        write_opening(&mut opening, &batch.opening);
        w.bytes(&opening.bytes);
    }
}

/// [`write_openings`]' inverse, each opening's bytes read whole by its own
/// reader. It holds the batches to nothing: [`BlockProof::shape`] does.
pub fn read_openings(r: &mut Reader) -> Read<Vec<OpeningBatch>> {
    // A batch is two `u32`s, its shape's presence byte and its opening's
    // length at least.
    let n = r.count(4 + 4 + 1 + 4)?;
    (0..n)
        .map(|_| {
            let (start, end) = (r.u32()?, r.u32()?);
            let shape = match r.flag()? {
                true => Some(read_batch_shape(r)?),
                false => None,
            };
            // The opening is a byte string of its own: its reader must
            // consume all of it.
            let mut bytes = Reader::new(r.bytes()?);
            let opening = read_opening(&mut bytes)?;
            bytes.finish()?;
            Ok(OpeningBatch {
                start,
                end,
                shape,
                opening,
            })
        })
        .collect()
}

/// One shard's cross-shard record: what the other shards' verification reads
/// of it, and nothing else. `docs/spec/proof.md` §1.3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardRecord {
    pub family: u32,
    pub shard_index: u32,
    /// `[ts_start, ts_end)`, the shard's claimed time window.
    pub ts_window: [u64; 2],
    /// `[read_root, write_root]`.
    pub roots: [Fp2; 2],
}

/// The cross-shard record set: every shard's record in statement order,
/// `verifier_core::statement_shards`'. Its serialization is
/// `docs/spec/proof.md` §9's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockReconciliation {
    pub records: Vec<ShardRecord>,
}

/// One execution proven: the static shape, the statement, one `ShardProof`
/// per statement shard in statement order, and one [`OpeningBatch`] per
/// opening batch, in order.
///
/// The `VmConfig` is carried rather than only read from the key because the
/// statement descriptor — the static shape plus the per-proof shard counts —
/// is public data of the proof (`docs/spec/proof.md` §2, G2 and G3), and
/// `verify_block` holds the carried copy to the key's. The statement is
/// carried for the same reason and held to the one the verifier was given.
///
/// The prover chooses the batches; [`BlockProof::shape`] holds them to a
/// partition of the shards, and no shard proof depends on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockProof {
    pub config: VmConfig,
    pub statement: PublicInputs,
    pub shards: Vec<ShardProof>,
    pub openings: Vec<OpeningBatch>,
}

impl BlockProof {
    /// The static VM shape this block was proven under.
    pub fn config(&self) -> &VmConfig {
        &self.config
    }

    /// One shard count per family of [`BlockProof::config`], in its order.
    pub fn shard_counts(&self) -> &[u32] {
        &self.statement.shard_counts
    }

    /// How many shards `family` proved: 0 for a family this execution never
    /// reached, and 0 for one the config detaches.
    pub fn shard_count(&self, family: u32) -> u32 {
        self.config
            .families
            .iter()
            .position(|(f, _)| *f == family)
            .and_then(|i| self.statement.shard_counts.get(i).copied())
            .unwrap_or(0)
    }

    /// The statement every shard of this block is proven against.
    pub fn statement(&self) -> &PublicInputs {
        &self.statement
    }

    /// The shard proofs, in statement order.
    pub fn shard_proofs(&self) -> &[ShardProof] {
        &self.shards
    }

    /// The opening batches, in order: a partition of the shards in decoded
    /// blocks.
    pub fn openings(&self) -> &[OpeningBatch] {
        &self.openings
    }

    /// The cross-shard record set, in statement order.
    ///
    /// Well-shaped by construction for a block [`BlockProof::from_bytes`]
    /// decoded or a prover assembled. A hand-built block whose statement
    /// and proofs disagree is a caller error and panics, as
    /// `statement_shards` does on counts that are not its config's.
    pub fn reconciliation(&self) -> BlockReconciliation {
        let shards = statement_shards(&self.config, &self.statement.shard_counts);
        assert!(
            shards.len() == self.shards.len() && shards.len() == self.statement.memory_roots.len(),
            "BlockProof::reconciliation: the statement and the proofs are different shard sets"
        );
        let records = shards
            .iter()
            .enumerate()
            .map(|(i, &(family, shard_index))| ShardRecord {
                family,
                shard_index,
                ts_window: self.shards[i].ts_window,
                roots: self.statement.memory_roots[i],
            })
            .collect();
        BlockReconciliation { records }
    }

    /// The wire form, `docs/spec/proof.md` §9: the `VmConfig`
    /// encoding, the `PublicInputs` encoding, then each `ShardProof`
    /// encoding, each as a length-prefixed byte string; then each opening
    /// batch, `start` and `end` as `u32`s, its shape if it has one and its
    /// `Opening` as a length-prefixed byte string ([`write_openings`]).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(&self.config.to_bytes());
        w.bytes(&self.statement.to_bytes());
        w.count(self.shards.len());
        for p in &self.shards {
            w.bytes(&p.to_bytes());
        }
        write_openings(&mut w, &self.openings);
        w.bytes
    }

    /// Decode, refusing anything [`BlockProof::to_bytes`] would not write,
    /// any block whose statement and proofs are different shard sets, and any
    /// whose batches are not a partition of its shards. So a decoded block's
    /// public-data API is total.
    pub fn from_bytes(bytes: &[u8]) -> Result<BlockProof, &'static str> {
        let mut r = Reader::new(bytes);
        let config = VmConfig::from_bytes(r.bytes()?).ok_or("the block's VmConfig is refused")?;
        let statement = PublicInputs::from_bytes(r.bytes()?)?;
        let n = r.count(4)?;
        let shards = (0..n)
            .map(|_| ShardProof::from_bytes(r.bytes()?))
            .collect::<Result<Vec<_>, _>>()?;
        let openings = read_openings(&mut r)?;
        r.finish()?;
        let block = BlockProof {
            config,
            statement,
            shards,
            openings,
        };
        block.shape()?;
        Ok(block)
    }

    /// The structural rule every decoded block keeps: one shard count per
    /// config family, one root pair and one proof per statement shard, at
    /// most `2^32` rows ([`check_statement_rows`]), the proofs naming the
    /// statement's shards in its order, the opening batches a partition of
    /// the shards, and each batch's shape, where it has one, of at most
    /// [`MAX_BATCH_SHARDS`] positions, every kind bounded ([`Kind::bounded`])
    /// and a mask of one bit a shard of its batch, `docs/spec/proof.md` §1.1,
    /// §1.3, §5.1 and §5.3. Checked at decode and
    /// again by `verify_block`, which takes blocks built in memory too, and
    /// before anything is sized from a shape; [`BlockProof::check_shapes`]
    /// holds the shapes' marked kinds to the shards', which takes the key.
    ///
    /// The partition: the batches run consecutively from shard 0 to the last
    /// shard, each nonempty and of at most [`MAX_BATCH_SHARDS`] shards. So no
    /// shard is skipped or opened twice, a batch indexes only shards the block
    /// has, and a block of no shard has no batch.
    pub fn shape(&self) -> Result<(), &'static str> {
        let counts = &self.statement.shard_counts;
        if counts.len() != self.config.families.len() {
            return Err("the block has not one shard count per config family");
        }
        // Bounded before statement_shards builds the list: counts are data.
        let total: u64 = counts.iter().map(|c| *c as u64).sum();
        if total != self.shards.len() as u64 || total != self.statement.memory_roots.len() as u64 {
            return Err("the block has not one proof and root pair per shard");
        }
        check_statement_rows(&self.config, counts)?;
        let shards = statement_shards(&self.config, counts);
        if shards
            .iter()
            .zip(&self.shards)
            .any(|(&(f, i), p)| (p.family, p.shard_index) != (f, i))
        {
            return Err("the block's proofs are not the statement's shards, in statement order");
        }
        let mut next: u64 = 0;
        for batch in &self.openings {
            if u64::from(batch.start) != next {
                return Err("the opening batches are not consecutive from shard 0");
            }
            if batch.end <= batch.start || batch.end - batch.start > MAX_BATCH_SHARDS {
                return Err("an opening batch is empty or longer than MAX_BATCH_SHARDS");
            }
            if let Some(shape) = &batch.shape {
                shape.holds(batch.end - batch.start)?;
            }
            next = u64::from(batch.end);
        }
        if next != self.shards.len() as u64 {
            return Err("the opening batches do not end at the last shard");
        }
        Ok(())
    }

    /// B3's rest, `docs/spec/proof.md` §5.3: every batch opened under a shape
    /// is embedded in it — the kinds at its marked positions, in order, are
    /// its shards' kinds, each its family's circuit's in `vk`
    /// ([`Kind::of_family`]). [`BlockProof::shape`] has held the shapes'
    /// sizes and masks and the batches to a partition; a block it refuses is
    /// refused here too, never indexed by.
    pub fn check_shapes(&self, vk: &VerifyingKey) -> Result<(), &'static str> {
        for batch in &self.openings {
            let Some(shape) = &batch.shape else { continue };
            let shards = self
                .shards
                .get(batch.start as usize..batch.end as usize)
                .ok_or("an opening batch indexes shards the block has not")?;
            let kinds = shards
                .iter()
                .map(|p| Kind::of_family(vk, p.family))
                .collect::<Option<Vec<Kind>>>()
                .ok_or("an opening batch's proof is of no config family")?;
            shape.embeds(&kinds)?;
        }
        Ok(())
    }
}

impl BlockReconciliation {
    /// The wire form, `docs/spec/proof.md` §9: a list of records,
    /// each `family, shard index, ts_start, ts_end, read root, write root`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.records.len());
        for r in &self.records {
            w.u32(r.family);
            w.u32(r.shard_index);
            w.u64(r.ts_window[0]);
            w.u64(r.ts_window[1]);
            w.fp2(r.roots[0]);
            w.fp2(r.roots[1]);
        }
        w.bytes
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<BlockReconciliation, &'static str> {
        let mut r = Reader::new(bytes);
        // A record is two `u32`s, two `u64`s and two field elements.
        let n = r.count(4 + 4 + 8 + 8 + 16 + 16)?;
        let records = (0..n)
            .map(|_| {
                Ok(ShardRecord {
                    family: r.u32()?,
                    shard_index: r.u32()?,
                    ts_window: [r.u64()?, r.u64()?],
                    roots: [r.fp2()?, r.fp2()?],
                })
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        r.finish()?;
        Ok(BlockReconciliation { records })
    }
}

/// The block's time-window rule, `docs/spec/proof.md` §8: **within each
/// cycle-owning family**, the shards' windows are non-empty, ordered and
/// pairwise disjoint — `ts_end` of shard `i` is at or below `ts_start` of
/// shard `i + 1`.
///
/// Per family, because cycle numbers are global and two families interleave:
/// `ADD_SUB_LUI_AUIPC` may own cycles 1 and 3 while `JUMP_BRANCH_SLT` owns 2,
/// so their windows overlap by construction and a block-wide disjointness
/// rule could never hold. A family that owns no cycles — a window family, whose
/// rows are words — is exempt: its window is not a slice of the execution
/// (`constants::family::CYCLE_OWNING`).
///
/// `records` is in statement order, so a family's records are consecutive and
/// ascending by shard index; that is what makes checking neighbours enough.
/// Each record's window is already `[start, end)` inside the clock: step 4 of
/// `docs/spec/proof.md` §6 holds every shard's to that.
///
/// **What this does and does not bind.** It is a check on the *plan*: nothing
/// in a family's circuit ties a claimed window to the rows committed under it,
/// so `ts_start` is a claim (`docs/spec/proof.md` §8). Cross-shard ordering,
/// cycle uniqueness and pc continuity are carried by the global memory
/// multiset alone (`docs/spec/memory.md` §9).
pub fn check_ts_windows(records: &[ShardRecord]) -> Result<(), &'static str> {
    let owns_cycles = |r: &ShardRecord| {
        family::CYCLE_OWNING
            .get(r.family as usize)
            .copied()
            .unwrap_or(false)
    };
    for r in records.iter().filter(|r| owns_cycles(r)) {
        if r.ts_window[0] >= r.ts_window[1] {
            return Err("a cycle-owning shard's time window is empty");
        }
    }
    for pair in records.windows(2) {
        let (prev, next) = (&pair[0], &pair[1]);
        if prev.family != next.family || !owns_cycles(prev) {
            continue;
        }
        if prev.ts_window[1] > next.ts_window[0] {
            return Err("a family's shard time windows are not ordered and disjoint");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn record(family: u32, shard_index: u32, window: [u64; 2]) -> ShardRecord {
        ShardRecord {
            family,
            shard_index,
            ts_window: window,
            roots: [
                Fp2::from(field::Fp::from_u64(3)),
                Fp2::from(field::Fp::from_u64(5)),
            ],
        }
    }

    /// Two families' windows overlap freely; one family's must be ordered and
    /// disjoint, and neither an empty window nor an overlap passes.
    #[test]
    fn the_window_rule_is_per_cycle_owning_family() {
        let interleaved = vec![
            record(family::ADD_SUB_LUI_AUIPC, 0, [4, 100]),
            record(family::ADD_SUB_LUI_AUIPC, 1, [100, 200]),
            record(family::JUMP_BRANCH_SLT, 0, [8, 180]),
        ];
        assert_eq!(check_ts_windows(&interleaved), Ok(()));

        let mut overlapping = interleaved.clone();
        overlapping[1].ts_window[0] = 99;
        assert_eq!(
            check_ts_windows(&overlapping),
            Err("a family's shard time windows are not ordered and disjoint")
        );

        let mut swapped = interleaved.clone();
        swapped.swap(0, 1);
        swapped[0].shard_index = 0;
        swapped[1].shard_index = 1;
        assert_eq!(
            check_ts_windows(&swapped),
            Err("a family's shard time windows are not ordered and disjoint")
        );

        let mut empty = interleaved.clone();
        empty[0].ts_window = [4, 4];
        assert_eq!(
            check_ts_windows(&empty),
            Err("a cycle-owning shard's time window is empty")
        );
    }

    /// A RAM window family owns no cycles: its shards claim the trivial
    /// window, all of them the same one, and the rule lets them.
    #[test]
    fn a_family_that_owns_no_cycles_is_exempt() {
        let windows = vec![
            record(family::INIT_TEARDOWN, 0, crate::TRIVIAL_TS_WINDOW),
            record(family::ZERO_WINDOWS, 0, crate::TRIVIAL_TS_WINDOW),
            record(family::ZERO_WINDOWS, 1, crate::TRIVIAL_TS_WINDOW),
        ];
        assert_eq!(check_ts_windows(&windows), Ok(()));
    }
}
