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
use constants::memory::{READ_ROOT, WRITE_ROOT};
use field::Fp2;

use crate::statement::{check_order, check_statement_rows, statement_shards, VmConfig};
use crate::types::{
    read_opening, write_opening, Opening, PublicInputs, ShardProof, VerifyError, VerifyingKey,
};
use crate::wire::{Read, Reader, Writer};

/// The most shards one opening batch holds, `docs/spec/proof.md` §5.1: 256
/// groups for the opening at one group a shard (`docs/spec/pcs.md` §7).
/// [`BlockProof::shape`] refuses a longer batch, and the prover cuts no
/// longer one, however much its machine could hold.
///
/// What bounds it: every batch within it plans — the planner plans a root
/// successor's class of at most `2^36` entries, past which the root
/// terminal's Euclidean bound leaves the rank table, and 256 of the costliest
/// shard a registered family makes are 3.3·10^10 entries at one group a shard
/// and 4.4·10^10 at three (`tests/plan.rs`); and one batch's verification
/// draws at most about 3·10^5 root challenges. A deployment's batch size `K`
/// is at most it (`docs/spec/proof.md` §5.1).
pub const MAX_BATCH_SHARDS: u32 = 256;

/// An opening batch, `docs/spec/proof.md` §5.1: the statement positions
/// `[start, end)` and the one opening of every column claim of their shards,
/// made in the batch's own transcript (§5.2). A batch is opened as its
/// shards stand, any sequence of kinds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpeningBatch {
    /// `a`, the batch's first statement position.
    pub start: u32,
    /// `b`, one past its last.
    pub end: u32,
    pub opening: Opening,
}

/// The **runs of `K`** a statement of `n` positions is cut into
/// (`docs/spec/proof.md` §5.1): batch `j` the positions
/// `[jK, min((j + 1)K, n))`. The prover's partition; a function of `n` and
/// `K` alone. `k` is from 1 to [`MAX_BATCH_SHARDS`]; anything else is a
/// caller error and panics.
pub fn runs_of(n: u32, k: u32) -> Vec<[u32; 2]> {
    assert!(
        (1..=MAX_BATCH_SHARDS).contains(&k),
        "a batch size is from 1 to MAX_BATCH_SHARDS, not {k}"
    );
    (0..n.div_ceil(k))
        .map(|j| [j * k, ((j + 1) * k).min(n)])
        .collect()
}

/// A block's `openings` on the wire, `docs/spec/proof.md` §9: a count, then
/// per batch `start` and `end` as `u32`s and its `Opening` as a
/// length-prefixed byte string. What [`BlockProof::to_bytes`] writes, and the
/// prover's archive with it.
pub fn write_openings(w: &mut Writer, openings: &[OpeningBatch]) {
    w.count(openings.len());
    for batch in openings {
        w.u32(batch.start);
        w.u32(batch.end);
        let mut opening = Writer::new();
        write_opening(&mut opening, &batch.opening);
        w.bytes(&opening.bytes);
    }
}

/// [`write_openings`]' inverse, each opening's bytes read whole by its own
/// reader. It holds the batches to nothing: [`BlockProof::shape`] does.
pub fn read_openings(r: &mut Reader) -> Read<Vec<OpeningBatch>> {
    // A batch is two `u32`s and its opening's length at least.
    let n = r.count(4 + 4 + 4)?;
    (0..n)
        .map(|_| {
            let (start, end) = (r.u32()?, r.u32()?);
            // The opening is a byte string of its own: its reader must
            // consume all of it.
            let mut bytes = Reader::new(r.bytes()?);
            let opening = read_opening(&mut bytes)?;
            bytes.finish()?;
            Ok(OpeningBatch {
                start,
                end,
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
/// `verifier_core::statement_shards`', each from its proof alone. Its
/// serialization is `docs/spec/proof.md` §9's.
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
/// The prover cuts the batches, runs of its `K` ([`runs_of`]);
/// [`BlockProof::shape`] holds them to a partition of the positions, any
/// partition, and no shard proof depends on it.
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

    /// The cross-shard record set, in statement order, `docs/spec/proof.md`
    /// §1.3: each shard's from its proof alone, its window and its two root
    /// outputs, its first two (§4), a proof without them refused as
    /// `Malformed` rather than read past its end.
    ///
    /// Well-shaped by construction for a block [`BlockProof::from_bytes`]
    /// decoded or a prover assembled. A hand-built block whose statement
    /// and proofs disagree is a caller error and panics, as
    /// `statement_shards` does on an order that is not its config's.
    pub fn reconciliation(&self) -> Result<BlockReconciliation, VerifyError> {
        let shards = statement_shards(&self.config, &self.statement);
        assert!(
            shards.len() == self.shards.len(),
            "BlockProof::reconciliation: the statement and the proofs are different shard sets"
        );
        let records = shards
            .iter()
            .zip(&self.shards)
            .map(|(&(family, shard_index), proof)| {
                Ok(ShardRecord {
                    family,
                    shard_index,
                    ts_window: proof.ts_window,
                    roots: roots_of(proof)?,
                })
            })
            .collect::<Result<Vec<_>, VerifyError>>()?;
        Ok(BlockReconciliation { records })
    }

    /// The wire form, `docs/spec/proof.md` §9: the `VmConfig`
    /// encoding, the `PublicInputs` encoding, then each `ShardProof`
    /// encoding, each as a length-prefixed byte string; then each opening
    /// batch, `start` and `end` as `u32`s and its `Opening` as a
    /// length-prefixed byte string ([`write_openings`]).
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

    /// The structural rule every decoded block keeps, **shard-set
    /// exactness** (`docs/spec/proof.md` §1.3): one shard count per config
    /// family; the occurrence rule ([`check_order`]), the counts' total, summed
    /// in `u64` first, also the number of proofs; at most `2^32` rows
    /// ([`check_statement_rows`]); the proof at position `p` naming
    /// `(order[p], i_p)`; every proof with its two root outputs, so every
    /// record B4 and B5 read has them; and the opening batches a partition of
    /// the positions (§5.1). Checked at decode and again by `verify_block`,
    /// which takes blocks built in memory too ([`BlockProof::check`]).
    ///
    /// The partition: the batches run consecutively from position 0 to the
    /// last, each nonempty and of at most [`MAX_BATCH_SHARDS`] positions. So
    /// no position is skipped or opened twice, a batch indexes only shards the
    /// block has, and a block of no shard has no batch.
    pub fn shape(&self) -> Result<(), &'static str> {
        self.exactness().map_err(|e| match e {
            VerifyError::Statement(why) | VerifyError::Malformed(why) => why,
            _ => unreachable!("shard-set exactness refuses as Statement or Malformed"),
        })
    }

    /// [`BlockProof::shape`] with its classes: `Statement` for the
    /// statement's and the partition's rules, `Malformed` for a proof without
    /// its two root outputs.
    fn exactness(&self) -> Result<(), VerifyError> {
        let statement = VerifyError::Statement;
        let counts = &self.statement.shard_counts;
        if counts.len() != self.config.families.len() {
            return Err(statement(
                "the block has not one shard count per config family",
            ));
        }
        // Bounded before anything is built from the counts: they are data.
        check_order(&self.config, counts, &self.statement.order).map_err(statement)?;
        if self.statement.order.len() != self.shards.len() {
            return Err(statement(
                "the block has not one proof per statement position",
            ));
        }
        check_statement_rows(&self.config, counts).map_err(statement)?;
        let shards = statement_shards(&self.config, &self.statement);
        if shards
            .iter()
            .zip(&self.shards)
            .any(|(&(f, i), p)| (p.family, p.shard_index) != (f, i))
        {
            return Err(statement(
                "the block's proofs are not the statement's shards, in statement order",
            ));
        }
        let mut next: u64 = 0;
        for batch in &self.openings {
            if u64::from(batch.start) != next {
                return Err(statement(
                    "the opening batches are not consecutive from position 0",
                ));
            }
            if batch.end <= batch.start || batch.end - batch.start > MAX_BATCH_SHARDS {
                return Err(statement(
                    "an opening batch is empty or longer than MAX_BATCH_SHARDS",
                ));
            }
            next = u64::from(batch.end);
        }
        if next != self.shards.len() as u64 {
            return Err(statement(
                "the opening batches do not end at the last position",
            ));
        }
        for proof in &self.shards {
            roots_of(proof)?;
        }
        Ok(())
    }

    /// B3, `docs/spec/proof.md` §6: [`BlockProof::shape`]'s rules, as
    /// `Statement` or, for a proof short of its two roots, `Malformed`; then
    /// each proof's outputs at its family's circuit's count in `vk`, step 6's
    /// rule held here first, as `Malformed` — so B4 and B5 read every shard's
    /// two roots and nothing past a proof's end, whether the block was decoded
    /// or built in memory.
    pub fn check(&self, vk: &VerifyingKey) -> Result<(), VerifyError> {
        self.exactness()?;
        for proof in &self.shards {
            let circuit = vk.circuit(proof.family).ok_or(VerifyError::Statement(
                "the block's proofs are not the statement's shards, in statement order",
            ))?;
            if proof.outputs.len() != circuit.artifact.outputs.len() {
                return Err(VerifyError::Malformed(
                    "the outputs are not the circuit's output map",
                ));
            }
        }
        Ok(())
    }
}

/// A proof's two roots, `[read_root, write_root]`: its first two outputs
/// (`docs/spec/proof.md` §4), or `Malformed` for a proof short of them.
pub(crate) fn roots_of(proof: &ShardProof) -> Result<[Fp2; 2], VerifyError> {
    match (proof.outputs.get(READ_ROOT), proof.outputs.get(WRITE_ROOT)) {
        (Some(read), Some(write)) => Ok([*read, *write]),
        _ => Err(VerifyError::Malformed(
            "a shard proof has not its two root outputs",
        )),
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
/// cycle-owning family**, its shards taken in index order, the windows are
/// non-empty, ordered and pairwise disjoint — `ts_end` of shard `i` is at or
/// below `ts_start` of shard `i + 1`.
///
/// Per family, because cycle numbers are global and two families interleave:
/// `ADD_SUB_LUI_AUIPC` may own cycles 1 and 3 while `JUMP_BRANCH_SLT` owns 2,
/// so their windows overlap by construction and a block-wide disjointness
/// rule could never hold. A family that owns no cycles — a window family, whose
/// rows are words — is exempt: its window is not a slice of the execution
/// (`constants::family::CYCLE_OWNING`).
///
/// `records` is in statement order, which lists a family's shards in index
/// order but not together, other families' between them
/// (`docs/spec/proof.md` §1.2): so the rule follows each family's own
/// sequence, holding each shard to the last one of its family before it, not
/// to the statement's neighbours. Each record's window is already
/// `[start, end)` inside the clock: step 4 of `docs/spec/proof.md` §6 holds
/// every shard's to that.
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
    // Each cycle-owning family's last window so far, by family id: a record
    // is held to its family's previous one, wherever that stands.
    let mut last: [Option<u64>; family::COUNT as usize] = [None; family::COUNT as usize];
    for r in records.iter().filter(|r| owns_cycles(r)) {
        let end = &mut last[r.family as usize];
        if end.is_some_and(|end| end > r.ts_window[0]) {
            return Err("a family's shard time windows are not ordered and disjoint");
        }
        *end = Some(r.ts_window[1]);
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

    /// A family's shards need not be neighbours: execution order interleaves
    /// them, and each is held to its family's last one before it, wherever
    /// that stands.
    #[test]
    fn the_window_rule_follows_each_familys_own_sequence() {
        let interleaved = vec![
            record(family::ADD_SUB_LUI_AUIPC, 0, [4, 100]),
            record(family::JUMP_BRANCH_SLT, 0, [8, 180]),
            record(family::ADD_SUB_LUI_AUIPC, 1, [100, 200]),
            record(family::JUMP_BRANCH_SLT, 1, [180, 260]),
            record(family::ADD_SUB_LUI_AUIPC, 2, [200, 300]),
        ];
        assert_eq!(check_ts_windows(&interleaved), Ok(()));

        // An overlap across another family's record is still an overlap.
        let mut overlapping = interleaved.clone();
        overlapping[2].ts_window[0] = 99;
        assert_eq!(
            check_ts_windows(&overlapping),
            Err("a family's shard time windows are not ordered and disjoint")
        );
        let mut late = interleaved.clone();
        late[4].ts_window[0] = 150;
        assert_eq!(
            check_ts_windows(&late),
            Err("a family's shard time windows are not ordered and disjoint")
        );
    }

    /// The runs of `K`: batch `j` is `[jK, min((j + 1)K, n))`, the last one
    /// short, at `n` one less than, equal to and one more than `K`.
    #[test]
    fn the_runs_of_k_cut_n_positions() {
        assert_eq!(runs_of(0, 4), Vec::<[u32; 2]>::new());
        assert_eq!(runs_of(3, 4), vec![[0, 3]]);
        assert_eq!(runs_of(4, 4), vec![[0, 4]]);
        assert_eq!(runs_of(5, 4), vec![[0, 4], [4, 5]]);
        assert_eq!(runs_of(9, 4), vec![[0, 4], [4, 8], [8, 9]]);
        assert_eq!(runs_of(3, 1), vec![[0, 1], [1, 2], [2, 3]]);
        assert_eq!(runs_of(300, MAX_BATCH_SHARDS), vec![[0, 256], [256, 300]]);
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
