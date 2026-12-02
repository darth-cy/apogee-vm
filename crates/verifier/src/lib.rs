//! Shard and block verification: `verifier_core`'s checks, each opening
//! batch's opening and its setup claim among them. `docs/spec/proof.md` §6
//! specifies it. And the final proof's verification, [`verify_final`]: the
//! top of a tree of recursion nodes, its claims and its setup claim
//! (`docs/spec/proof.md` §10.4).
//!
//! This crate is the core's thin `std` wrapper and holds nothing else of the
//! protocol. The `verifier` binary is the CLI, which accepts a final proof and
//! nothing else (`docs/tools.md` §6).
//!
//! [`proof_archive`] is the one other thing here: the four files a proved
//! block leaves on disk, and the four a final proof does, which are exactly
//! what `verifier final <admitted> <dir> <stem>` reads back, beside the
//! admitted list's file. It sits in this crate rather than in the host SDK
//! because the **reader** is here — one definition of the format, beside the
//! thing that consumes it — and `host::proof_archive` is a re-export of it.

pub mod proof_archive;

use verifier_core::{
    blocks_chain, check_setup_claim, check_ts_windows, derive_global_phase, verify_global_memory,
    verify_opening_batch, verify_shard_local,
};

pub use verifier_core::{
    BlockClaim, BlockProof, BlockReconciliation, NodeInput, NodeJournal, Opening, OpeningBatch,
    ProgramIdentity, PublicInputs, SetupClaim, ShardProof, ShardRecord, VerifyError, VerifyingKey,
};

/// Verify one shard's proof against its statement, with `opening`, the
/// opening of the batch of that shard alone, `[p, p + 1)` for its statement
/// position `p` (`docs/spec/proof.md` §5.1): **the one single-shard
/// verification path**, which the tamper harness calls for a shard. `vk` is a
/// key [`load_verifying_key`] loaded, or one the prover built and checked; its
/// identity is compared with a registered one by the caller. `layer` is the
/// proof's, as [`verify_block`] takes it.
///
/// A statement is proven when every one of its shards' proofs verifies against
/// one `public`, every claim they leave is opened, the setup claim each
/// opening leaves holds over the key's setup, **and** the statement's memory
/// argument reconciles over the roots all of them establish. This runs all
/// four for its one shard, the setup claim last (step 12), and answers with
/// that claim; over a whole shard set, that is [`verify_block`], which opens
/// the claims a batch at a time, runs the memory argument once and checks
/// every batch's setup claim after the last batch has opened.
pub fn verify_shard(
    vk: &VerifyingKey,
    proof: &ShardProof,
    opening: &Opening,
    public: &PublicInputs,
    layer: u32,
) -> Result<SetupClaim, VerifyError> {
    verifier_core::reduce_shard(vk, proof, opening, public, layer)
}

/// Verify a whole block: **the one block verification path**, and the same
/// per-shard path [`verify_shard`] runs, its openings a batch at a time.
/// `docs/spec/proof.md` §6 specifies it.
///
/// `layer` is the proof's, and the caller's to give: no proof form carries it
/// (`docs/spec/proof.md` §2). 0 for an app's block; for a recursion node's
/// proof, the layer its journal names. One above 256 is refused as
/// `Statement`, and a block proved at another layer is refused further on,
/// every challenge moved from G1 — as `MemoryArgument` at check 5 if nothing
/// else fails first. The checks are, in order:
///
/// 1. the block's descriptor is the key's and its statement is `public`;
/// 2. the statement's own checks — first that its exit status is 0, the only
///    one with a proof (`VerifyError::NonzeroExit`), then that `layer` is at
///    most 256 — and the global transcript at `layer`, once
///    (`derive_global_phase`);
/// 3. **shard-set exactness**: the proofs are the statement's shards, each
///    once, no gap and no extra, in statement order; and the opening batches
///    partition them, consecutive from the first shard to the last, each of
///    1 to `MAX_BATCH_SHARDS` shards (`BlockProof::shape`); and a batch
///    opened under a batch shape is embedded in it: at most
///    `MAX_BATCH_SHARDS` positions, one mask bit set a shard, and each marked
///    position's kind its shard's (`BlockProof::check_shapes`,
///    `docs/spec/proof.md` §5.3);
/// 4. the time windows: ordered and disjoint within each cycle-owning family
///    (`check_ts_windows`);
/// 5. the memory argument's statement half **once** — the boundary, and the
///    read/write root product across every shard of every family
///    (`verify_global_memory`, step 10b). It reads the statement and no
///    proof, so it is one check for the block, not one per shard;
/// 6. batch by batch, in order: each of the batch's shards through
///    `verify_shard_local`, in statement order — its circuit, its channels'
///    roots (step 9), its own roots held to the statement's entry for it
///    (step 10a), which is what puts it in check 5's product — and then the
///    batch's opening of every claim they leave, and under a shape of its
///    padding shards' (`verify_opening_batch`, step 11), its setup claim
///    kept, unchecked. The first batch that fails
///    is refused, at its first failing shard or, those passing, at its
///    opening;
/// 7. once every batch has opened, every batch's setup claim, in batch order,
///    held to the key's setup (`check_setup_claim`, step 12): `Opening`, "the
///    setup claim does not hold". Until it holds, a batch's opening proves
///    nothing, its folds' setup parts being the prover's to choose; so a block
///    whose openings pass and one of whose claims is false is refused here,
///    never accepted.
///
/// Accepted, the answer is the batches' setup claims in batch order, each one
/// check 7 has held.
///
/// A family in the config with zero shards this execution is valid and has no
/// record; omitting a shard whose cycles ran is caught by check 5, because its
/// writes and reads are missing from one side of the global multiset.
///
/// Checks 1 to 5 read no proof, so a statement that cannot reconcile is
/// refused before any shard is verified.
pub fn verify_block(
    vk: &VerifyingKey,
    proof: &BlockProof,
    public: &PublicInputs,
    layer: u32,
) -> Result<Vec<SetupClaim>, VerifyError> {
    let statement = VerifyError::Statement;
    // 1. The descriptor and the statement the block binds are the ones the
    //    verifier holds. Both are absorbed before any challenge (§2, G2–G7),
    //    so a block cannot claim one occupancy and bind another.
    if proof.config != vk.config {
        return Err(statement("the block's VmConfig is not the key's"));
    }
    if proof.statement != *public {
        return Err(statement("the block's statement is not the one given"));
    }
    // 2. The statement and the layer, and the global transcript at that layer
    //    once for every shard.
    let global = derive_global_phase(vk, public, layer)?;
    // 3. Shard-set exactness, the batches' partition, and each batch's shape:
    //    its size and mask, then its marked kinds its shards', by the key's
    //    circuits (`docs/spec/proof.md` §5.3).
    proof.shape().map_err(statement)?;
    proof.check_shapes(vk).map_err(statement)?;
    // 4. The time windows.
    check_ts_windows(&proof.reconciliation().records).map_err(statement)?;
    // 5. The memory argument's statement half, once for the whole block. Its
    //    operands are the statement's and the key's alone, so per shard it
    //    would be the same answer recomputed `shards.len()` times.
    verify_global_memory(vk, &global, public)?;
    // 6. Every batch: its shards by the one per-shard path, in order, then
    //    its opening, whose setup claim is kept. Check 3 has held every range
    //    to the shards.
    let mut setup_claims = Vec::with_capacity(proof.openings.len());
    for batch in &proof.openings {
        let shards = &proof.shards[batch.start as usize..batch.end as usize];
        let claims = shards
            .iter()
            .map(|shard| verify_shard_local(vk, &global, shard, public))
            .collect::<Result<Vec<_>, _>>()?;
        setup_claims.push(verify_opening_batch(
            vk, &global, public, shards, &claims, batch,
        )?);
    }
    // 7. Every batch's setup claim, in batch order, once every batch has
    //    opened: step 12, the last thing acceptance waits on.
    for claim in &setup_claims {
        check_setup_claim(vk, claim)?;
    }
    Ok(setup_claims)
}

/// Verify a **final proof** (`docs/spec/proof.md` §10.4): the block of the
/// top node of a recursion tree, `block` under `vk` with statement `public`,
/// and `claims`, the block claims its journal lists. `admitted` is the
/// verifier's list of admitted identities, from a channel the prover does not
/// control, as a block's identity is (`docs/spec/proof.md` §1). The final
/// verifier accepts the whole final proof or nothing: no part of it, and no
/// proof below its top, is an answer.
///
/// It refuses, in order, with the first that fails:
///
/// - **F1**, `Statement`: `vk.identity` is one of `admitted`;
/// - **F2**, `Statement`: `public.input` decodes as a [`NodeInput`] whose
///   list is `admitted`, the same identities in the same order, and
///   `public.output` as a [`NodeJournal`] of that input's `fam` and `layer`;
/// - **F3**, as [`verify_block`]: the block at the journal's layer, whose B7
///   holds the top proof's own setup claims;
/// - **F4**, `Statement`: the journal lists no open segment;
/// - **F5**, `Opening`: the journal's setup claim, the one every opening
///   below the top merged into (`docs/spec/recursion.md` §4.5), holds over
///   the key's setup prefix ([`verifier_core::check_setup_claim`]). Without it
///   no proof below the top is sound;
/// - **F6**, `Statement`: `claims` are the journal's `nblocks` and its
///   `blocks` chain.
///
/// Accepted, the answer is `claims`: each `(identity, io)` the program of
/// `identity` run on the public input and output whose `io_digest` is `io`,
/// exited 0. `vk` is a key [`load_verifying_key`] loaded; nothing the other
/// arguments carry makes this panic.
pub fn verify_final(
    admitted: &[ProgramIdentity],
    vk: &VerifyingKey,
    block: &BlockProof,
    public: &PublicInputs,
    claims: &[BlockClaim],
) -> Result<Vec<BlockClaim>, VerifyError> {
    let statement = VerifyError::Statement;
    // F1. The top proof is of an admitted program.
    if !admitted.contains(&vk.identity) {
        return Err(statement("the key's identity is not an admitted one"));
    }
    // F2. Its public input admits exactly the verifier's list, and its
    //     journal is the journal of that input.
    let input = NodeInput::from_bytes(&public.input).map_err(statement)?;
    if input.admitted != admitted {
        return Err(statement(
            "the node's admitted identities are not the verifier's",
        ));
    }
    let journal = NodeJournal::from_bytes(&public.output).map_err(statement)?;
    if journal.fam != input.fam() {
        return Err(statement("the journal's fam is not its public input's"));
    }
    if journal.layer != input.layer {
        return Err(statement("the journal's layer is not its public input's"));
    }
    // F3. The top proof, at the layer it names.
    verify_block(vk, block, public, journal.layer)?;
    // F4–F6. What the journal says.
    final_journal(vk, &journal, claims)?;
    Ok(claims.to_vec())
}

/// [`verify_final`]'s F4 to F6, on a journal F3's block has proved: no open
/// segment, the setup claim held over the key's setup, and `claims` its
/// count and chain.
fn final_journal(
    vk: &VerifyingKey,
    journal: &NodeJournal,
    claims: &[BlockClaim],
) -> Result<(), VerifyError> {
    let statement = VerifyError::Statement;
    // F4. Every segment below the top has closed.
    if journal.nsegs != 0 {
        return Err(statement("the journal lists an open segment"));
    }
    // F5. The merged setup claim, the one check of every opening below.
    check_setup_claim(vk, &journal.setup)?;
    // F6. The claims are the journal's, in order.
    if claims.len() as u64 != u64::from(journal.nblocks) {
        return Err(statement("the claims are not as many as the journal's"));
    }
    if blocks_chain(claims) != journal.blocks {
        return Err(statement("the claims are not the journal's chain"));
    }
    Ok(())
}

/// Load a verifying key: `VerifyingKey::from_bytes`, whose load rules are
/// `docs/spec/proof.md` §7.2. Run once per key.
pub fn load_verifying_key(bytes: &[u8]) -> Result<VerifyingKey, String> {
    VerifyingKey::from_bytes(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A commitment of group `g` — 0, 1, 2 for `M`, `W`, `S` — of family
    /// `f`'s columns' shape at `2^vars` rows, every lane zero.
    pub(crate) fn zeros(f: u32, vars: u32, g: usize) -> verifier_core::Commitment {
        let circuit = constraints::family_circuit(f, vars).unwrap();
        let columns = verifier_core::committed_groups(&circuit.artifact)[g];
        let (slices, len) =
            verifier_core::opening_shape(&circuit.artifact).commitment_shape(columns);
        verifier_core::Commitment(vec![vec![field::Fp::ZERO; len]; slices])
    }

    /// The memory commitments of `statement`'s three shards — the window-0
    /// one and the two public windows' — in statement order.
    pub(crate) fn memory_zeros() -> Vec<verifier_core::Commitment> {
        use constants::family;
        let public = family::PUBLIC_WINDOW_HEIGHT.trailing_zeros();
        vec![
            zeros(family::INIT_TEARDOWN, 16, 0),
            zeros(family::PUBLIC_INPUT, public, 0),
            zeros(family::PUBLIC_OUTPUT, public, 0),
        ]
    }

    /// A key over the registry's circuits: `JUMP_BRANCH_SLT` at `2^20` and the
    /// two RAM window families at `2^16`, its setup commitments of their shape
    /// and its setup empty — no shard here reaches an opening.
    pub(crate) fn key() -> VerifyingKey {
        use constants::family;
        use verifier_core::{identity_digest, Setup, VmConfig};

        let config = VmConfig {
            families: vec![
                (family::JUMP_BRANCH_SLT, 1 << 20),
                (family::INIT_TEARDOWN, 1 << 16),
                (family::ZERO_WINDOWS, 1 << 16),
                // The public pair and advice, in every `VmConfig`
                // (`docs/spec/public-values.md` §4).
                (family::PUBLIC_INPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::PUBLIC_OUTPUT, family::PUBLIC_WINDOW_HEIGHT),
                (family::ADVICE_WINDOWS, 1 << 16),
            ],
            bytecode_size_words: 1 << 20,
        };
        let setup_commitments: Vec<_> = config
            .families
            .iter()
            .map(|(f, h)| zeros(*f, h.trailing_zeros(), 2))
            .collect();
        let circuits: Vec<_> = config
            .families
            .iter()
            .map(|(f, h)| constraints::family_circuit(*f, h.trailing_zeros()).unwrap())
            .collect();
        VerifyingKey {
            code_version: family::CODE_VERSION,
            entry_pc: 0x1_0000,
            identity: identity_digest(
                family::CODE_VERSION,
                &config,
                0x1_0000,
                &setup_commitments,
                &circuits,
            ),
            config: config.clone(),
            setup_commitments,
            circuits,
            pcs: Setup::default(),
        }
    }

    /// The batches `ranges`, each with an empty opening.
    pub(crate) fn batches(ranges: &[[u32; 2]]) -> Vec<OpeningBatch> {
        ranges
            .iter()
            .map(|&[start, end]| OpeningBatch {
                start,
                end,
                shape: None,
                opening: Opening::default(),
            })
            .collect()
    }

    /// A statement of [`key`]'s shape and a block of shell proofs for it: one
    /// `INIT_TEARDOWN` shard whose proof is a shell — a digest of zero, no
    /// outputs — and the two public windows', in one-shard batches, and a
    /// boundary timestamp out of the clock, which is step 10b's first check.
    /// Its exit status is 0.
    fn shell_block(vk: &VerifyingKey) -> (PublicInputs, BlockProof) {
        use constants::family;
        use verifier_core::{BoundaryFinals, GkrProof};

        let mut boundary = BoundaryFinals {
            reg_ts: [0; 32],
            pc_ts: 0,
            reg_values: [0; 31],
        };
        // Out of the clock, which is step 10b's first check.
        boundary.reg_ts[7] = 1 << 38;
        let statement = PublicInputs {
            input: vec![],
            output: vec![],
            exit_status: 0,
            // Positional over the config: no jump shard, the one window-0
            // shard the window rules require, no zero window, one shard for
            // each public value family and no advice window.
            shard_counts: vec![0, 1, 0, 1, 1, 0],
            windows: vec![],
            boundary,
            memory_commitments: memory_zeros(),
            memory_roots: vec![[field::Fp2::ONE, field::Fp2::ONE]; 3],
        };
        let shell = ShardProof {
            family: family::INIT_TEARDOWN,
            shard_index: 0,
            ts_window: [0, 0],
            global_digest: field::Fp2::ZERO,
            witness_commitment: verifier_core::Commitment(vec![]),
            outputs: vec![],
            gkr: GkrProof { layers: vec![] },
        };
        let public_shell = |f: u32| ShardProof {
            family: f,
            ..shell.clone()
        };
        let block = BlockProof {
            config: vk.config.clone(),
            statement: statement.clone(),
            shards: vec![
                shell.clone(),
                public_shell(family::PUBLIC_INPUT),
                public_shell(family::PUBLIC_OUTPUT),
            ],
            openings: batches(&[[0, 1], [1, 2], [2, 3]]),
        };
        (statement, block)
    }

    /// [`shell_block`] with `jumps` `JUMP_BRANCH_SLT` shards beside its three,
    /// in statement order after the init window's — `jumps + 3` shards, which
    /// derive the global phase and keep the window rule — cut into `ranges`.
    fn wide_shell_block(
        vk: &VerifyingKey,
        jumps: u32,
        ranges: &[[u32; 2]],
    ) -> (PublicInputs, BlockProof) {
        use constants::family;
        let (mut statement, mut block) = shell_block(vk);
        statement.shard_counts[0] = jumps;
        let memory = memory_zeros();
        statement.memory_commitments = [memory[0].clone()]
            .into_iter()
            .chain((0..jumps).map(|_| zeros(family::JUMP_BRANCH_SLT, 20, 0)))
            .chain(memory[1..].iter().cloned())
            .collect();
        statement.memory_roots = vec![[field::Fp2::ONE, field::Fp2::ONE]; jumps as usize + 3];
        let shell = block.shards[0].clone();
        let jump = |i: u32| ShardProof {
            family: family::JUMP_BRANCH_SLT,
            shard_index: i,
            ts_window: [8 * i as u64 + 4, 8 * i as u64 + 8],
            ..shell.clone()
        };
        let tail = block.shards.split_off(1);
        block.shards.extend((0..jumps).map(jump));
        block.shards.extend(tail);
        block.statement = statement.clone();
        block.openings = batches(ranges);
        (statement, block)
    }

    /// **`verify_block` runs the memory argument's statement half itself, at
    /// check 5, and not inside its per-shard loop** (`docs/spec/proof.md`
    /// §6). [`shell_block`]'s first shard is a shell, so the loop
    /// would refuse it as `Statement` the moment it read it, as the second
    /// assertion shows. The answer is `MemoryArgument` instead, which is only
    /// possible if check 5 ran first and read the statement alone.
    #[test]
    fn the_block_checks_the_statement_s_memory_argument_before_any_shard() {
        let vk = key();
        let (statement, block) = shell_block(&vk);
        assert_eq!(
            verify_block(&vk, &block, &statement, 0),
            Err(VerifyError::MemoryArgument(
                "a boundary timestamp is not below 2^38"
            )),
            "check 5 reads the statement and runs before the shards"
        );
        assert_eq!(
            verify_shard(
                &vk,
                &block.shards[0],
                &block.openings[0].opening,
                &statement,
                0
            ),
            Err(VerifyError::Statement(
                "the proof was made for another statement"
            )),
            "the loop would have answered this, so the block's answer is check 5's"
        );
    }

    /// **Check 3 holds the opening batches to a partition of the shards**
    /// (`docs/spec/proof.md` §5.1, B3): a batch past the first shard, a gap,
    /// an overlap, batches out of order, an empty batch, `b` below `a`, a
    /// last `b` short of or past the last shard, no batch at all, and
    /// `MAX_BATCH_SHARDS + 1` shards in one batch are each `Statement`, by
    /// name. Every partition passes check 3 and the window rule and is
    /// refused at check 5 instead, as [`shell_block`] is: `MAX_BATCH_SHARDS +
    /// 1` shards as the ceiling and 1 among them.
    #[test]
    fn the_block_refuses_batches_that_do_not_partition_its_shards() {
        let vk = key();
        let consecutive = "the opening batches are not consecutive from shard 0";
        let bounded = "an opening batch is empty or longer than MAX_BATCH_SHARDS";
        let covering = "the opening batches do not end at the last shard";
        const MAX: u32 = verifier_core::MAX_BATCH_SHARDS;
        let three = |ranges: &[[u32; 2]]| {
            let (statement, mut block) = shell_block(&vk);
            block.openings = batches(ranges);
            (statement, block)
        };
        let cases = [
            (three(&[[1, 3]]), consecutive),
            (three(&[[0, 1], [2, 3]]), consecutive),
            (three(&[[0, 2], [1, 3]]), consecutive),
            (three(&[[1, 3], [0, 1]]), consecutive),
            (three(&[[0, 0], [0, 3]]), bounded),
            (three(&[[0, 2], [2, 1]]), bounded),
            (three(&[[0, 2]]), covering),
            (three(&[[0, 4]]), covering),
            (three(&[]), covering),
            (wide_shell_block(&vk, MAX - 2, &[[0, MAX + 1]]), bounded),
        ];
        for ((statement, block), want) in cases {
            assert_eq!(
                verify_block(&vk, &block, &statement, 0),
                Err(VerifyError::Statement(want)),
                "{:?}",
                block.openings
            );
        }

        let late = Err(VerifyError::MemoryArgument(
            "a boundary timestamp is not below 2^38",
        ));
        let admitted = [
            three(&[[0, 3]]),
            three(&[[0, 1], [1, 3]]),
            three(&[[0, 1], [1, 2], [2, 3]]),
            wide_shell_block(&vk, MAX - 3, &[[0, MAX]]),
            wide_shell_block(&vk, MAX - 2, &[[0, MAX], [MAX, MAX + 1]]),
        ];
        for (statement, block) in admitted {
            assert_eq!(block.shape(), Ok(()));
            assert_eq!(
                verify_block(&vk, &block, &statement, 0),
                late,
                "{:?}",
                block.openings
            );
        }
    }

    /// **A nonzero exit status is refused before any other check**: step 0,
    /// the first of check 2 (`docs/spec/proof.md` §6). The block above, which
    /// check 5 refuses, made the statement of a run that exited `status` — the
    /// status and `x10`'s final value both `status`, so nothing else about it
    /// changes — answers `NonzeroExit`, by `verify_block` and by `verify_shard`
    /// alike: neither reaches the binding checks that would refuse it later.
    /// A panic's 101, the SDK's 70 and 71, a chosen 42, `exit(-1)`.
    /// **B3 refuses a batch shape that does not embed its batch**
    /// (`docs/spec/proof.md` §5.3): a mask without one bit set a shard, a mask
    /// of another length than the shape, a marked kind that is not its
    /// shard's, and more than `MAX_BATCH_SHARDS` positions are each
    /// `Statement`, by name, before any proof is read; all but the kind
    /// already at decode, by name — a mask of another length as one without
    /// a bit set a shard, the wire having one mask byte a position (§9). A
    /// shape that embeds its batch, every position marked or a padding
    /// position among them, passes B3 and is refused at check 5, as
    /// [`shell_block`] is, and its block reads back from its bytes.
    ///
    /// Each block is decoded with its boundary in the clock: the decoder
    /// refuses [`shell_block`]'s timestamp at `2^38` in the statement, before
    /// any batch is read (`docs/spec/memory.md` §4.1).
    #[test]
    fn the_block_refuses_a_shape_that_does_not_embed_its_batch() {
        use constants::family;
        use verifier_core::{BatchShape, Kind};
        let vk = key();
        let kind = |f| Kind::of_family(&vk, f).expect("a key family");
        let (it, pi, po) = (
            kind(family::INIT_TEARDOWN),
            kind(family::PUBLIC_INPUT),
            kind(family::PUBLIC_OUTPUT),
        );
        assert_ne!(it, pi, "two heights");
        let shaped = |kinds: Vec<Kind>, mask: Vec<bool>| {
            let (statement, mut block) = shell_block(&vk);
            block.openings = batches(&[[0, 3]]);
            block.openings[0].shape = Some(BatchShape { kinds, mask });
            (statement, block)
        };
        let mut wide = vec![it; verifier_core::MAX_BATCH_SHARDS as usize + 1];
        wide[1] = pi;
        wide[2] = po;
        let mut wide_mask = vec![false; wide.len()];
        wide_mask[..3].fill(true);
        // The block's bytes with its boundary in the clock, decoded.
        let decode = |block: &BlockProof| {
            let mut in_clock = block.clone();
            in_clock.statement.boundary.reg_ts[7] = 0;
            (BlockProof::from_bytes(&in_clock.to_bytes()), in_clock)
        };
        let mask = "a batch shape's mask has not one bit set a shard of its batch";
        let positions = "a batch shape has more than MAX_BATCH_SHARDS positions";
        let cases = [
            (
                shaped(vec![it, pi, po], vec![true, true, false]),
                mask,
                Some(mask),
            ),
            (
                shaped(vec![it, pi], vec![true, true, true]),
                "a batch shape has not one mask bit a position",
                Some(mask),
            ),
            (shaped(wide, wide_mask), positions, Some(positions)),
            (
                shaped(vec![it, it, po], vec![true; 3]),
                "a batch shape's marked kind is not its shard's",
                None,
            ),
        ];
        for ((statement, block), want, at_decode) in cases {
            assert_eq!(
                verify_block(&vk, &block, &statement, 0),
                Err(VerifyError::Statement(want)),
                "{:?}",
                block.openings[0].shape
            );
            let (decoded, in_clock) = decode(&block);
            match at_decode {
                Some(refusal) => assert_eq!(decoded, Err(refusal), "{want}"),
                None => assert_eq!(decoded, Ok(in_clock), "{want}"),
            }
        }

        let late = Err(VerifyError::MemoryArgument(
            "a boundary timestamp is not below 2^38",
        ));
        let admitted = [
            shaped(vec![it, pi, po], vec![true; 3]),
            shaped(vec![it, it, pi, po], vec![true, false, true, true]),
            shaped(vec![it, pi, po, po], vec![true, true, true, false]),
        ];
        for (statement, block) in admitted {
            assert_eq!(verify_block(&vk, &block, &statement, 0), late);
            let (decoded, in_clock) = decode(&block);
            assert_eq!(decoded, Ok(in_clock));
        }
    }

    #[test]
    fn a_nonzero_exit_status_is_refused_before_any_other_check() {
        let vk = key();
        for status in [42, 101, 70, 71, 1, u32::MAX] {
            let (mut statement, mut block) = shell_block(&vk);
            statement.exit_status = status;
            statement.boundary.reg_values[9] = status.into();
            block.statement = statement.clone();
            let refused = VerifyError::NonzeroExit { status };
            assert_eq!(
                verify_block(&vk, &block, &statement, 0),
                Err(refused),
                "{status}"
            );
            assert_eq!(
                verify_shard(&vk, &block.shards[0], &Opening::default(), &statement, 0),
                Err(refused),
                "{status}"
            );
        }
    }

    /// **Both entry points refuse a layer above 256**, at step 1, the second
    /// of check 2 (`docs/spec/proof.md` §2, §6): no proof is made at one. The
    /// block above, which check 5 refuses at every layer up to 256 — the
    /// wrap's included — answers `Statement` at 257 and above, before check 5
    /// reads the statement's boundary, and so does `verify_shard`, before its
    /// step 5 names the seed. Made the statement of a failed run, the block
    /// answers `NonzeroExit` at any layer: step 0 comes first.
    #[test]
    fn every_entry_point_refuses_a_layer_above_256() {
        let vk = key();
        let (statement, block) = shell_block(&vk);
        let late = Err(VerifyError::MemoryArgument(
            "a boundary timestamp is not below 2^38",
        ));
        for layer in [0, 1, 255, constants::MAX_LAYER] {
            assert_eq!(
                verify_block(&vk, &block, &statement, layer),
                late,
                "{layer}"
            );
        }
        let above = VerifyError::Statement("the layer is above 256");
        let opening = &block.openings[0].opening;
        for layer in [constants::MAX_LAYER + 1, 1 << 20, u32::MAX] {
            assert_eq!(
                verify_block(&vk, &block, &statement, layer),
                Err(above),
                "{layer}"
            );
            assert_eq!(
                verify_shard(&vk, &block.shards[0], opening, &statement, layer),
                Err(above),
                "{layer}"
            );
        }
        let (mut failed, mut block) = shell_block(&vk);
        failed.exit_status = 101;
        failed.boundary.reg_values[9] = 101;
        block.statement = failed.clone();
        let refused = VerifyError::NonzeroExit { status: 101 };
        assert_eq!(verify_block(&vk, &block, &failed, u32::MAX), Err(refused));
        assert_eq!(
            verify_shard(
                &vk,
                &block.shards[0],
                &Opening::default(),
                &failed,
                u32::MAX
            ),
            Err(refused)
        );
    }

    // -----------------------------------------------------------------------
    // The final proof (`docs/spec/proof.md` §10.4)
    // -----------------------------------------------------------------------

    /// Eight distinct nonzero lanes, apart for every seed.
    fn identity(seed: u64) -> ProgramIdentity {
        ProgramIdentity(core::array::from_fn(|i| {
            field::Fp::from_u64(100 * seed + i as u64 + 1)
        }))
    }

    /// Three block claims, apart.
    fn claims() -> Vec<BlockClaim> {
        (1..=3)
            .map(|i| BlockClaim {
                identity: identity(10 + i),
                io: identity(20 + i).0,
            })
            .collect()
    }

    /// The cube's vertex at index `i`: variable `j` is bit `j` of `i`.
    fn vertex(i: usize) -> [field::Fp2; verifier_core::SETUP_VARS] {
        core::array::from_fn(|j| {
            if (i >> j) & 1 == 1 {
                field::Fp2::ONE
            } else {
                field::Fp2::ZERO
            }
        })
    }

    /// A top node's journal at layer 2 for `input`: no open segment, the
    /// [`claims`] and `setup` as its setup claim.
    fn journal(input: &NodeInput, setup: SetupClaim) -> NodeJournal {
        NodeJournal {
            fam: input.fam(),
            layer: input.layer,
            setup,
            nblocks: 3,
            blocks: verifier_core::blocks_chain(&claims()),
            nsegs: 0,
            segs: verifier_core::ZERO_DIGEST,
        }
    }

    /// [`shell_block`] made a top node's: its public input `input`'s bytes
    /// and its output `journal`'s. It passes B1 to B4 at any layer and is
    /// refused at B5, its boundary out of the clock.
    fn final_block(
        vk: &VerifyingKey,
        input: &NodeInput,
        journal: &NodeJournal,
    ) -> (PublicInputs, BlockProof) {
        let (mut statement, mut block) = shell_block(vk);
        statement.input = input.to_bytes();
        statement.output = journal.to_bytes();
        block.statement = statement.clone();
        (statement, block)
    }

    /// **`verify_final` refuses F1, F2 and F3 in order, before the journal's
    /// claims are read** (`docs/spec/proof.md` §10.4). A top node's statement
    /// around a shell block, admitting [`key`]'s identity at layer 2, is
    /// refused at F3 with `verify_block`'s answer at the journal's layer, B5's;
    /// and before it, at F1, by a verifier admitting another program or none,
    /// and at F2 by one admitting a list that is not the node's — longer,
    /// shorter, in another order — by a public input or output that does not
    /// decode, and by a journal of another `fam` or layer. A block whose
    /// statement is not the one given is F3's, at B1.
    #[test]
    fn verify_final_refuses_f1_to_f3_in_order() {
        let vk = key();
        let statement = VerifyError::Statement;
        let empty = SetupClaim {
            rho: vertex(0),
            s: field::Fp2::ZERO,
        };
        let input = NodeInput {
            layer: 2,
            admitted: vec![vk.identity],
        };
        let honest = journal(&input, empty);
        let (public, block) = final_block(&vk, &input, &honest);
        let at_b5 = Err(VerifyError::MemoryArgument(
            "a boundary timestamp is not below 2^38",
        ));
        let admitted = [vk.identity];
        assert_eq!(
            verify_final(&admitted, &vk, &block, &public, &claims()),
            at_b5,
            "F3: verify_block's answer"
        );
        let mut elsewhere = block.clone();
        elsewhere.statement.boundary.reg_ts[7] = 0;
        assert_eq!(
            verify_final(&admitted, &vk, &elsewhere, &public, &claims()),
            Err(statement("the block's statement is not the one given")),
            "F3 at B1"
        );

        let f1 = Err(statement("the key's identity is not an admitted one"));
        for list in [vec![], vec![identity(1)], vec![identity(1), identity(2)]] {
            assert_eq!(
                verify_final(&list, &vk, &block, &public, &claims()),
                f1,
                "{} admitted",
                list.len()
            );
        }

        let f2_list = Err(statement(
            "the node's admitted identities are not the verifier's",
        ));
        let pair = NodeInput {
            layer: 2,
            admitted: vec![vk.identity, identity(1)],
        };
        let (paired, paired_block) = final_block(&vk, &pair, &journal(&pair, empty));
        for (list, p, b) in [
            (vec![vk.identity, identity(1)], &public, &block),
            (vec![identity(1), vk.identity], &public, &block),
            (vec![vk.identity], &paired, &paired_block),
            (vec![identity(1), vk.identity], &paired, &paired_block),
        ] {
            assert_eq!(
                verify_final(&list, &vk, b, p, &claims()),
                f2_list,
                "{} admitted",
                list.len()
            );
        }
        assert_eq!(
            verify_final(
                &[vk.identity, identity(1)],
                &vk,
                &paired_block,
                &paired,
                &claims()
            ),
            at_b5,
            "the node's own list, in its order"
        );

        let journal_bytes = honest.to_bytes();
        let mut short = input.to_bytes();
        short.pop();
        // The input's count is its last word, behind its 16 identities, and
        // the journal's layer its first (`docs/spec/proof.md` §10.5).
        let count_at = constants::recursion::NODE_INPUT_BYTES - 4;
        let mut count_0 = input.to_bytes();
        assert_eq!(count_0[count_at..], 1u32.to_le_bytes(), "the count");
        count_0[count_at..].copy_from_slice(&0u32.to_le_bytes());
        let mut long = journal_bytes.clone();
        long.push(0);
        let mut layer_0 = journal_bytes.clone();
        assert_eq!(layer_0[..4], 2u32.to_le_bytes(), "the layer");
        layer_0[..4].copy_from_slice(&0u32.to_le_bytes());
        let other_fam = NodeJournal {
            fam: identity(5).0,
            ..honest.clone()
        };
        let other_layer = NodeJournal {
            layer: 3,
            ..honest.clone()
        };
        let cases: [(&str, Vec<u8>, Vec<u8>, VerifyError); 6] = [
            (
                "an input a byte short",
                short,
                journal_bytes.clone(),
                statement("truncated"),
            ),
            (
                "an input of count 0",
                count_0,
                journal_bytes.clone(),
                statement("a node's count is not from 1 to 16"),
            ),
            (
                "an output a byte long",
                input.to_bytes(),
                long,
                statement("bytes follow the value"),
            ),
            (
                "a journal at layer 0",
                input.to_bytes(),
                layer_0,
                statement("a node's layer is not from 1 to 255"),
            ),
            (
                "a journal of another fam",
                input.to_bytes(),
                other_fam.to_bytes(),
                statement("the journal's fam is not its public input's"),
            ),
            (
                "a journal of another layer",
                input.to_bytes(),
                other_layer.to_bytes(),
                statement("the journal's layer is not its public input's"),
            ),
        ];
        for (name, input_bytes, output_bytes, want) in cases {
            let mut p = public.clone();
            p.input = input_bytes;
            p.output = output_bytes;
            let mut b = block.clone();
            b.statement = p.clone();
            assert_eq!(
                verify_final(&admitted, &vk, &b, &p, &claims()),
                Err(want),
                "{name}"
            );
        }
    }

    /// **F4 to F6 read the journal F3 proved** (`docs/spec/proof.md` §10.4):
    /// over a key whose setup is a short prefix, a journal with no open
    /// segment, a setup claim true at a vertex of the cube and the three
    /// claims' count and chain passes them. An open segment is F4's; a false
    /// setup claim — its `s` moved, a coordinate of `ρ` moved, or under a key
    /// of another setup or of none — is F5's, as `Opening`, the claim every
    /// opening below the top merged into; claims one fewer or more, two
    /// swapped or one changed are F6's. The order is F4, F5, F6.
    #[test]
    fn the_journal_s_checks_refuse_an_open_segment_a_false_setup_claim_and_claims_not_its_own() {
        let prefix: Vec<field::Fp> = (0..16)
            .map(|i| field::Fp::from_u64(1_000 + 37 * i))
            .collect();
        let keyed = |prefix: &[field::Fp]| VerifyingKey {
            pcs: verifier_core::Setup(prefix.into()),
            ..key()
        };
        let vk = keyed(&prefix);
        let input = NodeInput {
            layer: 2,
            admitted: vec![vk.identity],
        };
        let setup = SetupClaim {
            rho: vertex(5),
            s: field::Fp2::from(prefix[5]),
        };
        let honest = journal(&input, setup);
        assert_eq!(final_journal(&vk, &honest, &claims()), Ok(()));

        let f4 = Err(VerifyError::Statement("the journal lists an open segment"));
        let open = NodeJournal {
            nsegs: 1,
            ..honest.clone()
        };
        assert_eq!(final_journal(&vk, &open, &claims()), f4);

        let f5 = Err(VerifyError::Opening("the setup claim does not hold"));
        let mut moved_s = honest.clone();
        moved_s.setup.s += field::Fp2::ONE;
        let mut moved_rho = honest.clone();
        moved_rho.setup.rho[3] += field::Fp2::ONE;
        for (name, j) in [("s moved", &moved_s), ("ρ moved", &moved_rho)] {
            assert_eq!(final_journal(&vk, j, &claims()), f5, "{name}");
        }
        let mut other = prefix.clone();
        other[5] += field::Fp::ONE;
        assert_eq!(
            final_journal(&keyed(&other), &honest, &claims()),
            f5,
            "another setup"
        );
        assert_eq!(final_journal(&key(), &honest, &claims()), f5, "no setup");

        let f6_count = Err(VerifyError::Statement(
            "the claims are not as many as the journal's",
        ));
        let f6_chain = Err(VerifyError::Statement(
            "the claims are not the journal's chain",
        ));
        let mut fewer = claims();
        fewer.pop();
        let mut more = claims();
        more.push(claims()[0]);
        let mut swapped = claims();
        swapped.swap(0, 2);
        let mut changed = claims();
        changed[1].io[0] += field::Fp::ONE;
        for (name, list, want) in [
            ("one fewer", fewer.clone(), f6_count),
            ("one more", more, f6_count),
            ("two swapped", swapped, f6_chain),
            ("one changed", changed, f6_chain),
        ] {
            assert_eq!(final_journal(&vk, &honest, &list), want, "{name}");
        }
        // One fewer with the count to match: the chain is the journal's
        // three, not these two.
        let recounted = NodeJournal {
            nblocks: 2,
            ..honest.clone()
        };
        assert_eq!(final_journal(&vk, &recounted, &fewer), f6_chain);
        // A journal of no claim, and no claim.
        let none = NodeJournal {
            nblocks: 0,
            blocks: verifier_core::ZERO_DIGEST,
            ..honest.clone()
        };
        assert_eq!(final_journal(&vk, &none, &[]), Ok(()));

        // F4, then F5, then F6.
        let mut all = open.clone();
        all.setup.s += field::Fp2::ONE;
        assert_eq!(final_journal(&vk, &all, &[]), f4);
        let mut late = honest.clone();
        late.setup.s += field::Fp2::ONE;
        assert_eq!(final_journal(&vk, &late, &[]), f5);
    }
}
