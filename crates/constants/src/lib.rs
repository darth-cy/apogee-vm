#![no_std]
//! Constants and tags for the whole workspace.
//!
//! This crate holds constant items, a few `const fn` lookups over its own
//! tables, and doc comments: no traits, no macros, no tests. Guest-side code
//! links it, so it is `#![no_std]`.
//!
//! Changing any value here is a protocol change.

/// Protocol version
pub const PROTOCOL_VERSION: u32 = 3;

/// The highest layer a proof is made at (`docs/spec/proof.md` §2): 0 is an
/// app's block, 1 to 255 a recursion node's proof, 256 the wrap's. No proof
/// form carries its layer: G1 absorbs it beside [`PROTOCOL_VERSION`], every
/// entry point takes it from its caller, and step 1 refuses one above this.
pub const MAX_LAYER: u32 = 256;

/// `K`, the batch size (`docs/spec/proof.md` §5.1): a block's opening
/// batches are the runs of `K` statement positions, batch `j` the positions
/// `[jK, min((j + 1)K, n))`, the last holding the rest. The prover cuts no
/// other, `verify_block` accepts no other, and no batch is opened of more
/// than `K` shards.
pub const K: u32 = 32;

/// **One tag, one message kind.** The typed layer frames every message as
/// `tag, length, payload...` and nothing more, so injectivity of the absorbed
/// stream rests on each tag naming exactly one kind of message — scalars *or*
/// bytes *or* a challenge, never two. Each constant below records its kind; a
/// message of `F_{p^2}` values is scalars, two lanes a value. Adding a tag is
/// free; reusing one across kinds is a soundness bug. See
/// `docs/spec/transcript.md` §4.
pub mod transcript_tags {
    /// Scalars. The protocol suite and version preamble,
    /// `[PROTOCOL_VERSION, layer]`, the layer the proof's, at most
    /// `MAX_LAYER`: the first message of the statement's global transcript
    /// (`docs/spec/proof.md` §2, G1). The shard transcripts and the identity
    /// and I/O sponges open with their own tags instead.
    pub const PROTOCOL_SUITE: u64 = 1;

    /// Scalars. The statement's public I/O: `io_digest`'s 8 lanes, the global
    /// transcript's G6 message (`docs/spec/proof.md` §2).
    pub const PUBLIC_INPUTS: u64 = 2;

    /// Scalars. One sumcheck round polynomial's coefficients.
    pub const SUMCHECK_ROUND: u64 = 3;

    /// Challenge. Every challenge a sumcheck draws: first the `n` eq-randomizers
    /// `r` that fix the zerocheck's equality polynomial, then the per-round
    /// challenge for the round just absorbed. One tag, one kind; the two roles
    /// are separated by their fixed position in the transcript script, not by
    /// their tag.
    pub const SUMCHECK_CHALLENGE: u64 = 4;

    /// Scalars. The digest that binds a witness's columns to the transcript
    /// before any challenge is drawn over them. The same tag frames the
    /// messages inside the separate sponge that produces it; see
    /// `crates/sumcheck`.
    pub const WITNESS_DIGEST: u64 = 5;

    /// Scalars. A sumcheck's `final_evals`: the claimed value of every input
    /// polynomial at the fully bound point, absorbed before any later challenge.
    pub const SUMCHECK_FINAL_EVALS: u64 = 6;

    /// Bytes. The statement's public input inside `io_digest`'s own sponge.
    /// Absorbed first, before the output, which is what domain-separates the
    /// two. `docs/spec/public-values.md` §5.
    pub const PUBLIC_INPUT_STREAM: u64 = 7;

    /// Bytes. The statement's public output, the journal, inside
    /// `io_digest`'s own sponge, absorbed second. Distinct from
    /// [`PUBLIC_INPUT_STREAM`] so that swapping two unequal byte strings
    /// changes the digest. `docs/spec/public-values.md` §5.
    pub const PUBLIC_OUTPUT_STREAM: u64 = 8;

    /// Scalars. The first message of the program-identity sponge: `[code
    /// version]`. It is what opens that sponge, so the
    /// identity is domain-separated from every other digest in the protocol.
    /// `docs/spec/program.md` §8. Also the global transcript's G5 message, the
    /// identity's 8 lanes (`docs/spec/proof.md` §2).
    pub const PROGRAM_IDENTITY: u64 = 9;

    /// Scalars. The static `VmConfig`: the family ids in ascending order, then
    /// their heights in the same order, then `bytecode_size_words`. The first
    /// of the statement descriptor's three messages, and the second message of
    /// the program-identity sponge.
    pub const VM_CONFIG: u64 = 10;

    /// Scalars. The per-proof shard count of every family in the `VmConfig`,
    /// in the same ascending order. The second of the statement descriptor's
    /// three messages, always absorbed immediately after the [`VM_CONFIG`]
    /// message it counts shards for and before [`MEMORY_WINDOWS`].
    pub const SHARD_COUNTS: u64 = 11;

    /// Scalars. A GKR circuit's claimed outputs, one value per output-map
    /// entry in output-map order, as one message, absorbed before the first
    /// [`GKR_BATCH`] is drawn so that no output can be chosen after the batch
    /// is known. `docs/spec/gkr.md` §5.2.
    pub const GKR_OUTPUTS: u64 = 12;

    /// Challenge. The RLC that batches a layer transition's claims — one per
    /// column of the layer written, then its enforcing gates — into the one
    /// claim its sumcheck proves. Drawn after every claim it batches is
    /// absorbed.
    pub const GKR_BATCH: u64 = 14;

    /// Scalars. The claimed values of the layer a transition reads, at the
    /// point its sumcheck bound, in one message: one per column, or both
    /// children per column for a halving transition.
    pub const GKR_LAYER_CLAIMS: u64 = 15;

    /// Challenge. The point `τ` on the line through a halving transition's
    /// two child claims, drawn after both are absorbed.
    pub const GKR_CHILD: u64 = 16;

    /// **Retired** with G4 (`docs/spec/transcript.md` §4): the statement's
    /// window ids are G6a's [`SHARD_POSITION`] messages, each at its shard's
    /// position, and no message of the format carries 17. The number stays
    /// named so that it is never reassigned.
    pub const MEMORY_WINDOWS: u64 = 17;

    /// Scalars. The 64 register and pc boundary scalars
    /// `[t_0 … t_31, t_pc, v_1 … v_31]`, one message, absorbed after the
    /// statement's public values and before the memory challenges are drawn.
    /// `docs/spec/memory.md` §4.1 and §6.1.
    pub const MEMORY_BOUNDARY: u64 = 18;

    /// Scalars. The program-identity sponge's `entry_pc`, one element,
    /// absorbed after [`VM_CONFIG`] and before the [`SETUP_COMMITMENT`]s.
    /// `docs/spec/program.md` §8.
    pub const PROGRAM_ENTRY: u64 = 19;

    /// Challenge. The LogUp channels' two shard-local challenges, `g` then
    /// `β`, drawn in that order after the shard's seed and timestamp window.
    /// One tag, one kind; the two roles are separated by their fixed position
    /// in the shard's script, as [`SUMCHECK_CHALLENGE`]'s are.
    /// `docs/spec/lookup.md` §2.
    pub const LOOKUP_CHALLENGE: u64 = 20;

    /// Challenge. The global memory challenges `γ_M, α_addr, α_ts, α_val`,
    /// drawn in that order after the boundary scalars. One tag, one kind; the
    /// four roles are separated by position. `docs/spec/proof.md` §2.
    pub const MEMORY_CHALLENGE: u64 = 21;

    /// Challenge. The global state digest, drawn once after the memory
    /// challenges; every shard transcript is seeded with it.
    /// `docs/spec/proof.md` §2.
    pub const GLOBAL_STATE_DIGEST: u64 = 22;

    /// Scalars. `[global state digest, family, shard index]`, the digest's two
    /// lanes first: the first message of every shard transcript.
    /// `docs/spec/proof.md` §4.
    pub const SHARD_SEED: u64 = 23;

    /// Scalars. `[start, end]`, the shard's timestamp window, immediately after
    /// the seed. `docs/spec/proof.md` §4.
    pub const SHARD_TS_WINDOW: u64 = 24;

    /// Scalars. One family's setup-column commitment, its slices' payloads in
    /// order: the program-identity sponge's messages after [`PROGRAM_ENTRY`],
    /// one per config family in its order. `docs/spec/program.md` §8.
    pub const SETUP_COMMITMENT: u64 = 25;

    /// Scalars. One statement shard's memory-column commitment, its slices'
    /// payloads in order, absorbed between G6 and G7 in statement order.
    /// `docs/spec/proof.md` §2.
    pub const MEMORY_COMMITMENT: u64 = 26;

    /// Scalars. The shard's witness-column commitment, multiplicities
    /// included, between S2 and S3. `docs/spec/proof.md` §4.
    pub const WITNESS_COMMITMENT: u64 = 27;

    /// Scalars or extension elements. Every prover message of an opening:
    /// payloads, partials, round polynomials, claims, nonces, the response.
    /// The roles are separated by their fixed position in the opening's
    /// script, as [`SUMCHECK_CHALLENGE`]'s are. `docs/spec/pcs.md` §7.
    pub const PCS_MESSAGE: u64 = 28;

    /// Challenge. Every challenge of an opening, by position.
    pub const PCS_CHALLENGE: u64 = 29;

    /// Bytes. One family's circuit as a key carries it
    /// (`verifier_core::circuit_bytes`): the one message of its circuit
    /// digest's own sponge (`verifier_core::circuit_digest`), whose digest the
    /// program identity absorbs under [`CIRCUIT_DIGEST`].
    /// `docs/spec/program.md` §8.
    pub const FAMILY_CIRCUIT: u64 = 31;

    /// Bytes and challenges. Every message of the circuit check's own sponge
    /// (`host::check`): the program identity, the public input and the
    /// advice, then the challenges it evaluates the circuits at. On no proof
    /// path. `docs/spec/streaming.md` §7.
    pub const CIRCUIT_CHECK: u64 = 32;

    /// Scalars. `[global state digest, a, b]`, the digest's two lanes first:
    /// the first message of opening batch `[a, b)`'s transcript, a fresh
    /// sponge (`docs/spec/proof.md` §5.2, O1). It binds the batch's opening to
    /// one statement and one range of its shards.
    pub const OPENING_BATCH: u64 = 33;

    /// Scalars. One shard's transcript digest after its GKR pass, 8 lanes
    /// (`docs/spec/proof.md` §4, S5): the batch transcript's messages after
    /// [`OPENING_BATCH`], one per shard of the batch in statement order, before
    /// the opening (`docs/spec/proof.md` §5.2, O2).
    pub const SHARD_DIGEST: u64 = 34;

    /// Scalars. One config family's circuit digest, 8 lanes
    /// (`verifier_core::circuit_digest`): the program-identity sponge's
    /// messages after the [`SETUP_COMMITMENT`]s, one per config family in its
    /// order, so an identity changes with every circuit it is proved by. A
    /// recursion node holds the digests as constants, and recomputes a child's
    /// identity without absorbing any circuit's bytes. `docs/spec/program.md`
    /// §8.
    pub const CIRCUIT_DIGEST: u64 = 35;

    /// Scalars. A recursion node's admitted digest `fam`: the one message of
    /// a fresh sponge, `[count, the admitted identities' 128 lanes]`, zero
    /// identities past `count` (`verifier_core::fam_digest`).
    /// `docs/spec/recursion.md` §1.1.
    pub const ADMITTED: u64 = 36;

    /// **Retired** with the shard records' chain (`docs/spec/transcript.md`
    /// §4), which the cursor and the key root replaced: no message of the
    /// format carries 37. The number stays named so that it is never
    /// reassigned.
    pub const SHARD_RECORD: u64 = 37;

    /// Scalars. The claims chain, `[h_j, identity, io]`, 24 lanes: one fresh
    /// sponge and one message a block claim (`verifier_core::claim_link`),
    /// over a workload's claims in block order. `docs/spec/proof.md` §10.4,
    /// `docs/spec/recursion.md` §1.2.
    pub const BLOCK_CLAIM: u64 = 38;

    /// Scalars. A node journal's open segments' chain, `[g_j, the segment's
    /// 102 lanes]`: one fresh sponge and one message a segment
    /// (`verifier_core::segment_link`). `docs/spec/recursion.md` §1.2,
    /// `docs/spec/proof.md` §10.2.
    pub const SEGMENT: u64 = 39;

    /// Scalars. A node's seals and chains, `[kind, lanes]`, the kind one of
    /// `recursion::seal` (`verifier_core::seal`): the ledger's record and
    /// the blobs it holds, the claims and the lists one step makes and a
    /// later one reads. `docs/spec/recursion.md` §3.2, §3.5.
    pub const NODE_SEAL: u64 = 40;

    /// Scalars. The first message of a node's merge sponge, `[ρ_a, s_a, ρ_b,
    /// s_b]`, two setup claims; the merge's rounds follow under
    /// [`PCS_CHALLENGE`] and [`PCS_MESSAGE`]. `docs/spec/recursion.md` §4.5.
    pub const CLAIM_MERGE: u64 = 41;

    /// **Retired** with the batch shapes (`docs/spec/transcript.md` §4): a
    /// batch is opened as its shards stand, and no message of the format
    /// carries 42. The number stays named for the compiled opening programs
    /// kept as the generic opening's reference (`recursion::programs::
    /// opening`), and is never reassigned.
    pub const BATCH_SHAPE: u64 = 42;

    /// Scalars. G6a, per statement position `p` in order, before the
    /// position's [`MEMORY_COMMITMENT`]: `[order[p], w_p]`, its family and its
    /// window, `verifier_core::shard_window`'s for a window family and 0 for
    /// every other (`docs/spec/proof.md` §2). So the order and the window ids
    /// are absorbed entry by entry, each with its position's commitment,
    /// before the memory challenges.
    pub const SHARD_POSITION: u64 = 43;

    /// Every tag's name, indexed by `tag - 1`. **Documentation, never
    /// semantics**, as `challenge_slot::NAMES` is: the number is the tag, and
    /// nothing reads a name to decide anything. `checker::tape` renders a
    /// transcript's absorb sequence with them, which is what makes a tape
    /// diffable against the order `docs/spec/proof.md` §2 specifies.
    ///
    /// One entry per number from 1 to the last tag: the tag's name, or
    /// `"RETIRED"` at the retired 13, 17, 30, 37 and 42. The lookup itself
    /// lives in `checker::tape`.
    pub const NAMES: [&str; 43] = [
        "PROTOCOL_SUITE",
        "PUBLIC_INPUTS",
        "SUMCHECK_ROUND",
        "SUMCHECK_CHALLENGE",
        "WITNESS_DIGEST",
        "SUMCHECK_FINAL_EVALS",
        "PUBLIC_INPUT_STREAM",
        "PUBLIC_OUTPUT_STREAM",
        "PROGRAM_IDENTITY",
        "VM_CONFIG",
        "SHARD_COUNTS",
        "GKR_OUTPUTS",
        "RETIRED",
        "GKR_BATCH",
        "GKR_LAYER_CLAIMS",
        "GKR_CHILD",
        "RETIRED",
        "MEMORY_BOUNDARY",
        "PROGRAM_ENTRY",
        "LOOKUP_CHALLENGE",
        "MEMORY_CHALLENGE",
        "GLOBAL_STATE_DIGEST",
        "SHARD_SEED",
        "SHARD_TS_WINDOW",
        "SETUP_COMMITMENT",
        "MEMORY_COMMITMENT",
        "WITNESS_COMMITMENT",
        "PCS_MESSAGE",
        "PCS_CHALLENGE",
        "RETIRED",
        "FAMILY_CIRCUIT",
        "CIRCUIT_CHECK",
        "OPENING_BATCH",
        "SHARD_DIGEST",
        "CIRCUIT_DIGEST",
        "ADMITTED",
        "RETIRED",
        "BLOCK_CLAIM",
        "SEGMENT",
        "NODE_SEAL",
        "CLAIM_MERGE",
        "RETIRED",
        "SHARD_POSITION",
    ];
}

/// The external challenge slots a GKR circuit's coefficients may name. A slot
/// number is never reassigned.
///
/// A `constraints::Coeff::Challenge(slot)` names one of these numbers, and the
/// caller supplies its value in `ExternalChallenges`. The number is the
/// semantics; [`challenge_slot::NAMES`] is documentation for dumps and
/// diagnostics, indexed by slot, exactly as a tag's constant name is.
pub mod challenge_slot {
    /// The test circuits' one challenge. No production circuit reads it.
    pub const TOY: u32 = 0;

    /// `γ_M`, the memory tuple's additive challenge. Drawn once per
    /// statement, after everything `docs/spec/memory.md` §6.1 absorbs.
    pub const MEM_GAMMA: u32 = 1;

    /// `α_addr`, the weight of a memory tuple's address. Drawn.
    /// `docs/spec/memory.md` §1.
    pub const MEM_ALPHA_ADDR: u32 = 2;

    /// `α_ts`, the weight of a memory tuple's timestamp. Drawn.
    /// `docs/spec/memory.md` §1.
    pub const MEM_ALPHA_TS: u32 = 3;

    /// `α_val`, the weight of a memory tuple's value, or of its low word for a
    /// register. Drawn. `docs/spec/memory.md` §1.
    pub const MEM_ALPHA_VAL: u32 = 4;

    /// A RAM window shard's constant `γ_M + RAM + α_addr·4h·w`. **Derived,
    /// not drawn**: the verifier computes it from slots 1 and 2 and the window
    /// id bound in the statement, and never reads it from a proof.
    /// `docs/spec/memory.md` §3.3.
    pub const MEM_WINDOW_CONSTANT: u32 = 5;

    /// `g`, the LogUp channels' additive challenge. Drawn **per shard**, from
    /// that shard's own transcript, after its seed and timestamp window.
    /// `docs/spec/lookup.md` §2.
    pub const LOOKUP_G: u32 = 6;

    /// `β`, the LogUp tuple-compression challenge: a tuple is
    /// `Σ_j β^j·col_j`, `β^0` being the literal 1. Drawn per shard,
    /// immediately after [`LOOKUP_G`].
    pub const LOOKUP_BETA: u32 = 7;

    /// `β^2`. **Derived**: a gate coefficient is one literal or one challenge,
    /// so every power above the first is a slot of its own, computed by the
    /// verifier from [`LOOKUP_BETA`] and never read from a proof.
    pub const LOOKUP_BETA_2: u32 = 8;
    /// `β^3`, derived.
    pub const LOOKUP_BETA_3: u32 = 9;
    /// `β^4`, derived.
    pub const LOOKUP_BETA_4: u32 = 10;
    /// `β^5`, derived.
    pub const LOOKUP_BETA_5: u32 = 11;
    /// `β^6`, derived.
    pub const LOOKUP_BETA_6: u32 = 12;

    /// `β^j`'s slot for `j = 1 ..= 6`, indexed by `j - 1`. `β^0` is the
    /// literal 1 and has no slot, which is why a range channel's one-column
    /// tuple names no power at all.
    pub const LOOKUP_BETA_POWERS: [u32; 6] = [
        LOOKUP_BETA,
        LOOKUP_BETA_2,
        LOOKUP_BETA_3,
        LOOKUP_BETA_4,
        LOOKUP_BETA_5,
        LOOKUP_BETA_6,
    ];

    /// `g − Σ_{j < W} β^j`, the decoder channel's denominator at a padding
    /// row, `W` being that circuit's decoder tuple width. **Derived**: the
    /// decoder's neutral tuple is `MINUS_ONE` in every column
    /// (`docs/spec/lookup.md` §5), and a `Coeff` is one literal or one
    /// challenge, so the sum it compresses to is a slot rather than a
    /// constant.
    pub const LOOKUP_DECODER_NEUTRAL: u32 = 13;

    /// `α_hi`, the weight of a register value's high word: a register holds 64
    /// bits as two words, and one weighted sum of both would not be injective
    /// below `p`. Drawn, right after [`MEM_ALPHA_VAL`]. `docs/spec/memory.md` §1.
    pub const MEM_ALPHA_HI: u32 = 14;

    /// Every slot's display name, indexed by slot number.
    pub const NAMES: [&str; 15] = [
        "toy",
        "mem_gamma",
        "mem_alpha_addr",
        "mem_alpha_ts",
        "mem_alpha_val",
        "mem_window_constant",
        "lookup_g",
        "lookup_beta",
        "lookup_beta_2",
        "lookup_beta_3",
        "lookup_beta_4",
        "lookup_beta_5",
        "lookup_beta_6",
        "lookup_decoder_neutral",
        "mem_alpha_hi",
    ];
}

/// The lookup channels a lookup expression names. A channel number is never
/// reassigned: **4**, a byte-XOR table's, is retired
/// ([`lookup_channel::RETIRED`]).
///
/// A `LookupExpr`'s `channel` is one of these numbers. A channel is either a
/// **range** channel, whose one expression holds on a row when its canonical
/// integer is below `2^BITS[channel]`, or a **table** channel, whose tuple
/// holds when it is a row of the channel's table, a set of setup columns or,
/// for [`lookup_channel::RX_VALUE`] alone, the family's own `M` columns.
/// [`lookup_channel::NAMES`] is documentation, indexed by channel, as
/// [`challenge_slot::NAMES`] is. `docs/spec/lookup.md` §1 and §3.
pub mod lookup_channel {
    /// Range. The timestamp gap's two 19-bit chunks: `[0, 2^19)`.
    pub const TIMESTAMP: u32 = 0;

    /// Range. A halfword, `[0, 2^16)`: two of them bound a 32-bit value, under
    /// the range convention of `docs/spec/memory.md` §7.
    pub const RANGE16: u32 = 1;

    /// Table. The generic tables, packed into one table under the gated-key
    /// convention of `docs/spec/lookup.md` §4.
    pub const GENERIC: u32 = 2;

    /// Table. A family's decoded instruction table, `crates/program`'s
    /// `lookup_tuple(family)` columns in their fixed order, or an RX family's
    /// program table with the op's rpc for the pc (`docs/spec/rx.md` §3.2).
    pub const DECODER: u32 = 3;

    /// Table, **witness**. An RX family's values, one entry a row: its own
    /// `M` columns `(stamp, call, v.c0, v.c1)`, the one table a prover writes,
    /// sound by `docs/spec/rx.md` §6.2 and not by identity (§4.3 there).
    pub const RX_VALUE: u32 = 5;

    /// Table. `RX_CHAL`'s binomial table, `(key, b0, b1, b2)`, its setup
    /// columns after its program table (`docs/spec/rx.md` §4.3).
    pub const RX_BINOMIAL: u32 = 6;

    /// How many channel numbers this table defines, [`RETIRED`] ones among
    /// them.
    pub const COUNT: u32 = 7;

    /// The **retired** channel numbers, a byte-XOR table's: struck out and
    /// never reassigned. A table indexed by channel keeps an inert entry at
    /// each, not a range, no bound, named `"retired"`, and whatever reads a
    /// channel from an artifact or a key refuses a retired number as it does
    /// one at or above [`COUNT`].
    pub const RETIRED: [u32; 1] = [4];

    /// Whether channel `i` is a range channel, indexed by channel. A range
    /// channel's table is the closed form of `docs/spec/lookup.md` §3; a table
    /// channel's is setup columns, or [`RX_VALUE`]'s the family's own.
    pub const IS_RANGE: [bool; COUNT as usize] = [true, true, false, false, false, false, false];

    /// A range channel's bound, as a bit width, indexed by channel; 0 where
    /// [`IS_RANGE`] is false, which is not a bound of `[0, 1)` but the absence
    /// of one.
    ///
    /// This is a **bound**, not a table size: what decides the fewest
    /// variables a circuit declaring a channel may be built at is
    /// `constraints::lookup::table_vars`, which reads this for a range channel.
    pub const BITS: [u32; COUNT as usize] = [19, 16, 0, 0, 0, 0, 0];

    /// Every channel's display name, indexed by channel.
    pub const NAMES: [&str; COUNT as usize] = [
        "timestamp",
        "range16",
        "generic",
        "decoder",
        "retired",
        "rx_value",
        "rx_binomial",
    ];

    /// The widest lookup tuple any channel carries: `beta` powers exist for
    /// positions `0 .. MAX_TUPLE`, and `challenge_slot::LOOKUP_BETA_POWERS`
    /// has one slot per position above 0. The decoder's seven-column tuple is
    /// the widest built (`crates/program`'s `lookup_tuple`).
    pub const MAX_TUPLE: usize = 7;
}

/// The generic channel's table: its width and sub-table tags.
/// `crates/program`'s `lookup_tables` builds the table; its numbers live here
/// because a circuit, which cannot depend on `program`, names them.
/// `docs/spec/lookup.md` §9.
///
/// Every row is `(tag + 1, key, v1, v2)`, and the tag names its sub-table, so a
/// lookup's key is bounded by the sub-table it names and never by an
/// obligation of its own:
///
/// ```text
/// row 0                        the ZeroEntry, all zero
/// rows 1 ..= 2^16              AND:     (AND + 1,    a, b,       a & b)     a, b < 2^8
/// rows 2^16+1 ..= 2^17         SIGN:    (SIGN + 1,   h, h >> 15, 0)         h < 2^16
/// rows 2^17+1 ..= 2^17+64      POW:     (POW + 1,    s, 2^s as (lo, hi))    s < 64
/// rows 2^17+65 ..= 2^17+96     POW_W:   (POW_W + 1,  s, 2^s,     0)         s < 32
/// ```
pub mod generic_table {
    /// The table's tuple width: a tag, a key and two values.
    pub const WIDTH: usize = 4;

    /// The AND byte table: `(a, b, a & b)` over bytes.
    pub const AND: u32 = 0;

    /// `SIGN`: a halfword and its bit 15.
    pub const SIGN: u32 = 1;

    /// The 64-bit shift powers: an amount below 64 and `2^s` as a register's
    /// two words.
    pub const POW: u32 = 2;

    /// The 32-bit shift powers: an amount below 32 and `2^s`, the high word 0.
    /// A sub-table of its own so a W shift's amount is bounded below 32 by the
    /// tag it names (`docs/spec/mul-div.md` §2).
    pub const POW_W: u32 = 3;
}

/// The circuit families, by number. A family number is never reassigned.
///
/// A family is one arithmetization shape covering a set of program counters.
/// The number is what everything else cites: canonical ordering is ascending
/// `FamilyId`, the program-identity digest absorbs families in that order, and
/// shard transcripts are seeded with it. Ids 0–6 are the execution families,
/// 7–11 the window families and 12–14 and 21–32 the delegation families
/// ([`crate::delegation`], `docs/spec/circuits.md` §1), 29–32 RX's, whose
/// circuits are not yet built (`docs/spec/rx.md`); 15–20 are
/// [`family::RETIRED`].
///
/// Which mnemonic each instruction family claims is `crates/program`'s
/// `row_kind`, and `docs/spec/program.md` §4 is the table.
pub mod family {
    /// `add`, `sub`, `addi`, `lui`, `auipc`, and the system row kind:
    /// `ecall`, `ebreak`, `fence`.
    pub const ADD_SUB_LUI_AUIPC: u32 = 0;
    /// `jal`, `jalr`, the six branches, `slt`, `sltu`, `slti`, `sltiu`.
    pub const JUMP_BRANCH_SLT: u32 = 1;
    /// `and`, `or`, `xor` and their immediate forms.
    pub const BITWISE: u32 = 2;
    /// The M extension, its W forms, and every shift: a product or a quotient
    /// by a power of two.
    pub const MUL_DIV: u32 = 3;
    /// `ld`, `sd`, `lw`, `lwu`, `sw`.
    pub const MEM_WORD: u32 = 4;
    /// `lb`, `lh`, `lbu`, `lhu`, `sb`, `sh`.
    pub const MEM_SUBWORD: u32 = 5;
    /// `lr`, `sc` and the nine AMOs, each in `.w` and `.d`.
    pub const ATOMICS: u32 = 6;
    /// Memory initialisation and teardown of RAM window 0, the image window:
    /// exactly one shard. Claims no pc; present in every `VmConfig`, at the
    /// height of [`ZERO_WINDOWS`]. `docs/spec/memory.md` §3.
    pub const INIT_TEARDOWN: u32 = 7;
    /// Memory initialisation and teardown of the zero-initialized RAM windows
    /// above window 0, one shard per window the execution touches. Claims no
    /// pc; present in every `VmConfig`, at the height of [`INIT_TEARDOWN`].
    /// `docs/spec/memory.md` §3.
    pub const ZERO_WINDOWS: u32 = 8;
    /// The **public input** window: the verifier-known input of the
    /// statement, at [`guest_memory::PUBLIC_INPUT_ORIGIN`]. Claims no pc,
    /// owns no cycle, and is in **every** `VmConfig` at
    /// [`PUBLIC_WINDOW_HEIGHT`], proving exactly one shard.
    ///
    /// Its init column is what the verifier holds to the statement's `input`;
    /// its teardown column is free, because a guest may overwrite its own
    /// input buffer (`docs/spec/public-values.md` §5).
    pub const PUBLIC_INPUT: u32 = 9;
    /// The **public output** window — the journal — at
    /// [`guest_memory::PUBLIC_OUTPUT_ORIGIN`]. In every `VmConfig` at
    /// [`PUBLIC_WINDOW_HEIGHT`], proving exactly one shard.
    ///
    /// Its init leaf is the **literal 0** of [`ZERO_WINDOWS`]' artifact, which
    /// is what stops a prover supplying the journal at timestamp 0 instead of
    /// storing it; its teardown column is what the verifier holds to the
    /// statement's `output` (`docs/spec/public-values.md` §5).
    pub const PUBLIC_OUTPUT: u32 = 10;
    /// The **advice** windows: prover-supplied initial values for the
    /// region at [`guest_memory::ADVICE_ORIGIN`], one shard per window, `k`
    /// of them counted from [`guest_memory::ADVICE_ORIGIN`] upward. In every
    /// `VmConfig` at the window height, with `k >= 0` shards.
    ///
    /// **Nothing binds its init column, by design.** Advice is what the
    /// prover chose; a guest owes a check of it against something public
    /// (`docs/spec/public-values.md` §6).
    pub const ADVICE_WINDOWS: u32 = 11;
    /// The Poseidon2-A64-C5 permutation's **frame** row, one a call: the
    /// anchor, the 32-word frame read and written in place, the initial
    /// external layer, and the state sent to and received from
    /// [`POSEIDON2_ROUNDS`] in `address_space::POSEIDON2`
    /// (`docs/spec/precompiles.md` §3).
    pub const POSEIDON2: u32 = 12;
    /// The permutation's rounds, 16 rows a call: an external row is one full
    /// round, an internal row fourteen partial rounds, the last row idle.
    /// Touches no RAM and reads no lookup.
    pub const POSEIDON2_ROUNDS: u32 = 13;
    /// `floor(a·b/d)` and `a·b mod d` over 256-bit words, one row a call
    /// (`docs/spec/precompiles.md` §4).
    pub const MUL_DIV_U256: u32 = 14;
    /// The Falcon-512 lattice check's **frame** row, one a call: the frame's
    /// five words, its three chains started and ended in
    /// `address_space::FALCON`, and `‖s1‖²` written (`constraints::falcon`).
    pub const FALCON: u32 = 21;
    /// The arrays split into residues: 64 rows a call, row `16P + j` column
    /// `j` of chain `P` (`s2`, `h`, `c`), sixteen words of its array read from
    /// RAM, rows 48–63 dead.
    pub const FALCON_SPLIT: u32 = 22;
    /// The residue products: 16 rows a call, row `r` the product of `s2`'s and
    /// `h`'s residues mod `x^32 − β_r` held to `c − s1`'s. Touches no RAM.
    pub const FALCON_PRODUCT: u32 = 23;
    /// HashToPoint's sampler, one row a call: eight lanes, each below
    /// `808·q^4`, become their four base-`q` digits in place
    /// (`constraints::falcon`).
    pub const FALCON_SAMPLE: u32 = 24;
    /// A Falcon-512 encoding decoded into a polynomial: a public key's 14-bit
    /// fields or a signature's compressed `s2`, 128 rows a call, four
    /// coefficients a row, row 0 also the frame (`constraints::falcon_decode`).
    pub const FALCON_DECODE: u32 = 25;
    /// A trie root's **frame** row, one a call: the anchor, the 18-word
    /// frame, the op program's first state sent to and its last received from
    /// [`MPT_NODES`]' chain in `address_space::MPT`, the root written
    /// canonical (`constraints::mpt`).
    pub const MPT: u32 = 26;
    /// One row an op of a call's program: its two words and its block read
    /// from RAM, a park written or a parked value read, and a hash op's two
    /// children, in order through the external layer, sent to [`MPT_ROUNDS`].
    pub const MPT_NODES: u32 = 27;
    /// A hash op's permutation, 16 rows: [`POSEIDON2_ROUNDS`]' rows keyed by
    /// the op, the last round writing the first eight lanes alone. Touches no
    /// RAM.
    pub const MPT_ROUNDS: u32 = 28;
    /// An `RX_RUN` call's **frame** row, and one row an IO op of its program:
    /// the anchor and the frame's four words, or one duplex step over the
    /// transcript's state, its lanes read from and stored to RAM at the
    /// call's timestamp and its permutation sent to [`RX_ROUNDS`]
    /// (`docs/spec/rx.md` §5.2).
    pub const RX_IO: u32 = 29;
    /// One row an arithmetic op of an `RX_RUN` program: an `Fp2` value defined
    /// once at its stamp, or a lane through a port. Touches no RAM
    /// (`docs/spec/rx.md` §5.3).
    pub const RX_ARITH: u32 = 30;
    /// One row a challenge op of an `RX_RUN` program: a folding challenge's
    /// positions and signs, held to the whole-shell sampler, and its value at
    /// a base `α`. Touches no RAM, and is built at no height above
    /// [`RX_CHAL_MAX_HEIGHT`] (`docs/spec/rx.md` §2.4, §5.4).
    pub const RX_CHAL: u32 = 31;
    /// A permuting op's permutation, 16 rows: [`POSEIDON2_ROUNDS`]' rows keyed
    /// by the op, as [`MPT_ROUNDS`]' are. Touches no RAM (`docs/spec/rx.md`
    /// §5.5).
    pub const RX_ROUNDS: u32 = 32;

    /// How many family numbers this table defines, [`RETIRED`] ones among
    /// them.
    pub const COUNT: u32 = 33;

    /// The **retired** family numbers, a Merkle path's three and a
    /// Keccak-f[1600] permutation's three: struck out and never reassigned. A
    /// table indexed by `FamilyId` keeps an inert entry at each, and whatever
    /// enumerates families or reads one from bytes skips or refuses a retired
    /// number as it does one at or above [`COUNT`].
    pub const RETIRED: [u32; 6] = [15, 16, 17, 18, 19, 20];

    /// The pinned height of [`PUBLIC_INPUT`] and [`PUBLIC_OUTPUT`].
    ///
    /// **Pinned by arithmetic, not by taste, and `2^12` is the ceiling.** A
    /// window's first address is `4 * height * window`, so the height is what
    /// places the windows, and both must sit in the hole
    /// `[0, guest_memory::RAM_ORIGIN)` that no RAM window family initializes —
    /// 64 KiB, and not a byte more without moving every program's load address.
    /// Two windows of `2^12` are `2 * 16 KiB` and land on
    /// [`guest_memory::PUBLIC_INPUT_ORIGIN`] = `0x8000` and
    /// [`guest_memory::PUBLIC_OUTPUT_ORIGIN`] = `0xC000`, ending flush against
    /// `RAM_ORIGIN`; `[0, 0x8000)` stays a hole, which is where the null
    /// dereference argument lives. `2^14` would need 128 KiB for two windows
    /// and leaves only window 0 in the hole — and window 0 initializes address
    /// 0, so a null dereference would balance. There is no step above this one.
    ///
    /// 16,380 payload bytes is what the geometry allows
    /// (`docs/spec/public-values.md` §9).
    ///
    /// The price is the verifier's step 10c, two 4,096-point multilinear
    /// evaluations — 4,095 `Fp2` multiplies, the first 2,048 by a base
    /// difference, and 49,152 live bytes a shard (`2^11` `Fp2` of fold scratch
    /// plus the 4,096 `u32` words of the window itself), 8,190 and 98,304
    /// across the two.
    pub const PUBLIC_WINDOW_HEIGHT: u32 = 1 << 12;

    /// [`PUBLIC_INPUT`]'s window id at [`PUBLIC_WINDOW_HEIGHT`].
    pub const PUBLIC_INPUT_WINDOW: u32 =
        crate::guest_memory::PUBLIC_INPUT_ORIGIN / (4 * PUBLIC_WINDOW_HEIGHT);
    /// [`PUBLIC_OUTPUT`]'s window id at [`PUBLIC_WINDOW_HEIGHT`].
    pub const PUBLIC_OUTPUT_WINDOW: u32 =
        crate::guest_memory::PUBLIC_OUTPUT_ORIGIN / (4 * PUBLIC_WINDOW_HEIGHT);

    /// Whether a family's rows are **execution cycles**, indexed by
    /// `FamilyId`.
    ///
    /// The seven instruction families own cycles; the window families own
    /// addresses — a RAM window's rows are words, not cycles
    /// (`docs/spec/memory.md` §3). A block's time-window rules apply to
    /// cycle-owning families alone (`docs/spec/proof.md` §8): only their
    /// shards partition an execution in time.
    pub const CYCLE_OWNING: [bool; COUNT as usize] = [
        true,  // ADD_SUB_LUI_AUIPC
        true,  // JUMP_BRANCH_SLT
        true,  // BITWISE
        true,  // MUL_DIV
        true,  // MEM_WORD
        true,  // MEM_SUBWORD
        true,  // ATOMICS
        false, // INIT_TEARDOWN
        false, // ZERO_WINDOWS
        false, // PUBLIC_INPUT
        false, // PUBLIC_OUTPUT
        false, // ADVICE_WINDOWS
        false, // POSEIDON2
        false, // POSEIDON2_ROUNDS
        false, // MUL_DIV_U256
        false, // 15, retired
        false, // 16, retired
        false, // 17, retired
        false, // 18, retired
        false, // 19, retired
        false, // 20, retired
        false, // FALCON
        false, // FALCON_SPLIT
        false, // FALCON_PRODUCT
        false, // FALCON_SAMPLE
        false, // FALCON_DECODE
        false, // MPT
        false, // MPT_NODES
        false, // MPT_ROUNDS
        false, // RX_IO
        false, // RX_ARITH
        false, // RX_CHAL
        false, // RX_ROUNDS
    ];

    /// The trace-height menu, ascending: the heights the registries build
    /// circuits at.
    ///
    /// What closes a height to a family is a channel whose **table needs more
    /// variables**, not carrying a channel at all: `constraints::lookup::
    /// table_vars` is 19 for `TIMESTAMP` and 16 for `RANGE16`, while `GENERIC`
    /// and `DECODER` report **0** — their tables are setup columns rather than
    /// closed forms, so they raise the floor by nothing.
    /// `constraints::family_circuit` returns `None` below the widest table its
    /// channels declare, and nothing rests on the two zeros: every family
    /// reading `GENERIC` also carries `TIMESTAMP`, whose 19 puts it at `2^20`
    /// regardless.
    ///
    /// `2^12` is the two **public-value** families' and nothing else's: it is
    /// below every channel floor an execution family reaches, and a window
    /// family at `2^12` reaches `0x4000`, short of the public windows' end, so
    /// `verifier_core::window_height` refuses it.
    ///
    /// One family is closed from above: [`RX_CHAL`] at
    /// [`RX_CHAL_MAX_HEIGHT`].
    pub const HEIGHT_MENU: [u32; 5] = [1 << 12, 1 << 16, 1 << 18, 1 << 20, 1 << 22];

    /// The highest height [`RX_CHAL`] is built at: above it
    /// `constraints::family_circuit` has no circuit for it, so no key holds
    /// one.
    ///
    /// **What it rests on** (`docs/spec/rx.md` §4.3). It was set while
    /// `docs/spec/lookup.md`'s `β` term counted pairs, under which `RX_CHAL`'s
    /// seven `RX_VALUE` and seven `RX_BINOMIAL` lookups a row, each four wide,
    /// made it `2^−78.4` a shard at `2^22`, past the `2^−79` a channel kept.
    /// Counted from one wrong tuple (§12.1 there) it is `2^−103.0` at `2^22`,
    /// and no soundness figure needs the cap. It stays: it costs nothing, a
    /// call's fewer than `2^20` ops fitting one shard at it and a node's
    /// `RX_CHAL` rows, six or seven a challenge, being far fewer; and should
    /// §12.1's argument fail its review, it keeps `RX_CHAL` at `2^−82.4` a
    /// shard under the pairs count.
    pub const RX_CHAL_MAX_HEIGHT: u32 = 1 << 20;

    /// The one height [`ADD_SUB_LUI_AUIPC`] has its **compact form** at, below
    /// the `TIMESTAMP` floor of `2^20` that closes every other height under
    /// `2^20` to the instruction families (`docs/spec/add-sub.md` §6): each
    /// gap is two `RANGE16` chunks, and the channels are `RANGE16` and
    /// `DECODER`. `constraints::family_circuit` builds it here and at no
    /// other height, and derivation refuses `addiw`, `addw` and `subw` where
    /// the family's height is this one (`docs/spec/program.md` §5).
    pub const ADD_SUB_COMPACT_HEIGHT: u32 = 1 << 16;

    /// The default trace height of every family, indexed by `FamilyId`: the
    /// **standard heights** (`docs/spec/circuits.md` §1.1), one a family for
    /// every guest, so that `ProgramParams::defaults()` builds a guest a
    /// deployment's recursion verifies whatever its mix of families. The
    /// native prover and verifier take any height of the menu; a deployment's
    /// leaves hold one verifier a family, at its height here.
    ///
    /// **No execution family defaults below `2^20`.** A circuit carrying a
    /// timestamp gap obligation needs `lookup_channel::BITS[TIMESTAMP] = 19`
    /// variables (`docs/spec/lookup.md` §3), and `2^20` is the first height
    /// of [`HEIGHT_MENU`] that has them, so it is the floor for every family
    /// that runs cycles, but for `ADD_SUB_LUI_AUIPC`'s compact form at
    /// [`ADD_SUB_COMPACT_HEIGHT`], which has no timestamp obligation and is
    /// chosen, never defaulted. And none defaults above it: a block pays a
    /// whole shard of each family it runs, and its costliest supported shard
    /// sizes every block slot.
    ///
    /// **The window height is `2^18`**, one for `INIT_TEARDOWN`,
    /// `ZERO_WINDOWS` and `ADVICE_WINDOWS`: window 0 is then the first MiB,
    /// which holds an image's file bytes from `RAM_ORIGIN` up to 960 KiB.
    ///
    /// The `RX` families have no standard height: no app guest is meant to
    /// declare `RX_RUN`, and a node's heights are its class's. Theirs here
    /// are their channels' floors.
    pub const DEFAULT_HEIGHTS: [u32; COUNT as usize] = [
        1 << 20, // ADD_SUB_LUI_AUIPC
        1 << 20, // JUMP_BRANCH_SLT
        1 << 20, // BITWISE
        1 << 20, // MUL_DIV
        1 << 20, // MEM_WORD
        1 << 20, // MEM_SUBWORD
        1 << 20, // ATOMICS
        1 << 18, // INIT_TEARDOWN, the window height
        1 << 18, // ZERO_WINDOWS, at the window height
        1 << 12, // PUBLIC_INPUT, and it is the only admissible one
        1 << 12, // PUBLIC_OUTPUT, likewise
        1 << 18, // ADVICE_WINDOWS, at the window height
        1 << 16, // POSEIDON2, the floor of its RANGE16 channel
        1 << 16, // POSEIDON2_ROUNDS
        1 << 16, // MUL_DIV_U256, likewise
        0,       // 15, retired
        0,       // 16, retired
        0,       // 17, retired
        0,       // 18, retired
        0,       // 19, retired
        0,       // 20, retired
        1 << 16, // FALCON, the floor of its RANGE16 channel
        1 << 16, // FALCON_SPLIT, likewise
        1 << 16, // FALCON_PRODUCT, likewise
        1 << 16, // FALCON_SAMPLE, likewise
        1 << 16, // FALCON_DECODE, likewise
        1 << 16, // MPT, likewise
        1 << 16, // MPT_NODES, likewise
        1 << 16, // MPT_ROUNDS, likewise: its op's bound
        1 << 16, // RX_IO, the floor of its RANGE16 channel
        1 << 16, // RX_ARITH, likewise
        1 << 16, // RX_CHAL, likewise, and at most RX_CHAL_MAX_HEIGHT
        1 << 16, // RX_ROUNDS, likewise
    ];

    /// The default `bytecode_size_words`: `2^20` words, a 4 MiB ceiling on the
    /// span from `RAM_ORIGIN` to the last file-backed byte of the image.
    pub const DEFAULT_BYTECODE_SIZE_WORDS: u32 = 1 << 20;

    /// The version of the decoded-table construction. Absorbed first into the
    /// program-identity sponge. Changing it re-registers every program.
    pub const CODE_VERSION: u32 = 1;
}

/// The bit positions of `family_extra_mask`, per family. A bit position is
/// never reassigned (`docs/spec/program.md` §6).
///
/// Every live row's mask is **one-hot**: exactly one bit is set, naming the
/// row's kind, which is its mnemonic — except the add/sub/lui/auipc family's
/// bit 0, the *system* row kind shared by `ecall`, `ebreak` and `fence`, whose
/// rows tell the three apart by the `imm` codes in [`system_code`]. A circuit
/// unpacks the mask into selector bits, and one-hotness then comes from the
/// decoded table's domain rather than from a constraint.
///
/// Within a family the bits are in canonical ascending order: ascending
/// `(opcode, funct3, funct7)` of the encoding, `funct5` for the atomics. The
/// system kind is pinned to bit 0 ahead of that order. The 64-bit-only forms
/// follow the forms they extend.
///
/// Bit [`IMM_NEGATIVE`] is the row's immediate's sign, not a kind.
pub mod extra_mask {
    /// The bit a live row sets when its immediate is negative: the instruction
    /// uses the 64-bit sign extension of the table's `imm` word, whose high
    /// word is `2^32 − 1` times this bit (`docs/spec/program.md` §6).
    pub const IMM_NEGATIVE: u32 = 31;

    /// `family::ADD_SUB_LUI_AUIPC`.
    pub mod add_sub_lui_auipc {
        pub const SYSTEM: u32 = 0;
        pub const ADDI: u32 = 1;
        pub const AUIPC: u32 = 2;
        pub const ADD: u32 = 3;
        pub const SUB: u32 = 4;
        pub const LUI: u32 = 5;
        pub const ADDIW: u32 = 6;
        pub const ADDW: u32 = 7;
        pub const SUBW: u32 = 8;
    }

    /// `family::JUMP_BRANCH_SLT`.
    pub mod jump_branch_slt {
        pub const SLTI: u32 = 0;
        pub const SLTIU: u32 = 1;
        pub const SLT: u32 = 2;
        pub const SLTU: u32 = 3;
        pub const BEQ: u32 = 4;
        pub const BNE: u32 = 5;
        pub const BLT: u32 = 6;
        pub const BGE: u32 = 7;
        pub const BLTU: u32 = 8;
        pub const BGEU: u32 = 9;
        pub const JALR: u32 = 10;
        pub const JAL: u32 = 11;
    }

    /// `family::BITWISE`.
    pub mod bitwise {
        pub const XORI: u32 = 0;
        pub const ORI: u32 = 1;
        pub const ANDI: u32 = 2;
        pub const XOR: u32 = 3;
        pub const OR: u32 = 4;
        pub const AND: u32 = 5;
    }

    /// `family::MUL_DIV`.
    pub mod mul_div {
        pub const MUL: u32 = 0;
        pub const MULH: u32 = 1;
        pub const MULHSU: u32 = 2;
        pub const MULHU: u32 = 3;
        pub const DIV: u32 = 4;
        pub const DIVU: u32 = 5;
        pub const REM: u32 = 6;
        pub const REMU: u32 = 7;
        pub const MULW: u32 = 8;
        pub const DIVW: u32 = 9;
        pub const DIVUW: u32 = 10;
        pub const REMW: u32 = 11;
        pub const REMUW: u32 = 12;
        pub const SLLI: u32 = 13;
        pub const SRLI: u32 = 14;
        pub const SRAI: u32 = 15;
        pub const SLLIW: u32 = 16;
        pub const SRLIW: u32 = 17;
        pub const SRAIW: u32 = 18;
        pub const SLL: u32 = 19;
        pub const SRL: u32 = 20;
        pub const SRA: u32 = 21;
        pub const SLLW: u32 = 22;
        pub const SRLW: u32 = 23;
        pub const SRAW: u32 = 24;
    }

    /// `family::MEM_WORD`.
    pub mod mem_word {
        pub const LW: u32 = 0;
        pub const SW: u32 = 1;
        pub const LD: u32 = 2;
        pub const SD: u32 = 3;
        pub const LWU: u32 = 4;
    }

    /// `family::MEM_SUBWORD`.
    pub mod mem_subword {
        pub const LB: u32 = 0;
        pub const LH: u32 = 1;
        pub const LBU: u32 = 2;
        pub const LHU: u32 = 3;
        pub const SB: u32 = 4;
        pub const SH: u32 = 5;
    }

    /// `family::ATOMICS`, ascending `funct5`, the `.w` forms and then the `.d`
    /// ones in the same order, bit `k + DOUBLE` being bit `k`'s `.d` form. `aq`
    /// and `rl` are not recorded: on a single hart they order nothing.
    pub mod atomics {
        pub const AMOADD_W: u32 = 0;
        pub const AMOSWAP_W: u32 = 1;
        pub const LR_W: u32 = 2;
        pub const SC_W: u32 = 3;
        pub const AMOXOR_W: u32 = 4;
        pub const AMOOR_W: u32 = 5;
        pub const AMOAND_W: u32 = 6;
        pub const AMOMIN_W: u32 = 7;
        pub const AMOMAX_W: u32 = 8;
        pub const AMOMINU_W: u32 = 9;
        pub const AMOMAXU_W: u32 = 10;
        /// How far a `.d` form's bit sits above its `.w` form's.
        pub const DOUBLE: u32 = 11;
        pub const AMOADD_D: u32 = AMOADD_W + DOUBLE;
        pub const AMOSWAP_D: u32 = AMOSWAP_W + DOUBLE;
        pub const LR_D: u32 = LR_W + DOUBLE;
        pub const SC_D: u32 = SC_W + DOUBLE;
        pub const AMOXOR_D: u32 = AMOXOR_W + DOUBLE;
        pub const AMOOR_D: u32 = AMOOR_W + DOUBLE;
        pub const AMOAND_D: u32 = AMOAND_W + DOUBLE;
        pub const AMOMIN_D: u32 = AMOMIN_W + DOUBLE;
        pub const AMOMAX_D: u32 = AMOMAX_W + DOUBLE;
        pub const AMOMINU_D: u32 = AMOMINU_W + DOUBLE;
        pub const AMOMAXU_D: u32 = AMOMAXU_W + DOUBLE;
    }

    /// The `imm` of a system row, which is how its one mask bit tells its
    /// three instructions apart. `ECALL` and `EBREAK` are their encodings'
    /// own `funct12`; `FENCE` is every fence, whatever its `pred`, `succ` and
    /// `fm`, because on one hart every fence is a no-op.
    pub mod system_code {
        pub const ECALL: u32 = 0;
        pub const EBREAK: u32 = 1;
        pub const FENCE: u32 = 2;
    }
}

/// The guest memory map.
///
/// RAM is the one region a program is loaded into. `crates/guest-sdk/apogee.ld`
/// states the same two numbers for the linker, and
/// `crates/constants/tests/memory.rs` holds it to these.
///
/// `crates/loader` refuses a `PT_LOAD` segment that does not lie inside this
/// window. Outside it a guest reaches only the two public windows and the
/// advice region, none of which is in the ELF, so a program that wants to be
/// loaded there is not a program this VM can run — and enforcing it also
/// bounds what a hostile ELF can make the loader allocate.
pub mod guest_memory {
    /// First addressable byte, and where `_start` is placed.
    pub const RAM_ORIGIN: u32 = 0x0001_0000;

    /// Length of the region. `RAM_ORIGIN + RAM_LENGTH` is the initial `sp`,
    /// and lands on `0x8000_0000` — a window of just under 2 GiB.
    pub const RAM_LENGTH: u32 = 0x7FFF_0000;

    /// The top of RAM the stack keeps for itself. guest-sdk's
    /// allocator never hands out a block reaching into the last
    /// `STACK_RESERVE` bytes below `RAM_ORIGIN + RAM_LENGTH`, nor one above
    /// the live `sp`. 8 MiB: a native main thread's default stack on Linux and
    /// macOS, so a program whose call depth fits on the host fits here. Not
    /// part of the linker's map — `apogee.ld` has no symbol for it — but a
    /// number the SDK and its documents agree on.
    pub const STACK_RESERVE: u32 = 0x0080_0000;

    /// First byte of the **public input** window: the verifier-known input a
    /// statement is about (`docs/spec/public-values.md` §2).
    ///
    /// No RAM window family initializes an address in `[0, RAM_ORIGIN)`:
    /// `INIT_TEARDOWN` masks RAM window 0's rows below `2^14` with
    /// `V[ram_live]` and `ZERO_WINDOWS` never claims window 0
    /// (`docs/spec/memory.md` §3.3). The two public windows claim the
    /// **whole** of that range above `0x8000` — `2^12` words each, ending
    /// flush against `RAM_ORIGIN` — which is what makes that height the
    /// ceiling, and `[0, 0x8000)` stays a hole: a null dereference is a read
    /// of a tuple nothing wrote, and cannot balance.
    ///
    /// The address is not a free choice either. A window's first address is
    /// `4 * height * window`, so at [`family::PUBLIC_WINDOW_HEIGHT`] this is
    /// exactly window [`family::PUBLIC_INPUT_WINDOW`], and the address-space
    /// tag stays [`address_space::RAM`]. That is what keeps the three
    /// memory-op families' address decomposition, their load path and their
    /// store path untouched: to `mem_word` a public value is an ordinary RAM
    /// word.
    pub const PUBLIC_INPUT_ORIGIN: u32 = 0x0000_8000;

    /// First byte of the **public output** window — the journal — the next
    /// window up from [`PUBLIC_INPUT_ORIGIN`].
    ///
    /// At [`family::PUBLIC_WINDOW_HEIGHT`] = `2^12` the pair is windows 2 and
    /// 3 and ends flush against [`RAM_ORIGIN`]: the range below `RAM_ORIGIN`
    /// holds exactly two public windows and no more.
    pub const PUBLIC_OUTPUT_ORIGIN: u32 = 0x0000_C000;

    /// Bytes in each public window: `4 * family::PUBLIC_WINDOW_HEIGHT`.
    pub const PUBLIC_WINDOW_BYTES: u32 = 4 * crate::family::PUBLIC_WINDOW_HEIGHT;

    /// How many payload bytes a public window carries.
    ///
    /// Word 0 of each window is the payload's **byte length**, which is what
    /// makes a proof bind a byte string rather than merely its zero-padded
    /// word vector: without it `[1, 2, 3]` and `[1, 2, 3, 0]` fill the same
    /// window and a prover picks whichever suits it
    /// (`docs/spec/public-values.md` §3).
    pub const PUBLIC_PAYLOAD_BYTES: u32 = PUBLIC_WINDOW_BYTES - 4;

    /// First byte of the **advice** region: prover-supplied witness data,
    /// read with ordinary loads (`docs/spec/public-values.md` §6).
    ///
    /// It sits above RAM rather than inside it, so it competes with no heap
    /// and no stack. The address-space tag is [`address_space::RAM`] here
    /// too: what makes an advice word advice is that its window family's init
    /// column is bound to nothing, not a tag a load would have to name.
    pub const ADVICE_ORIGIN: u32 = 0x8000_0000;

    /// Words the advice region spans: `[ADVICE_ORIGIN, 2^32)`, 2 GiB.
    pub const ADVICE_WORDS: u32 = 1 << 29;
}

/// The guest ecall ABI: its numbers, in one place.
///
/// **A number is assigned once.** A program's identity binds its ABI, and
/// redefining a number does not fail loudly — it quietly makes an old program
/// compute something else — so numbers here are never reused, exactly like
/// `transcript_tags`. A *retired* number is struck out and never reassigned:
/// **63 and 64**, POSIX `read` and `write`, **0x0507 and 0x0508**, a
/// keccak-f round and four SHA-256 rounds, **0x0512**, a Merkle path's root,
/// and **0x0513**, a Keccak-f[1600] permutation, are retired
/// (`docs/spec/ecall-abi.md` §3).
///
/// An ecall carries its number in `a7`, its arguments in `a0`-`a5` and its
/// result in `a0`, with errors as a negated errno. **An Apogee guest is an
/// Apogee-SDK program, not a Linux one**: it has no file descriptors, no
/// streams and no I/O syscall at all. Its public input, its advice and its
/// journal are *memory the proof system binds* — ordinary loads and stores
/// against three fixed regions (`docs/spec/public-values.md`) — so the only
/// ecalls a guest issues are [`EXIT`] and the delegation calls, which are
/// exactly the provable ones. `docs/spec/ecall-abi.md` specifies the table.
pub mod ecall {
    /// Terminate. `a0` is the exit status; a nonzero status is a failed
    /// execution, which the executor reports and the prover and the verifier
    /// refuse: only an execution that exits 0 has a proof.
    ///
    /// The only ecall a guest may issue besides the delegation calls. Its
    /// number is 93, and nothing downstream reads any meaning into the value.
    pub const EXIT: u32 = 93;

    /// A delegation call: the Poseidon2-A64-C5 permutation of the 16 lanes at
    /// `a0`, each two little-endian words, in place (`docs/spec/precompiles.md`
    /// §3). `a0` is preserved.
    pub const POSEIDON2: u32 = 0x0510;

    /// A delegation call: the 256-bit words `a`, `b`, `d` at `a0`, eight
    /// little-endian words each, become `floor(a·b/d)`, `a·b mod d`, `d`
    /// (`docs/spec/precompiles.md` §4). The caller owes `d ≠ 0` and a quotient
    /// below `2^256`; an executor refuses either. `a0` is preserved.
    pub const MUL_DIV_U256: u32 = 0x0511;

    /// A delegation call: the Falcon-512 lattice check on the five-word frame
    /// at `a0` (`delegation::falcon`). Words 0–2 are the addresses of `h`,
    /// `s2` and `c`, 512 `u16` coefficients each, every one read mod `q`;
    /// words 3 and 4 become `‖s1‖²`'s low and high words, `s1 = (c − s2·h)
    /// mod (q, x^512 + 1)` centered to `[−6144, 6144]`. The frame lies below
    /// `guest_memory::ADVICE_ORIGIN`; the arrays are word-aligned, disjoint
    /// from each other and the frame, anywhere a load reaches. `a0` is
    /// preserved.
    pub const FALCON512: u32 = 0x0514;

    /// A delegation call: the 16-word frame at `a0`, eight lanes of two
    /// little-endian words, each below `808·q^4`, rewritten in place as each
    /// lane's four base-`q` digits, `u16` coefficients
    /// (`delegation::falcon_sample`). A lane at or above the bound is refused.
    /// The frame lies below `guest_memory::ADVICE_ORIGIN`. `a0` is preserved.
    pub const FALCON512_SAMPLE: u32 = 0x0515;

    /// A delegation call: the Falcon-512 encoding the four-word frame at `a0`
    /// names decoded into 512 coefficients mod `q` at its destination — a
    /// public key's or a signature's `s2`, `‖s2‖²` and where the stream ended
    /// written back (`delegation::falcon_decode`). A malformed encoding is
    /// refused. The frame lies below `guest_memory::ADVICE_ORIGIN`. `a0` is
    /// preserved.
    pub const FALCON512_DECODE: u32 = 0x0516;

    /// A delegation call: the root of the op program the 18-word frame at
    /// `a0` names, its ops' address and count, written over words 2–17 as 8
    /// canonical lanes, two little-endian words each (`delegation::mpt`). A
    /// program the circuit cannot prove is refused. The frame lies below
    /// `guest_memory::ADVICE_ORIGIN`; the ops and their blocks may be
    /// anywhere a load reaches. `a0` is preserved.
    pub const MPT_ROOT: u32 = 0x0517;

    /// A delegation call, the recursion coprocessor's, for a node program
    /// only: the four-word frame at `a0` (`delegation::rx`) names a program of
    /// the image's section `delegation::rx::SECTION` by its first op and its
    /// op count, and a data pointer, and the call runs that straight-line
    /// program over `Fp2`, the transcript built in (`docs/spec/rx.md`). The
    /// frame lies below `guest_memory::ADVICE_ORIGIN`. `a0` is preserved.
    ///
    /// The emulator runs the call but for a challenge's `PICK` and `CHECK`;
    /// its families are rows of `delegation::TYPES`, and no circuit proves
    /// them yet.
    pub const RX_RUN: u32 = 0x0518;

    /// Linux `ENOSYS`. Every number but [`EXIT`] and the delegation calls
    /// returns `-ENOSYS` in `a0`: a number nobody has assigned, or a retired
    /// one (`docs/spec/ecall-abi.md` §4). Such a call executes and cannot be
    /// proved.
    pub const ENOSYS: u32 = 38;
}

/// The memory argument's address spaces (`docs/spec/execution-trace.md` §2).
///
/// A memory query names one of these, and the tag is the `AS` term of the
/// compressed tuple `gamma_M + AS + alpha_addr*ADDR + ...`. The tags are
/// nonzero on purpose: `(REG, x0, ts 0, value 0)` is a real initial tuple, and
/// with `REG = 0` it would be the all-zero tuple — the same reason the decoded
/// tables pad with `MINUS_ONE` rather than 0. A tag is never reassigned: **6**,
/// a Merkle path's, and **7**, a Keccak-f[1600] call's, are retired.
pub mod address_space {
    /// The 32 registers. A query's address is the register index, `0..32`,
    /// and its value a 64-bit register as two words: the one space whose tuples
    /// carry a high word (`docs/spec/memory.md` §1).
    pub const REG: u8 = 1;
    /// Guest RAM, word-granular. A query's address is the byte address of the
    /// 4-aligned word, so always a multiple of 4.
    pub const RAM: u8 = 2;
    /// The program counter: one address, `0`. Every cycle reads `pc` and
    /// writes `next_pc` here.
    pub const PC: u8 = 3;
    /// The delegation anchors: a delegation ecall row writes `(DELEGATION,
    /// a0, cycle, a7)` and the frame row of the family its number names reads
    /// it, pairing the two one to one (`docs/spec/precompiles.md` §2). Nothing
    /// else reaches it.
    pub const DELEGATION: u8 = 4;
    /// The Poseidon2 state between rows: lane pair `j` of the call at `cycle`,
    /// at boundary `b`, is the tuple `(POSEIDON2, cycle, 8b + j, lane 2j,
    /// lane 2j + 1)` (`docs/spec/precompiles.md` §3).
    pub const POSEIDON2: u8 = 5;
    /// A Falcon-512 call's state between rows: a chain's control at stamp
    /// `σ` is the tuple `(FALCON, cycle, σ, ptr, acc)`, and a split row's
    /// residue pair `r` is `(FALCON, 64·cycle + 17P + j, r, rr_0, rr_1)`
    /// (`constraints::falcon`).
    pub const FALCON: u8 = 8;
    /// A `FALCON512_DECODE` call's rows chained: row `r`'s state is four
    /// tuples `(FALCON_DECODE, cycle, 4r + j, x, y)`, `j < 4`
    /// (`constraints::falcon_decode`).
    pub const FALCON_DECODE: u8 = 9;
    /// An `MPT_ROOT` call's op program between rows: op `i` owns the
    /// timestamps `256i + 16b + slot`, boundaries `b ≤ 16` of 16 slots, its
    /// boundary 16 op `i + 1`'s 0, each a tuple `(MPT, cycle, ts, x, y)`. At
    /// boundary 0 slots 0–3 are the raw lane pairs of the value entering the
    /// op, slot 8 its control `(op_ptr, pending)`, `pending` what lane 0 adds,
    /// and slots 12–15 its park; boundaries 1–15 are a hash op's permutation
    /// states and 16 its output (`constraints::mpt`).
    pub const MPT: u8 = 10;
    /// An `RX_RUN` call's program between its rows: op `i` owns the
    /// timestamps `[K·i, K·(i + 1))`, `K` `delegation::rx::K`, each a tuple
    /// `(RX, cycle, ts, x, y)`: a challenge's sums at `K·i + 1 … 4`, the lane
    /// slots at `K·i + 8 + j`, the permutation's boundaries at `K·i + 16b + m`
    /// and the squeezed lanes at `K·i + 272 + j` (`docs/spec/rx.md` §4.2).
    pub const RX: u8 = 11;
    /// An `RX_RUN` call's controls: the control `(rpc, dp)` entering op `i`
    /// is the tuple `(RX_CONTROL, cycle, K·i, rpc, dp)`, a space of its own
    /// so that a control meets only controls, whatever stamp a row claims
    /// (`docs/spec/rx.md` §4.2).
    pub const RX_CONTROL: u8 = 12;
}

/// The memory argument's clock and its own numbers.
///
/// Cycle `c` occupies timestamps `TS_STEP * c + delta` for the four in-cycle
/// slots `delta` in `0..TS_STEP`. Timestamp 0 is the initial write of every
/// address, so the first executed cycle is **cycle 1**: a cycle-0 pc query
/// would write at timestamp 0 and could not strictly follow the initial write
/// it reads. Every timestamp is below `2^TS_BITS`.
///
/// `docs/spec/execution-trace.md` §1 specifies the clock and
/// `docs/spec/memory.md` the rest.
pub mod memory {
    /// Timestamps per cycle, one per in-cycle slot.
    pub const TS_STEP: u64 = 4;
    /// The width of a timestamp, in bits.
    pub const TS_BITS: u32 = 38;

    /// The halting sentinel: the `next_pc` an exit row writes, and the pc's
    /// final value the verifier fixes. Odd, so no instruction's `next_pc` can
    /// be it, and below `guest_memory::RAM_ORIGIN`, so no decoded-table row
    /// claims it. `docs/spec/memory.md` §5.
    pub const HALT_PC: u32 = 1;

    /// A memory tuple's parts, in order: `AS`, added unweighted; then `ADDR`,
    /// `TS`, `VAL` and `VAL_HI`, weighted by `α_addr`, `α_ts`, `α_val` and
    /// `α_hi`. `VAL_HI` is a register's high word, absent from a `RAM` or `PC`
    /// tuple. `docs/spec/memory.md` §1.
    pub const PART_AS: usize = 0;
    /// The tuple's address part.
    pub const PART_ADDR: usize = 1;
    /// The tuple's timestamp part.
    pub const PART_TS: usize = 2;
    /// The tuple's value part.
    pub const PART_VAL: usize = 3;
    /// The tuple's high-word part: a register's bits 32–63.
    pub const PART_VAL_HI: usize = 4;

    /// The output-map position of every memory artifact's read root: the
    /// product of its read tuples. `docs/spec/memory.md` §1.
    pub const READ_ROOT: usize = 0;
    /// The output-map position of every memory artifact's write root.
    pub const WRITE_ROOT: usize = 1;

    /// Window 0's rows `y < 2^RAM_LIVE_BIT` lie below `RAM_ORIGIN`, which is
    /// `4 << RAM_LIVE_BIT`, and `ram_live` masks them. `docs/spec/memory.md`
    /// §3.1 and §3.3.
    pub const RAM_LIVE_BIT: u32 = 14;
}

/// The delegation ABI: an ecall that hands a fixed-width frame of RAM words to
/// a circuit other than the CPU's (`docs/spec/precompiles.md`).
///
/// The ecall is one cycle of `ADD_SUB_LUI_AUIPC`, `a7` the number and `a0`
/// the frame's word-aligned base, which the call preserves. The work is one
/// **invocation**: a row of the number's frame family, which reads and writes
/// every frame word at the requesting cycle's timestamp plus [`FRAME_DELTA`],
/// and the rows a family expanding it adds. A delegation family claims no pc,
/// so a guest **declares** what it links: each SDK shim emits a record, its
/// ecall number, in the ELF section [`SECTION`], and `program` puts exactly the
/// declared families in the `VmConfig`.
///
/// [`TYPES`] is the registry. A new delegation is a row here and one arm each
/// in `constraints::family_circuit` (its circuit, over
/// `constraints::delegation`'s frame), `emulator`'s `frame_function` (the
/// function), `prover`'s `family_fill` (its witness) and a `guest_sdk` shim
/// (the record and the call). `FALCON512`, `FALCON512_DECODE` and
/// `MPT_ROOT`, whose calls read RAM beyond their frames, are the emulator's
/// `falcon512`, `falcon512_decode` and `mpt_root` instead of frame functions,
/// and `RX_RUN`, whose ops store into RAM, is its `rx_run`
/// (`docs/spec/rx.md`).
pub mod delegation {
    use super::{ecall, family};

    /// The in-cycle slot of every frame access an invocation makes: 0.
    /// `(RAM, 0)` is a pair no query of `constraints::memory`'s frame holds.
    pub const FRAME_DELTA: u64 = 0;

    /// The ELF section of the declaration records, each the declared ecall
    /// number as a little-endian `u32`. A shim's record is an input section
    /// `.apogee.delegations.<name>` of its own, which `apogee.ld` gathers here
    /// and `loader::load_elf` reads by this name, never by content.
    pub const SECTION: &str = ".apogee.delegations";

    /// What one entry of a delegation family's buffer is.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Per {
        /// One call: its frame's words, and for an [`ecall::MPT_ROOT`] call
        /// the [`mpt::CALL_CARRY`] values beside them.
        Call,
        /// One [`ecall::FALCON512`] call's three arrays, [`falcon::ARRAYS`]
        /// words in [`falcon::CHAINS`] order: chain `P`'s word `i` is entry
        /// word `ARRAY·P + i`, at the address frame word `CHAINS[P]` holds
        /// plus `4i`, accessed at the call's timestamp like a frame's and
        /// written back unchanged. Its base is its first word's, `s2`'s
        /// array. It carries nothing: every row of it is a function of its
        /// words.
        Arrays,
        /// One [`ecall::FALCON512_DECODE`] call, [`falcon_decode::WORDS`]
        /// words: its frame's, then the [`falcon_decode::OUTPUT`] words it
        /// writes, then the source words it reads in order, each written back
        /// unchanged, the slots past the last absent. All at the call's
        /// timestamp like a frame's. It carries nothing: a call's rows divide
        /// every height, so no call splits across shards.
        Decode,
        /// One op of an [`ecall::MPT_ROOT`] program, [`mpt::OP_WORDS`] words:
        /// its info and arg at `op_ptr`, then its block's [`mpt::BLOCK`] words
        /// at `arg`, or for a JOIN, which reads no block, the slots absent.
        /// All at the call's timestamp like a frame's and written back
        /// unchanged; the [`mpt::CARRY`] values beside them.
        Op,
        /// A hash op's [`Per::Op`] entry, words and carry alike: a SIB's or a
        /// JOIN's, never a LOAD's.
        Hash,
        /// One `RX_IO` entry of an [`ecall::RX_RUN`] call, [`rx::IO_WORDS`]
        /// words: the call's frame, its [`rx::FRAME`] words, or an IO op's
        /// lanes, word `w` at the op's address plus `4w`, written back or
        /// stored at the call's timestamp, the slots it does not access
        /// absent. Its carry is what its row starts from that no word gives,
        /// an op's state `X` and its port lanes (`docs/spec/rx.md` §7).
        RxIo,
        /// One op of an [`ecall::RX_RUN`] program, of the family its record
        /// names, `RX_ARITH` or `RX_CHAL`. No words: it reads no RAM, and its
        /// carry is all its row starts from (`docs/spec/rx.md` §7).
        RxOp,
        /// One permutation of an [`ecall::RX_RUN`] program, a permuting op's:
        /// an `RX_IO` op's under `perm`, or a `CHECK`'s. No words; its carry
        /// is the permutation's input `u` (`docs/spec/rx.md` §7).
        RxPermutation,
    }

    /// [`ecall::RX_RUN`]'s frame, by word, and its programs: straight-line
    /// programs over `Fp2` in the ELF section [`rx::SECTION`], each op a
    /// record of [`rx::RECORD`] `u64`s, run from the op the frame names
    /// (`docs/spec/rx.md` §3.1, §4.1).
    pub mod rx {
        /// `rpc_0`, the rpc of op 0: its record's index in [`SECTION`], the
        /// programs concatenated.
        pub const PROG: usize = 0;
        /// `n`, the ops the call runs, below [`MAX_OPS`]; 0 runs nothing.
        pub const COUNT: usize = 1;
        /// `dp`, the data pointer an op's RAM lanes are at unless it
        /// addresses them absolutely (`abs`).
        pub const DATA: usize = 2;
        /// 0, which the frame row holds it to, so that a frame the executor
        /// refuses has no witness.
        pub const ZERO: usize = 3;
        /// The frame's words, its lanes 0 and 1, each read and written back
        /// unchanged.
        pub const FRAME: usize = 4;
        /// A call's op count is below this, `n < 2^20`, so op `i`'s stamp
        /// `K·i` is below `2^29`.
        pub const MAX_OPS: u32 = 1 << 20;
        /// The timestamps an op owns in the `RX` and `RX_CONTROL` spaces: op
        /// `i` the stamp `K·i` and its slots above it, every one below `K`.
        pub const K: u32 = 512;
        /// Op `i`'s challenge sums in, in `RX`: pair `r` at `K·i + SUMS + r`,
        /// `r < 4` (`docs/spec/rx.md` §4.2).
        pub const SUMS: u64 = 1;
        /// Op `i`'s lane slot `j`, a port: `K·i + LANE + j`, `j < 8`.
        pub const LANE: u64 = 8;
        /// Op `i`'s output state, its permutation's boundary 16: pair `m` at
        /// `K·i + OUTPUT + m`.
        pub const OUTPUT: u64 = 256;
        /// Op `i`'s squeezed lane `j`, a port: `K·i + SQUEEZE + j`, past the
        /// output state's eight pairs.
        pub const SQUEEZE: u64 = 272;
        const _: () =
            assert!(SUMS + 4 <= LANE && OUTPUT + 16 == SQUEEZE && SQUEEZE + 8 <= K as u64);
        /// An `RX_IO` entry's words: an IO op's eight lanes, two words each,
        /// or the call's frame in the first [`FRAME`].
        pub const IO_WORDS: usize = 16;
        /// The ELF section of the programs: a `u32` count `m`, then `m`
        /// programs, each a `u32` count `n` and `n` records, little-endian.
        /// `loader::load_elf` reads it by this name; it is not a loaded
        /// segment, so no op word is in RAM.
        pub const SECTION: &str = ".apogee.rx";
        /// A record's `u64`s: the family, 29, 30 or 31, then the op's fields
        /// in its program table's order, each a canonical `Fp`, the unused
        /// ones 0.
        pub const RECORD: usize = 7;

        /// `RX_IO`'s two masks, its program table's columns 1 and 2: the op's
        /// five bits lowest in `mask_a`, then each lane slot's [`io::LANE_BITS`]
        /// bits, slots 0–3 in `mask_a` from [`io::LANES_A`] and slots 4–7 in
        /// `mask_b` from bit 0 (`docs/spec/rx.md` §2.3, §5.2). A lane slot's
        /// bits are at its first plus the positions below [`io::LANE_BITS`].
        ///
        /// ```text
        /// mask_a = rd + 2·fresh + 4·perm + 8·keep + 16·abs + Σ_{j<4} 2^{5+11j}·L_j
        /// mask_b = Σ_{j<4} 2^{11j}·L_{4+j}
        /// L_j    = acc_j + 2·st_j + 4·pin_j + 8·xr_j + 16·xc_j + 32·ka_j + 64·kb_j
        ///          + 128·ar_j + 256·ac_j + 512·pout_j + 1024·sq_j
        /// ```
        pub mod io {
            /// `rd`: the op reads the output state of the op `prev` before it.
            pub const RD: u32 = 0;
            /// `fresh`: the op reads the transcript's initial state.
            pub const FRESH: u32 = 1;
            /// `perm`: the op's output state is `P(Y)`, sent to `RX_ROUNDS`.
            pub const PERM: u32 = 2;
            /// `keep`: the op's output state is `Y`.
            pub const KEEP: u32 = 3;
            /// `abs`: the op's RAM lanes are at `base`, not `base + dp`.
            pub const ABS: u32 = 4;
            /// Where lane slot 0's bits begin in `mask_a`.
            pub const LANES_A: u32 = 5;
            /// The lane slots `mask_a` holds, 0 to 3; `mask_b` holds the rest.
            pub const LANES_IN_A: usize = 4;
            /// The lane slots, `V_0 … V_7`.
            pub const LANES: usize = 8;
            /// A lane slot's bits.
            pub const LANE_BITS: u32 = 11;
            /// `acc_j`: the slot's RAM lane is accessed, its two words read
            /// and written back, a load where `st_j` is not set.
            pub const ACC: u32 = 0;
            /// `st_j`: the slot's value is stored into its RAM lane.
            pub const ST: u32 = 1;
            /// `pin_j`: the slot's value is read from port `s + 8 + j`.
            pub const PIN: u32 = 2;
            /// `xr_j`: the slot's value is `X_j`.
            pub const XR: u32 = 3;
            /// `xc_j`: the slot's value is `X_{8+j}`.
            pub const XC: u32 = 4;
            /// `ka_j`: the slot's value is the constant `ka`.
            pub const KA: u32 = 5;
            /// `kb_j`: the slot's value is the constant `kb`.
            pub const KB: u32 = 6;
            /// `ar_j`: `Y_j` is the slot's value.
            pub const AR: u32 = 7;
            /// `ac_j`: `Y_{8+j}` is the slot's value.
            pub const AC: u32 = 8;
            /// `pout_j`: the slot's value is written to port `s + 8 + j`.
            pub const POUT: u32 = 9;
            /// `sq_j`: `X_j` is written to port `s + 272 + j`.
            pub const SQ: u32 = 10;
        }

        /// `RX_ARITH`'s mask, its program table's column 1: one bit, the op's
        /// kind's (`docs/spec/rx.md` §2.2, §5.3). The circuit names `ASSERT_EQ`
        /// `eq` and `ASSERT_ZERO` `zero`.
        pub mod arith {
            pub const CONST: u32 = 0;
            pub const ADD: u32 = 1;
            pub const SUB: u32 = 2;
            pub const MUL: u32 = 3;
            pub const MULADD: u32 = 4;
            pub const INV: u32 = 5;
            pub const ASSERT_EQ: u32 = 6;
            pub const ASSERT_ZERO: u32 = 7;
            pub const RANGE: u32 = 8;
            pub const SPLIT: u32 = 9;
            pub const READ: u32 = 10;
            pub const IN1: u32 = 11;
            pub const IN2: u32 = 12;
            pub const OUT1: u32 = 13;
            pub const OUT2: u32 = 14;
            /// The kinds, so a mask is below `2^KINDS`.
            pub const KINDS: u32 = 15;
        }

        /// `RX_CHAL`'s mask, its program table's column 1
        /// (`docs/spec/rx.md` §2.4, §5.4):
        ///
        /// ```text
        /// mask = table + 2·pick + 4·k128 + 8·k64 + 16·first + 32·fam64 + Σ_{q<7} 2^{6+q}·bin_q + 2^13·dyn
        /// ```
        pub mod chal {
            /// `TABLE`: the op defines an entry of the call's challenge store.
            pub const TABLE: u32 = 0;
            /// `PICK`: up to [`SLOTS`] positions of one challenge.
            pub const PICK: u32 = 1;
            /// The `CHECK` of a `FAMILY_128` challenge.
            pub const K128: u32 = 2;
            /// The `CHECK` of a `FAMILY_64` challenge.
            pub const K64: u32 = 3;
            /// A challenge's first `PICK`.
            pub const FIRST: u32 = 4;
            /// A `PICK` of a `FAMILY_64` challenge.
            pub const FAM64: u32 = 5;
            /// Slot `q`'s `bin_q`, the slot used, is at `BIN + q`.
            pub const BIN: u32 = 6;
            /// A `PICK`'s slots: slot `q` is position `kb + q + 1`.
            pub const SLOTS: usize = 7;
            /// `dyn`: a `CHECK` in the **data mode**, its coordinate the lane
            /// at its lane slot [`COORDINATE`], which one earlier `OUT1` of
            /// its program writes, and its `i` 0 (`docs/spec/rx.md` §5.4).
            pub const DYN: u32 = BIN + SLOTS as u32;
            /// The lane slot a data `CHECK` reads its coordinate from: port
            /// `s + LANE + COORDINATE`, `s + 10`.
            pub const COORDINATE: u64 = 2;
            /// The mask's bits, so a mask is below `2^BITS`.
            pub const BITS: u32 = DYN + 1;
        }

        /// `RX_CHAL`'s binomial table, `RX_BINOMIAL`'s: rows
        /// `(key, b0, b1, b2)`, its setup columns after its program table,
        /// row 0 all zero and the entries ascending by key from row 1
        /// (`docs/spec/rx.md` §2.4, §4.3). The challenge families are
        /// `pcs-verify`'s `FAMILY_128` and `FAMILY_64`, by their positions.
        ///
        /// ```text
        /// key = tag + 4k + 2^8·c + 2^30·j      e′ = b0 + 2^32·b1 + 2^64·b2, b0 and b1 below 2^32
        /// tag 1, FAMILY_128   k ∈ [1, 31], c ∈ [0, 128), j = 0:        e = C(c, k)          e′ = e
        /// tag 2, FAMILY_64    k ∈ [1, 41], c ∈ [0, 64), j ∈ [0, 10]:   e = C(41,10)·C(c, k)
        ///                                                              + [j ≥ 1]·C(k − 1, j) e′ = 2^9·e
        /// ```
        pub mod binomial {
            /// The table's columns.
            pub const WIDTH: usize = 4;
            /// A `FAMILY_128` entry's tag; a `FAMILY_64` one's is one more,
            /// `1 + fam64`.
            pub const TAG_128: u64 = 1;
            /// A `FAMILY_64` entry's tag.
            pub const TAG_64: u64 = 2;
            /// The key's weight for the position's index `k`.
            pub const KEY_K: u64 = 4;
            /// The key's weight for the position `c`.
            pub const KEY_C: u64 = 1 << 8;
            /// The key's weight for the twos' count `j`.
            pub const KEY_J: u64 = 1 << 30;
            /// `FAMILY_128`'s positions, `s`, and its dimension.
            pub const POSITIONS_128: u32 = 31;
            pub const DIM_128: u32 = 128;
            /// `FAMILY_64`'s positions, `s`, its dimension and its twos.
            pub const POSITIONS_64: u32 = 41;
            pub const DIM_64: u32 = 64;
            pub const TWOS_64: u32 = 10;
            /// `e′ = 2^SCALE_64·e` for a `FAMILY_64` entry, `e′ = e` for a
            /// `FAMILY_128` one: `2^(s+δ−32)`, `δ` 0 and 1.
            pub const SCALE_64: u32 = 9;
            /// The rows: the zero row, then 3,968 `FAMILY_128` entries and
            /// 28,864 `FAMILY_64` ones.
            pub const ROWS: usize = 32_833;
        }
    }

    /// [`ecall::FALCON512`]'s frame, by word, and its arrays: the lattice
    /// check of Falcon-512 verification over `Z_q[x]/(x^N + 1)`.
    pub mod falcon {
        /// The modulus.
        pub const Q: u64 = 12289;
        /// A polynomial's coefficients.
        pub const N: usize = 512;
        /// The address of `h`, the public key.
        pub const H: usize = 0;
        /// The address of `s2`, the signature's half.
        pub const S2: usize = 1;
        /// The address of `c`, the hashed message.
        pub const C: usize = 2;
        /// `‖s1‖²`'s low word, written.
        pub const NORM_LO: usize = 3;
        /// `‖s1‖²`'s high word, below `2^16`, written.
        pub const NORM_HI: usize = 4;
        /// The frame's words.
        pub const FRAME: usize = 5;
        /// An array's words: coefficient `2i` is word `i`'s low halfword and
        /// `2i + 1` its high one.
        pub const ARRAY: usize = N / 2;
        /// The chains, in an arrays entry's order: `s2`, `h`, `c`, each the
        /// frame word holding its array's address.
        pub const CHAINS: [usize; 3] = [S2, H, C];
        /// An arrays entry's words, [`ARRAY`] a chain.
        pub const ARRAYS: usize = CHAINS.len() * ARRAY;
    }

    /// [`ecall::FALCON512_SAMPLE`]'s frame: HashToPoint's lanes, each
    /// rewritten in place as its four base-`q` digits.
    pub mod falcon_sample {
        /// The lanes a call converts: one permutation's rate.
        pub const LANES: usize = 8;
        /// The frame's words: lane `l` is words `2l` (low) and `2l + 1`.
        pub const FRAME: usize = 2 * LANES;
        /// The coefficients a lane becomes.
        pub const DIGITS: usize = 4;
    }

    /// [`ecall::FALCON512_DECODE`]'s frame and its entry: a Falcon-512
    /// encoding, MSB first, decoded into a polynomial of
    /// [`falcon::ARRAY`] words, coefficient `2i` word `i`'s low halfword.
    pub mod falcon_decode {
        /// The source's address, word-aligned: a key's `h` or a signature's
        /// compressed `s2`, its first byte.
        pub const SRC: usize = 0;
        /// The polynomial's address, word-aligned.
        pub const DST: usize = 1;
        /// Read: the mode, [`KEY`] or [`SIGNATURE`]. Written: `‖s2‖²`, 0 for
        /// a key.
        pub const MODE: usize = 2;
        /// Written: the stream's end, in bits from the source's first.
        pub const END: usize = 3;
        /// The frame's words.
        pub const FRAME: usize = 4;
        /// A public key's `h`: 512 fields of 14 bits, each below `q`, and no
        /// header.
        pub const KEY: u32 = 0;
        /// A signature's `s2`: 512 compressed coefficients, the bits after
        /// the last in its word zeros.
        pub const SIGNATURE: u32 = 1;
        /// A key's end: 512 fields of 14 bits, on a word.
        pub const KEY_END: u32 = 14 * super::falcon::N as u32;
        /// The most bits a signature's compressed `s2` takes: 625 bytes.
        pub const SIGNATURE_BITS: u32 = 8 * 625;
        /// The words a call writes: the polynomial.
        pub const OUTPUT: usize = super::falcon::ARRAY;
        /// The most source words a call reads, through the word holding the
        /// longest stream's last bit: a key's 224, a signature's at most 157.
        pub const SOURCE: usize = {
            let (key, signature) = (KEY_END.div_ceil(32), SIGNATURE_BITS.div_ceil(32));
            (if key > signature { key } else { signature }) as usize
        };
        /// An entry's words: the frame, the output, the source slots.
        pub const WORDS: usize = FRAME + OUTPUT + SOURCE;
        /// Coefficients a row.
        pub const SLOTS: usize = 4;
        /// Rows a call.
        pub const ROWS: usize = super::falcon::N / SLOTS;
    }

    /// [`ecall::MPT_ROOT`]'s frame, by word, and its op program: `n` ops of
    /// [`OP`] words, `(info, arg)`, evaluated in order over a value `cur`, 8
    /// lanes, from zero. A LOAD makes `cur` a block's lanes; a SIB or a JOIN
    /// makes it `F(l ‖ r) + l` with `d + 1` added to lane 0, `(l, r)` the
    /// value and the other child in the order `left` names, the other a block
    /// for a SIB and for a JOIN the value an earlier op parked, each park
    /// consumed once. The root is the last `cur`.
    pub mod mpt {
        /// The address of op 0, word-aligned: op `i` is at `OPS + 8i`.
        pub const OPS: usize = 0;
        /// The ops, `n`, from 1 to [`MAX_OPS`].
        pub const COUNT: usize = 1;
        /// Words `2..18`, written: the root, 8 lanes, two little-endian words
        /// each, canonical.
        pub const ROOT: usize = 2;
        /// The frame's words.
        pub const FRAME: usize = 18;
        /// An op's words: its info and its arg, a block's word-aligned
        /// address for a LOAD or a SIB and for a JOIN the index of the op
        /// whose park it consumes.
        pub const OP: usize = 2;
        /// A block's words: a digest's 8 lanes, two little-endian words each,
        /// read mod `p`.
        pub const BLOCK: usize = 16;
        /// An op entry's words: its own, then its block's.
        pub const OP_WORDS: usize = OP + BLOCK;
        /// The most ops a call takes.
        pub const MAX_OPS: u32 = 1 << 20;
        /// The longest key a table may have, in bytes.
        pub const MAX_KEY: usize = 64;
        /// The most bytes a leaf's key and value take together: 16 lanes of
        /// seven.
        pub const MAX_LEAF: usize = 112;
        /// The kind, an info word mod 4, that makes `cur` a block's lanes.
        pub const LOAD: u32 = 0;
        /// The kind that hashes `cur` with a block.
        pub const SIB: u32 = 1;
        /// The kind that hashes `cur` with a parked value.
        pub const JOIN: u32 = 2;
        /// An info word's park bit: the op parks the `cur` entering it.
        pub const PARK: u32 = 4;
        /// An info word's left bit: the other child is the left one.
        pub const LEFT: u32 = 8;
        /// Where an info word's depth `d` begins, its bits above the left
        /// bit.
        pub const DEPTH_SHIFT: u32 = 4;
        /// The depths an info word names: `d` below this, so every info word
        /// is below `2^13`.
        pub const DEPTH_BOUND: u32 = 512;
        /// The values an op entry carries: what its row starts from that none
        /// of its words gives, so that a shard may begin mid-call. Values
        /// `0..8` are the raw lanes of the `cur` entering the op, `8..16` its
        /// `pending`, what each lane adds to them, 16 the op's index, and
        /// `17..25` a JOIN's parked lanes as its park wrote them, with their
        /// `pending` added, zeros for any other op.
        pub const CARRY: usize = 25;
        /// The values a call entry carries: the last op's `pending`, which the
        /// frame row receives beside op `n`'s raw lanes and adds to the root's,
        /// and which no frame word gives apart from those lanes.
        pub const CALL_CARRY: usize = 8;
    }

    /// Every delegation family as `(family, ecall number, words an entry, rows
    /// an entry, what an entry is)`, ascending by family. A row is never
    /// reassigned.
    ///
    /// Each family of a number records every entry of its kind: a call's, a
    /// call's arrays, one per op of a call's program, or one per hash op; for
    /// `RX_RUN`, the call's and one per IO op, one per op of the family's own,
    /// or one per permutation. The first family of a number and a kind reads
    /// the entry's words from RAM: for a call, the number's **frame family**,
    /// whose row a call also reads the anchor through; for arrays,
    /// `FALCON_SPLIT`; for an op, `MPT_NODES`; for `RX_RUN`'s, `RX_IO`. A
    /// later one, a hash op's family, whose entries are some of its ops', and
    /// a family whose entries have no words, only expands the entry into rows
    /// of its own, reading its words, if any, from its buffer and no memory
    /// but its own address spaces.
    pub const TYPES: [(u32, u32, usize, u32, Per); 15] = [
        (family::POSEIDON2, ecall::POSEIDON2, 32, 1, Per::Call),
        (
            family::POSEIDON2_ROUNDS,
            ecall::POSEIDON2,
            32,
            16,
            Per::Call,
        ),
        (family::MUL_DIV_U256, ecall::MUL_DIV_U256, 24, 1, Per::Call),
        (
            family::FALCON,
            ecall::FALCON512,
            falcon::FRAME,
            1,
            Per::Call,
        ),
        (
            family::FALCON_SPLIT,
            ecall::FALCON512,
            falcon::ARRAYS,
            64,
            Per::Arrays,
        ),
        (
            family::FALCON_PRODUCT,
            ecall::FALCON512,
            falcon::ARRAYS,
            16,
            Per::Arrays,
        ),
        (
            family::FALCON_SAMPLE,
            ecall::FALCON512_SAMPLE,
            falcon_sample::FRAME,
            1,
            Per::Call,
        ),
        (
            family::FALCON_DECODE,
            ecall::FALCON512_DECODE,
            falcon_decode::WORDS,
            falcon_decode::ROWS as u32,
            Per::Decode,
        ),
        (family::MPT, ecall::MPT_ROOT, mpt::FRAME, 1, Per::Call),
        (
            family::MPT_NODES,
            ecall::MPT_ROOT,
            mpt::OP_WORDS,
            1,
            Per::Op,
        ),
        (
            family::MPT_ROUNDS,
            ecall::MPT_ROOT,
            mpt::OP_WORDS,
            16,
            Per::Hash,
        ),
        (family::RX_IO, ecall::RX_RUN, rx::IO_WORDS, 1, Per::RxIo),
        (family::RX_ARITH, ecall::RX_RUN, 0, 1, Per::RxOp),
        (family::RX_CHAL, ecall::RX_RUN, 0, 1, Per::RxOp),
        (family::RX_ROUNDS, ecall::RX_RUN, 0, 16, Per::RxPermutation),
    ];
}

/// A recursion node's numbers, `docs/spec/recursion.md`: the sizes of its
/// public input and journal (§1), the kinds its seals carry (§3.4) and the
/// phases its ledger's record names (§4.7). A node's programs hold them as
/// constants, so each is part of every node's identity. The node's transcript
/// tags are [`transcript_tags::ADMITTED`] to [`transcript_tags::CLAIM_MERGE`],
/// 36 to 41.
pub mod recursion {
    /// The most identities a node admits, and the slots its public input
    /// holds whatever its count: `count` identities, from 1 to `FAM_MAX`, then
    /// zero identities (§1.1).
    pub const FAM_MAX: usize = 16;

    /// A node's public input, `verifier_core::NodeInput`: `layer` and `count`,
    /// a `u32` each, then [`FAM_MAX`] identities of 8 lanes, 1,032 bytes
    /// (§1.1). Fixed, so `START` reads it at fixed offsets.
    pub const NODE_INPUT_BYTES: usize = 1032;

    /// A node's journal, `verifier_core::NodeJournal`: `layer`, `fam`, the
    /// setup claim `(ρ, s)`, `nblocks` and `nsegs`, the ends of its piece of
    /// the claims chain, `h_start` and `h_end`, and the open segments' chain,
    /// 636 bytes whatever the node verified (§1.2). Fixed, because a fixed
    /// `FINISH` writes it; its open segments travel beside the proof, and the
    /// claims under it with no node.
    pub const NODE_JOURNAL_BYTES: usize = 636;

    /// The most block claims a workload holds, `2^32 − 1`
    /// (`docs/spec/proof.md` §10.4, "Counts"; `docs/spec/orchestration.md`
    /// §4.6): so every count of blocks under a node, a journal's `nblocks`
    /// among them, fits a `u32`, and a sum of a join's at most `F` counts
    /// and `F` more is exact in the field. A workload holds at least one: an
    /// empty one has no final proof.
    pub const MAX_WORKLOAD_BLOCKS: u32 = u32::MAX;

    /// The kind `k` of `seal(k, x)`, the first lane of its one message under
    /// `transcript_tags::NODE_SEAL` (§3.2): it keeps two seals of the same
    /// lanes for different uses apart. Numbered from 1, in §3.4's order.
    pub mod seal {
        /// The ledger's record `R`: `Σ = seal(LEDGER, R)`.
        pub const LEDGER: u64 = 1;
        /// The node blob `N`, 36 lanes.
        pub const NODE: u64 = 2;
        /// An open block context, `ctx0` or `ctx1` (§4.1).
        pub const CONTEXT: u64 = 3;
        /// The batch blob of the batch in progress (§4.3).
        pub const BATCH: u64 = 4;
        /// A setup claim `(ρ, s)`, 46 lanes: the running claim the node blob
        /// holds.
        pub const CLAIM: u64 = 5;
        /// A link of a batch's claim chain, one a shard (§4.3).
        pub const LINK: u64 = 6;
        /// A link of a block's key table, one a family (§4.2).
        pub const KEY: u64 = 7;
        /// A link of a list walk's chain (§3.5).
        pub const LIST: u64 = 8;
        /// The cursor (§4.1, `docs/spec/proof.md` §10.1): its seal `w_p`,
        /// one count a family id and the last `ZERO_WINDOWS` id taken, 34
        /// lanes.
        pub const CURSOR: u64 = 9;

        /// Every kind's name, indexed by `kind - 1`. Documentation, never
        /// semantics, as `transcript_tags::NAMES` is.
        pub const NAMES: [&str; 9] = [
            "LEDGER", "NODE", "CONTEXT", "BATCH", "CLAIM", "LINK", "KEY", "LIST", "CURSOR",
        ];
    }

    /// `R.phase`, the step in progress (§4.7): each phase program asserts the
    /// phase it continues and writes the next. `IDLE` is 0, the phase of
    /// `START`'s record `R_0`; `OPEN_k` is `OPEN_0 + k`.
    pub mod phase {
        /// No step in progress: between steps, after `START`, and the one
        /// phase `FINISH` accepts.
        pub const IDLE: u64 = 0;
        /// `OPEN(0, kind)` opening `ctx0`, from `HEADER` to `STATEMENT_END`.
        pub const OPEN_0: u64 = 1;
        /// `OPEN(1, BASE)` opening `ctx1`.
        pub const OPEN_1: u64 = 2;
        /// An opening batch, from `BATCH_BEGIN` to `BATCH_END`.
        pub const BATCH: u64 = 3;
        /// A child node's takeover, from `CLOSE` of a `NODE` context to the
        /// last `TAKE_SEGMENTS`.
        pub const TAKE: u64 = 4;
        /// The phases' count: every phase is below it.
        pub const COUNT: u64 = 5;

        /// Every phase's name, indexed by the phase. Documentation, never
        /// semantics.
        pub const NAMES: [&str; COUNT as usize] = ["IDLE", "OPEN_0", "OPEN_1", "BATCH", "TAKE"];
    }
}
