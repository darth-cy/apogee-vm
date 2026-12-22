# The proof

What a verifier checks and the formats it reads, from the statement to the bytes. The memory
argument, LogUp and GKR are their own pages; this one is how they compose.
`crates/verifier-core` (`#![no_std]`) implements everything here, the opening of step 11 through
`crates/pcs-verify` ([pcs.md](pcs.md)).

## 1. The statement

A **statement** is a `PublicInputs` under a verifying key (§7): one execution of the key's
program. It is proved by one `ShardProof` per **statement shard**, a `(family, index)` with `index`
below the family's shard count, each verified against the same `PublicInputs`, and by one opening
per **opening batch**, a range of its shards (§5.1). A shard's proof establishes its own circuit —
over base columns its commitments bind (§3) and its batch's opening opens — and the
reconciliation it joins reads every shard's read and write roots, each output by that shard's own
proof (§4), which the statement does not list: a statement is verified when its proofs are exactly
its shards and all pass, never by a subset.

**Only a final proof is publicly accepted**: a tree of recursion nodes ends in one, whose verifier
holds the admitted list in place of one identity; `verifier::verify_final` checks it, and it is the
only proof the `verifier` CLI reads (§10.4, [tools.md](../tools.md) §6). Every other entry point is
internal and `(&VerifyingKey, proof, &PublicInputs, layer)`: `verifier::verify_block`, whose proof
is a `BlockProof`, the Prover Host's check; and `verifier::verify_shard` and
`verifier_core::reduce_shard`, the tamper harness's, whose proof is a `ShardProof` with an opening
of its own, the batch of that shard alone (§5.1); the layer is the caller's (§2). A verifier holds
one value from a channel the prover does not control, the program identity, and compares it with
the key's; the key itself may come from anyone (§7). `host::verify(vk, block)`, which is
`verify_block(vk, block, block.statement(), 0)`, does not compare it, and leaves its caller to check
the identity and the statement's input and output too.

### 1.1 `PublicInputs`

| field | |
| --- | --- |
| `input: Vec<u8>` | the public input window's payload, at most `PUBLIC_PAYLOAD_BYTES` = 16,380 ([public-values.md](public-values.md) §3) |
| `output: Vec<u8>` | the journal, the public output window's payload, as long |
| `exit_status: u32` | `x10`'s final low word: 0, the only status with a proof (§6, step 0) |
| `shard_counts: Vec<u32>` | one per family of the `VmConfig`, in its order, possibly 0 |
| `order: Vec<u32>` | one config family per statement position, in statement order: execution order (§1.2) |
| `windows: Vec<u32>` | `ZERO_WINDOWS`' window ids, one per shard ([memory.md](memory.md) §3.5) |
| `boundary: BoundaryFinals` | the 95 register and pc boundary scalars ([memory.md](memory.md) §4.1) |
| `memory_commitments: Vec<Commitment>` | per statement shard, the commitment to its `M` columns (§3) |

The first three are the claim; the rest is the execution's record, which the prover chooses. All of
it but the exit status is absorbed before any challenge (§2). A shard's read and write roots are no
field of the statement: they depend on the challenges, and each shard's proof outputs its own (§4),
which every verifier takes from there.

**At most `2^32` rows.** A statement's **rows** are `Σ_f count_f·h_f` over its config's families,
every shard at its family's height `h_f`, padding rows included: the rows over which
[memory.md](memory.md) §4.2 counts the memory argument's tuples, at most 85 a row. A statement of
more than `MAX_STATEMENT_ROWS = 2^32` is refused (§1.3, §6 step 3), so one a verifier accepts has
its memory term below `2^−89.5` and its LogUp `g` terms below `2^−88` summed (§11.1). Without it
the format would admit nearly `2^59` rows, `u32` counts over 27 families at `2^22`, and `2^65`
tuples, where the memory term is `2^−63`.

### 1.2 Statement order

**Statement order is execution order.** `order` names each position's family, and position `p`
is the shard `(order[p], i_p)`, `i_p` the number of positions before `p` of its family
(`verifier_core::statement_shards(config, statement)`). The **occurrence rule**: `order` has one
entry per shard the counts give, their total summed in `u64` before any list is built from them;
every entry is a family of the config; and each family occurs exactly its count. Then the
positions are exactly the `(family, index)` with `index` below the family's count, each once, and
each family's in index order, however the families interleave. The order sorts
`memory_commitments`, G6a's messages (§2), a block's proofs and its batches (§5.1).
A family with count 0 has no position.

The prover writes the order its execution fills the shards in ([streaming.md](streaming.md) §2,
§4): every shard the executor hands over, as it hands it over, the partial last shards it hands
over at exit among them; then the window families' shards, which exist only at exit, by ascending
family id and each family's by index. The verifier holds `order` to the occurrence rule and to
nothing more: any interleaving is a statement, and the window shards' place at the end is the
prover's, not a check. An interleaving moves the challenges and nothing they test (§11.4).

### 1.3 The block

`verifier_core::BlockProof { config, statement, shards, openings }` is one execution closed: the
static `VmConfig`, the statement, one proof per statement position in statement order, and one
`OpeningBatch`, a range `[a, b)` and its opening, per opening batch in order (§5.1). The config
and counts are public data of the proof, absorbed at G2 and G3, so the block carries both and
check B1 holds them to the key's and the verifier's.

**Shard-set exactness**, `BlockProof::shape`, at decode and again in `verify_block`: one count per
config family; the occurrence rule (§1.2), the counts' total also the number of proofs; at most
`2^32` rows (§1.1); the proof at position `p` naming `(order[p], i_p)`. No `(family, index)` is
missing, repeated or extra. The same check holds the batches to a partition of the positions
(§5.1), and each proof's outputs to its family's circuit's count, step 6's rule held here first, so
every record B5 reads has its two roots: a proof short of them is refused as `Malformed`,
from bytes or in memory alike, never read past its end.

`BlockProof::reconciliation` is the cross-shard record set, a `BlockReconciliation` of one
`ShardRecord { family, shard_index, roots }` per statement shard, assembled from the shard's
proof alone: its two root outputs (§4), a proof without them refused as `Malformed`.

## 2. The global transcript

`verifier_core::global_commit(vk, statement, layer)`, run by the verifier in `derive_global_phase`
and by the prover once the execution has fixed the statement ([streaming.md](streaming.md) §2): a
fresh transcript, tag values in [transcript.md](transcript.md) §4.

| # | op | tag | message |
| --- | --- | --- | --- |
| G1 | absorb | `PROTOCOL_SUITE` | `[PROTOCOL_VERSION, layer]` |
| G2 | absorb | `VM_CONFIG` | the config ([program.md](program.md) §7) |
| G3 | absorb | `SHARD_COUNTS` | `shard_counts` |
| G4 | — | | retired: the window ids are G6a's |
| G5 | absorb | `PROGRAM_IDENTITY` | `vk.identity`'s 8 lanes |
| G6 | absorb | `PUBLIC_INPUTS` | `io_digest(input, output)`'s 8 lanes (below) |
| G6a | absorb, per position | `SHARD_POSITION`, `MEMORY_COMMITMENT` | for each statement position `p` in order: `[order[p], w_p]`, then its memory commitment, its payloads concatenated |
| G7 | absorb | `MEMORY_BOUNDARY` | the 95 boundary scalars |
| G8 | squeeze ×5 | `MEMORY_CHALLENGE` | `γ_M, α_addr, α_ts, α_val, α_hi`, challenge slots 1–4 and 14 |
| G9 | squeeze | `GLOBAL_STATE_DIGEST` | the **global state digest**, one `Fp2` |

G2–G3 are `verifier_core::absorb_statement_descriptor`. `w_p` is position `p`'s window,
`verifier_core::shard_window` ([memory.md](memory.md) §3.3): for a `ZERO_WINDOWS` shard the
`windows` entry of its index, for another window family's shard its own, and 0 for every other
family's. So G6a absorbs `order` entry by entry and `windows` id by id, each at its shard's
position.

**The strings' digests.** A string's digest is `digest()` of a fresh sponge after one message,
`append_bytes(PUBLIC_INPUT_STREAM, input)` for `d_in` and `append_bytes(PUBLIC_OUTPUT_STREAM,
output)` for `d_out` (`verifier_core::string_digest`); `io_digest(input, output)` is `digest()` of
a fresh sponge after one message, `PUBLIC_INPUTS` `[d_in, d_out]`. It is a hash of the two
strings' hashes, as the identity is of its circuits' ([program.md](program.md) §8), so that a node
closing a block holds two digests and never a string: each is taken where its public window is
verified (§10.2), and a block's claim is `io` whatever the strings' lengths. Its framing parses
back to one ordered pair ([public-values.md](public-values.md) §5).

**The layer.** `global_commit(vk, statement, layer)` and `derive_global_phase(vk, public, layer)`
take the proof's **layer**, at most 256: 0 for an app's block, `ℓ` from 1 to 255 for a recursion
node of layer `ℓ`, 256 for the wrap (stage F). The layer fixes the transcript suite every sponge of
the proof runs under, G6's digest's among them: A64 to 255, P2BN254 at 256
([transcript.md](transcript.md), Suites). No proof form carries it. The prover proves at a
layer and the verifier takes the layer from its caller — 0 for a base block, for a node's proof the
layer its journal names, which the verifying node holds below its own ([recursion.md](recursion.md)
§1.4) — so a proof made at one
layer is refused at any other, every challenge moved from G1 on. A node therefore never computes a
challenge of its own proof's stream: it verifies lower layers only, and its own proof opens with its
own. G1 is absorbed with its length ([transcript.md](transcript.md) §3): v2.0.0's lanes
`(tag, 1, 3)` and these, `(tag, 2, 3, layer)`, differ at the second, so no transcript of either
format is one of the other, `PROTOCOL_VERSION` still 3. Within version 3 the retired format of the
fixed statement order absorbed the window list at G4, under tag 17, where this one absorbs G5's
`PROGRAM_IDENTITY`: their transcripts part there.

Everything a memory tuple or the reconciliation reads precedes G8 ([memory.md](memory.md) §6.1
says why for each), the memory columns through their commitments and the window ids at G6a, each
with its position's family. One field is not absorbed: `exit_status`, which step 0 requires to be
0 and step 10b holds to `v_10`, absorbed at G7. The shards' roots, which depend on the challenges,
are not in the statement: each shard's GKR proof outputs and binds its own (§4), and step 10b
reads them there. The digest seeds every shard (§4)
and every opening batch (§5.2); a proof carries the digest it was seeded with
(`ShardProof::global_digest`) and step 5 compares it with the replay, so a shard proof is for one
statement under one key at one layer.

## 3. Binding

A proof binds every column it reads before every challenge that column's argument depends on. Each
of a shard's three groups has one Akita commitment ([pcs.md](pcs.md) §3), formed under its shard
shape's root level, `verifier_core::opening_shape(artifact).root()` ([pcs.md](pcs.md) §5) — a
function of the circuit's trace height and its `M`, `W` and `S` widths alone — and every claim on it
is opened at step 11 (§5):

| columns | committed | carried by | absorbed |
| --- | --- | --- | --- |
| `M`, a shard's memory columns | by the prover, as the shard fills ([streaming.md](streaming.md) §2) | the statement, `memory_commitments` | the global transcript, G6a, before the memory challenges |
| `W`, a shard's witness columns, multiplicities included | by the prover, in the shard | the proof, `witness_commitment` | the shard transcript, S2a, before `g` and `β` |
| `S`, a family's decoded table or `INIT_TEARDOWN`'s image column, then the packed generic table if it reads it | at setup, into the key | the key, `setup_commitments` | identity ([program.md](program.md) §8), so G5 |

A group of no column has the empty commitment, absorbed as an empty message, and no part in the
opening. A commitment's shape — one payload per outer slice, each of the schedule's length — is
the schedule's, and steps 3 and 6 and the key's load hold every one to it.

## 4. The shard transcript

Shard `(family, index)` runs a fresh sponge under the layer's suite
(`verifier_core::shard_transcript`), not a restored global one:

| # | op | tag | message |
| --- | --- | --- | --- |
| S1 | absorb | `SHARD_SEED` | `[digest.c0, digest.c1, family, index]`, the global state digest first |
| S2a | absorb | `WITNESS_COMMITMENT` | the shard's `W` commitment: its payloads concatenated |
| S3 | squeeze ×2 | `LOOKUP_CHALLENGE` | `g`, then `β` ([lookup.md](lookup.md) §2) |
| S4 | | | the GKR backward pass ([gkr.md](gkr.md) §5.2) |
| S5 | digest | | the **shard digest**, 8 lanes, which the shard's opening batch absorbs (§5) |

S3 is drawn for every shard, whether or not its circuit has a channel. GKR requires of its caller
that every challenge follow every commitment the circuit reads ([gkr.md](gkr.md) §5.1): the setup
commitments precede both transcripts through the identity, the memory commitments G8 and the
witness commitment S3.

The circuit's external challenges (`verifier_core::shard_challenges`) are slots 1–4 and 14 from G8; for a
window family, slot 5 at the window `verifier_core::shard_window` gives the shard
([memory.md](memory.md) §3.3); then the lookup slots from `g` and `β`. Its outputs, the top layer,
are the two memory roots and then each channel's `(num, den)` ([lookup.md](lookup.md) §6), `2 + 2c`
of them for `c` channels.

## 5. The column claims and the opening

After S4 every committed column has one claim, layer 0's, all at one point `u`
([gkr.md](gkr.md) §5.2):

```text
columns      the circuit's committed layout: M[0..], W[0..], S[0..]
point        u, variable j at index j
values       layer 0's claims, ShardProof.gkr.layers[0].final_evals
```

Virtual columns are not claimed: the verifier evaluates their closed forms. S5 ends the shard
transcript: the shard digest is `digest()` ([transcript.md](transcript.md) §3) of the sponge state
`gkr::prove` and `gkr_verify::verify` both end in ([gkr.md](gkr.md) §5.2). It binds everything
S1–S4 absorbed: the global state digest, so the statement, its `M` commitments and, through the
identity, the key's `S`; the window; the `W` commitment; the outputs and every GKR message, so `u`
and the values. The claims are opened in the shard's opening batch.

### 5.1 Opening batches

An **opening batch** is a range `[a, b)` of statement positions (§1.2) whose claims one Akita proof
opens. A block's batches are the **runs of `K`**, `K = 32` (`constants::K`): batch `j` the
positions `[jK, min((j + 1)K, n))`, the last holding the rest. `BlockProof::shape` (§1.3) refuses,
at decode and at B3, any other `openings`, so no batch is empty, none skips or repeats a position,
and a block of no shard has none. A final proof's leaf accepts any batch of 1 to `K` shards
instead, which is sound too: it checks each batch in full, and the closing holds the batches to
cover every position once, in order ([recursion.md](recursion.md) §4.3, §4.4).
Statement order being execution order (§1.2), a run is `K` shards the execution filled one after
another, so it closes as soon as they are filled, mid-run, but for a run holding a shard that
exists only at exit. No shard proof depends on the cut: a shard's transcript ends at S5, before any
batch is formed.
A shard verified alone, by `verify_shard`, comes with the opening of the batch `[p, p + 1)`, `p`
its position.

A shard's **kind** is `κ = (v, |M|, |W|, |S|)`, `verifier_core::Kind`: its trace variables and its
circuit's `M`, `W` and `S` column counts, 0 for a group it has not. A family at a height has one,
which the key's circuit fixes, and the kind alone fixes the shard's commitments' shapes and root
level (§3, [pcs.md](pcs.md) §5). A batch's groups and schedule are a function of its list of kinds
in order ([pcs.md](pcs.md) §5, §7), whatever families it interleaves, so a batch of any sequence of
kinds is opened, and verified, as it stands.

**`K` is the protocol's one bound on a batch**, within three limits:

- **Every batch within it plans.** A batch's root successor grows with its shards, and the planner
  plans only while the terminal it weighs at the root successor's class has a rank: its Euclidean
  bound `η² = 64·‖c‖₁²·S_max` within the rank table's last row, `⌈log2 η²⌉ = 66`
  ([pcs.md](pcs.md) §6), about `8.9·10^10` entries, so a class of at most `2^36` (R10 plans the
  tail from the class, [pcs.md](pcs.md) §5). Sixteen times `K` shards of every registered family
  at every menu height still plan, and thirty-two times `K` of the costliest, `POSEIDON2` at
  `2^22`, do not (`crates/verifier-core/tests/plan.rs`). `n_D` is ranked at one opening slice's
  width and every view lies in `SETUP_LEN` whatever the batch ([pcs.md](pcs.md) §5, §6).
- **The verifier's work for one batch** is its shards' steps 4–9 and 10c and one opening, whose root
  draws a challenge a block and holds them at once: at most `K` shards of 1,176 root blocks.
- **A recursion leaf verifies one batch** of at most `K` shards ([recursion.md](recursion.md)
  §4.3), any sequence of the standard kinds, each a family's at its standard height
  ([circuits.md](circuits.md) §1.1), and its worst run at `K` fits its class
  ([orchestration.md](orchestration.md) §1.3).

### 5.2 The batch transcript

Batch `[a, b)` runs a fresh sponge under the layer's suite (`verifier_core::batch_transcript`),
neither a shard's nor a restored global one, so no batch's opening reads another's and the prover may open them in any
order:

| # | op | tag | message |
| --- | --- | --- | --- |
| O1 | absorb | `OPENING_BATCH` | `[digest.c0, digest.c1, a, b]`, the global state digest first |
| O2 | absorb, per shard | `SHARD_DIGEST` | shard `s`'s digest (S5), for `s` from `a` to `b − 1` |
| O3 | | | the batched opening ([pcs.md](pcs.md) §7) |

O3 opens every claim of the batch at once: Akita's batched opening over its shards in order, each
with its commitments `M`, `W`, `S` in that order — the statement's for its position, its proof's,
the key's for its family — and their column counts, a group of no column left out, its point and
its values in layout order. [pcs.md](pcs.md) §7 makes of those alone the opening's groups and its
schedule, a function of the batch's kinds in order (§5.1). Its refusal is step 11's.

Every commitment and claim O3 reads precedes its first challenge, as [pcs.md](pcs.md) §7 requires
of the sponge it runs in: each in the digest that absorbed it, and every digest at O2. O1 binds the
batch to one statement and one range, O2 each shard to its place in it, and with its seed
`(family, index)` (S1) to its family's circuit in the key and so to its kind: an opening moved to
another statement, range or order, or read at other kinds, proves nothing there.

## 6. Verification

`verifier::verify_shard(vk, proof, opening, public, layer)`, `opening` the batch `[p, p + 1)`'s, `p`
the proof's position (§1.2, §5.1), returns the first failure, in this order, as a `VerifyError`,
and otherwise the batch's setup claim, which step 12 has held. It runs every step below but 10b,
the memory argument, which reads every shard's roots, each its own proof's outputs: one shard's
proof does not hold the others', so only `verify_block` runs 10b (B5).

| step | class | check |
| --- | --- | --- |
| 0 | `NonzeroExit { status }` | `exit_status = 0` |
| 1 | `Statement` | `layer ≤ 256`; one shard count per config family; the key's circuits are its config's families, in order |
| 2 | `Statement` | `check_memory_windows` ([memory.md](memory.md) §3.5); `input` and `output` each at most `PUBLIC_PAYLOAD_BYTES` |
| 3 | `Statement` | the occurrence rule (§1.2), the counts' total summed in `u64` first; one memory commitment per statement position; at most `2^32` rows (§1.1); each commitment of its position's family's `M` shape (§3) |
| | | G1–G9 (§2) |
| 5 | `Statement` | the replayed global state digest is `proof.global_digest` |
| 6 | `Malformed` | `(family, index)` is a statement shard, at the position of its family's `index`-th entry in `order` (§1.2); the witness commitment has the circuit's `W` shape; the outputs have the circuit's count |
| 7 | `Constraint { layer }` | `gkr_verify::verify` over the shard transcript: `LayerInconsistency { layer }`; its `ProofShape`, `OutputShape` and `MissingChallenge` are `Malformed` |
| 8 | `Constraint { layer: 0 }` | every base claim at one point |
| | | S5: the shard digest (§5) |
| 9 | `Lookup { channel }` | `gkr_verify::channel_holds` on each channel's root pair, in channel order ([lookup.md](lookup.md) §8) |
| 10a | — | retired: the statement lists no roots to compare a proof's with; a shard's roots are its proof's outputs, which 10b reads |
| 10c | `MemoryArgument` | a `PUBLIC_INPUT` or `PUBLIC_OUTPUT` shard's value column is the statement's string ([public-values.md](public-values.md) §5) |
| 10b | `MemoryArgument` | every boundary timestamp below `2^38`; `v_10 = exit_status`; `gkr_verify::reconciles` over every shard's roots, its proof's first two outputs, and `boundary_factors(challenges, vk.entry_pc, boundary)` ([memory.md](memory.md) §4.2); `verify_block`'s alone (B5) |
| 11 | `Opening` | the batch's opening of its column claims: O1–O3 (§5.2), which returns the batch's setup claim `(ρ*, s*)` unchecked ([pcs.md](pcs.md) §7.3); at layer 256, under P2BN254, Akita-G, which reads the key's setup prefix and returns no claim ([pcs.md](pcs.md) §9), and under W's key opens its prefix group at the record's `(ρ*, s*)` (§10.5) |
| 12 | `Opening` | the setup claim, where step 11 returns one, holds: `S̃(ρ*) = s*` over the key's setup prefix |

**Only an execution that exits 0 has a proof.** Any other status is a failed execution: a panic
(101), a journal past its window (70), an exhausted heap (71), any `exit(n)` with `n ≠ 0`
([ecall-abi.md](ecall-abi.md) §6). Step 0 refuses its statement before anything else the statement
or a proof carries is read, so a failed execution is never answered for by a binding check further
on, and the prover refuses to prove one at all ([streaming.md](streaming.md) §2). The status stays
in the statement, which step 10b holds to `v_10`.

Step 8 cannot fail on `verify`'s output, whose base claims share layer 0's point; it states what
step 11 relies on. Steps 1–3 hold the statement to the key before the replay indexes by it, so
nothing a proof or statement carries makes the core panic, for a loaded key.

**The split**, by what each part reads (`verifier_core`):

| function | reads | steps | runs |
| --- | --- | --- | --- |
| `derive_global_phase(vk, public, layer)` → `GlobalChallenges` | key, statement, layer | 0–3, G1–G9 | once a statement |
| `verify_shard_local(vk, global, proof, public)` → `ColumnClaims` | and one `ShardProof` | 4–9, 10c, S5 | once a shard |
| `verify_opening_batch(vk, global, public, shards, claims, batch)` → `SetupClaim` | and a batch's proofs, claims and `OpeningBatch` | 11 | once a batch |
| `verify_global_memory(vk, global, public, shards)` | key, statement, challenges, and every shard's two root outputs | 10b | once a statement |
| `check_setup_claim(vk, claim)` | the key's setup prefix, a claim | 12 | once a claim |

`GlobalChallenges` is the five memory challenges (`verifier_core::MEMORY_CHALLENGES`), the
digest and the layer's suite, which the shard and batch transcripts run under; `ColumnClaims` is a shard's position, its digest, its point and its values; `SetupClaim` is
`(ρ*, s*)`, `ρ* ∈ Fp2^22`. `reduce_shard` and `verify_shard` are the first three in that order, the
batch `[p, p + 1)`, then the fifth: one shard's checks and its opening, with no memory argument.
Step 10b reads only `vk.entry_pc`, the boundary, the challenges and every shard's two roots, the
first two outputs of its proof, which that proof's step 7 binds, so a block runs it once; each
shard enters the product by its own proof's roots, and shard-set exactness makes them exactly the
statement's shards'. Called alone, on shards in memory, `verify_global_memory` refuses a shard
without its two root outputs as `Malformed` before it reads any, as B3 does. **`verify_shard_local`
alone verifies no memory argument and no opening**: without `verify_global_memory` it accepts
shards, each valid, whose multiset does not close, and without `verify_opening_batch` claims no
committed column takes. `verify_shard` likewise answers for one shard and its opening, not for its
statement's memory argument, which needs every shard's proof (`verify_block`, B5).

**`verify_opening_batch` alone accepts no opening.** It shows the batch's claims given its setup
claim, which it returns unchecked: without step 12 each fold's setup part is the prover's to choose
and the rows it carries are unchecked ([pcs.md](pcs.md) §4.1, §7.3). Step 12 reads only the key's
fixed prefix (`vk.pcs`) and the claim and draws no challenge, so it may run later and elsewhere, but
it belongs to the acceptance predicate of whoever acts on the proof: nothing resting on a proof is
accepted until every setup claim no later proof merged holds, the last proof's own included. A
recursion node that verifies a block in its guest holds no prefix: it merges the block's claims into
the one its journal carries ([recursion.md](recursion.md) §4.5), and the final verifier checks that
claim and the node proof's own.

`verifier::verify_block(vk, block, public, layer)`:

| | class | check |
| --- | --- | --- |
| B1 | `Statement` | `block.config` is `vk.config`, and `block.statement` is `public` |
| B2 | `NonzeroExit`, `Statement` | `derive_global_phase` at `layer`, once |
| B3 | `Statement`, `Malformed` | `BlockProof::shape` (§1.3): shard-set exactness under the occurrence rule, the runs of `K` (§5.1), and each proof's outputs at its circuit's count, its two roots among them (`Malformed`), before B5 reads them |
| B5 | `MemoryArgument` | `verify_global_memory` over every proof's two root outputs, once |
| B6 | as `verify_shard` | per batch, in order: `verify_shard_local` on each of its shards in statement order, then `verify_opening_batch`, its setup claim, if any, kept |
| B7 | `Opening` | every batch's setup claim, in batch order: `check_setup_claim` |

B6 refuses at the first batch that fails: at one of its shards' steps 4–9 and 10c or, those
passing, at its opening. B7 runs once every batch has passed B6, each claim at `2^22`
multiply-adds: a block whose openings pass and one of whose claims is false is refused there, never
accepted. An accepted block is answered with its batches' setup claims, in batch order, each one B7
has held.

B1–B5 verify no GKR proof and no opening, B5 reading of each proof its two root outputs alone, so a
block whose roots cannot reconcile is refused before any circuit runs, and the class can differ
from `verify_shard`'s: a change to anything G1–G7 absorb that B1–B3 admit moves the challenges, so
the honest roots stop reconciling and `verify_block` answers `MemoryArgument` where `verify_shard`
names the seed at step 5; a forgery that unbalances the multiset is `MemoryArgument` even where it
also breaks a gate. A dropped shard fails B5: the truncated statement, re-proved honestly with its
counts adjusted, passes B1–B3 and misses that shard's memory events on one side of the product.

The class names the fault: a tampered witness proved honestly, its multiplicities recounted, its
memory columns recommitted and statement rebuilt, fails at the gate (`Constraint`) or table
membership (`Lookup`) it broke in `verify_shard`'s order, and at the multiset (`MemoryArgument`)
in `verify_block`'s, which alone reads every shard's roots, `checker`'s tamper harness asserting each
([circuits.md](circuits.md) §3). A tamper only an opening sees — a
setup column moved with the memory it initializes, a generic-table row no lookup reads — is
`Opening`: the key fixes the setup commitments.

## 7. The verifying key

### 7.1 Fields

| field | |
| --- | --- |
| `code_version: u32` | `constants::family::CODE_VERSION`, 1 |
| `config: VmConfig` | the static shape ([program.md](program.md) §7) |
| `entry_pc: u32` | the image's entry pc |
| `identity: ProgramIdentity` | [program.md](program.md) §8 |
| `setup_commitments: Vec<Commitment>` | one per config family, in its order: its `S` columns' commitment (§3), empty for a family with none |
| `circuits: Vec<FamilyCircuit>` | one per config family, in its order: the family, its `CircuitArtifact` and its `ChannelSpec`s ([lookup.md](lookup.md) §11) |
| `pcs: Setup` | Akita's public setup ([pcs.md](pcs.md) §2), its first `SETUP_LEN` = `2^22` coefficients whatever the families and batches: derived, never on the wire |

A key carries every family's artifact, which [circuits.md](circuits.md) §1 tabulates.

### 7.2 Loading

`VerifyingKey::from_bytes` decodes (§9), refuses bytes that are not the key's canonical encoding,
and runs `VerifyingKey::check`, which refuses, in order:

1. a `VmConfig` no derivation produces (`VmConfig::from_bytes` of its own bytes), or a
   `code_version` other than `CODE_VERSION`;
2. a setup-commitment count other than the family count;
3. a circuit count other than the family count; then, family by family: a circuit for another
   family; a height the registry has no circuit for; a circuit, artifact or channel specs, other
   than `config.circuit(family, trace_vars)`, the registry's ([circuits.md](circuits.md) §1); an
   artifact failing `CircuitArtifact::validate`; a setup commitment not of its `S` columns' shape
   (§3); an artifact failing `constraints::memory::check_memory` or
   `constraints::lookup::check_discharge`; and `GENERIC` specs naming anything but the generic
   table's 3 setup columns after the family's own, which no registry circuit fails;
4. an `identity` that `identity_digest(code_version, config, entry_pc, setup_commitments,
   circuits)` does not reproduce. It runs last because it hashes the circuits' bytes, and step 3 has
   held them to the registry first.

Decoding attaches `pcs`, which `check` does not read: a function of `SETUP_LEN` alone, expanded once
a process and shared by every key. `verifier::load_verifying_key` is `VerifyingKey::from_bytes`.
The identity binds the circuits' bytes, so a key made with other circuits names another program;
the registry check decides which circuits this verifier supports.

**A key from an untrusted source.** Every field is recomputed from or compared with the verifier's
one trusted value (§1), or fixed by the code: `config`, `entry_pc`, the setup commitments and
the circuits through identity; `code_version` by the code and the circuits by the verifier's own
registry too; `pcs` by the setup seed. So a key may come from the prover, provided the identity
comparison is made.

Validation runs once, at load; `verify_shard` and `verify_block` assume a loaded key. On one edited
in memory a changed config or circuit list is still refused as `Statement`, but an edit inside a
circuit may go unnoticed.

`prover::ProverSetup::new(program)` builds the key: each family's circuit from `VmConfig::circuit`
and fill from `prover::family_fill` (`ProverError::Unregistered` if either is missing), every
family's setup columns committed (`program::setup_openers`, whose openers it keeps for the
openings), the identity over those commitments and the circuits, then `check`
(`ProverError::Key`).

## 9. Wire forms

`verifier_core::wire`: integers little-endian; an `Fp` its 8 canonical bytes and an `Fp2` its 16
([primitives.md](primitives.md) §1), a lane at or above `p` refused; `bytes` a `u32` length then the
bytes; `list<T>` a `u32` count then the items; `T[k]` exactly `k` items, no count; `opt<T>` a
presence byte, 0 or 1, then `T` if 1. Every decoder is
total: it refuses a count the remaining bytes cannot hold, so it reserves nothing an untrusted
length asks for, and refuses trailing bytes. No proof form carries a version: `PROTOCOL_VERSION` is
G1's message alone (§2), so bytes of another format — a `ShardProof` with its opening inside, a
`BlockProof` without `openings`, a `PublicInputs` without `order` or with its roots listed, an
opening with a batch shape — are an ordinary decoding refusal or fail §1.3's rules, never a
version's.

```text
PublicInputs   input bytes, output bytes, exit_status u32,
               shard_counts list<u32>, order list<u32>, windows list<u32>,
               boundary Fp[95]                     memory.md §4.1's order and ranges
               memory_commitments list<Commitment>

ShardProof     family u32, shard_index u32, global_digest Fp2,
               witness_commitment Commitment,
               outputs list<Fp2>,
               gkr list<(rounds list<Fp2[4]>, final_evals list<Fp2>)>     transition 0 first

Commitment     list<list<Fp>>                      one payload per outer slice
Opening        prefix list<Fp2>, folds list<Fold>, terminal Terminal       pcs.md §7, §9
Fold           tensor opt<Tensor>, opening list<list<Fp>>, nonce u32, successor list<list<Fp>>,
               norm opt<Fp>, range list<(rounds Rounds, claims list<Fp2>)>,
               fused Rounds, value Fp2, setup Setup
Tensor         partials Fp2[2], rounds Rounds
Setup          sigma Fp2, rounds Rounds, s Fp2                       a scan, pcs.md §4.1
Terminal       tensor Tensor, partials list<list<Fp>>, nonce u32, response Response,
               quotients list<list<Fp>>, setup Setup, merge (rounds Rounds, s Fp2)
Response       u8 0 then bytes, Rice-coded (pcs.md §7.2); any other u8 refused
Rounds         list<list<Fp2>>

BlockProof     config bytes                        VmConfig, program.md §7
               statement bytes                     PublicInputs
               shards list<bytes>                  each a ShardProof
               openings list<(a u32, b u32, opening bytes)>
                                                   each an Opening; then BlockProof::shape

VerifyingKey   code_version u32, config bytes, entry_pc u32, identity Fp[8],
               setup_commitments list<Commitment>,
               circuits list<(family u32, artifact bytes,          CircuitArtifact, gkr.md §4.1
                              channels list<(channel u32, table list<Address>,
                                             multiplicity Address)>)>
Address        tag u8 (0 M, 1 W, 2 S, 3 V), index u32; a V's index is its gkr.md §2.1 kind tag

BlockReconciliation   list<(family u32, shard_index u32, read_root Fp2, write_root Fp2)>
```

A `ShardProof`'s GKR lengths are fixed by its key and family, and steps 6–7 hold them: transition `k`
carries `n_{k+1}` rounds and `w_k` claims, twice that if halving ([gkr.md](gkr.md) §5.5). For a
circuit at `2^n` with `C` committed and `I` inner columns, `O` outputs, and `R` row-wise lists
before its `n` halving ones, that is

```text
48 + 16·O + 8·(R + n) + 64·(R·n + n(n − 1)/2) + 16·(C + I + O·(n − 1))   bytes
```

which [circuits.md](circuits.md) §1 tabulates per family. The witness commitment adds
`4 + s·(4 + 8ℓ)` bytes for its schedule's `s` payloads of `ℓ` lanes. A statement's `order` is
`4 + 4n` bytes for `n` positions. A block's `openings` are a 4-byte count, then per batch 12
bytes and its `Opening`: its `prefix`, empty but for an Akita-G batch that opens the setup prefix
([pcs.md](pcs.md) §9), then [pcs.md](pcs.md) §7's messages in transcript order, a fold's `opening` one
payload an opening slice, every length the batch's schedule's but the Rice-coded response's. Every
kind a batch's schedule is sized from is a registry circuit's, read from the key by the positions'
families, never from the proof (§5.1).

## 10. Segments, closing and the final proof

A block may be verified in parts, one opening batch at a time and in different recursion nodes
([recursion.md](recursion.md)). A **segment** is what verifying one batch establishes, and what
merging adjacent ones keeps; a **closing** holds a block's merged segment to its statement's header;
and a tree of nodes ends in one **final proof**. Together they check what `verify_block` checks
(§10.3). The statement walk is split with them: each batch's node walks its own positions, so a
closing's work is a function of the block's config alone, never of its shard count or its strings'
lengths.

### 10.1 Digests, the key root and the cursor

A commitment's **digest** is `digest()` of a fresh sponge after
`absorb_commitment(tag, commitment)`: `MEMORY_COMMITMENT` for `M`, `WITNESS_COMMITMENT` for `W`,
`SETUP_COMMITMENT` for `S`, the empty commitment an empty message (§3). A string's digest is §2's,
`d_in` or `d_out`. A **seal** is [recursion.md](recursion.md) §3.2's: `seal(k, x)` is `digest()` of
a fresh sponge after `append_scalars(NODE_SEAL, [k] ++ x)`, its kind `k` one of
`constants::recursion::seal`.

**The key root** `kt`, `verifier_core::key_root(vk)`, is the root of a binary Merkle tree of depth
6 over 64 slots, slot `f` family id `f`'s. A config family's slot holds
`seal(KEY, [f, h, ℓ_M, d_S])`: its height, the lanes of one of its shards' memory commitments, and
its setup commitment's digest; every other slot holds 8 zero lanes; an inner node is
`seal(KEY, [left, right])`. The framing absorbs each message's length
([transcript.md](transcript.md) §3), so a leaf's 12 lanes and a node's 17 are never one message.
The path to slot `f` turns by `f`'s bits: a program of family `f` holds its entry to `kt` by a path
of constant directions.

**The global states.** `g_p` is the global sponge ([transcript.md](transcript.md) §2) after G6 and
the G6a messages of positions `0 … p − 1` (§2): its 16 lanes and its absorb position. `g_0`
follows G6, and `g_n`, `n` the statement's positions, precedes G7. From G1 to G7 the sponge only
absorbs, so its squeeze position is 8 throughout and is not carried.

**The cursor** at position `p` is the count of each family id's positions before `p`, one for
each of `constants::family::COUNT` ids, a retired id's and an absent family's 0; and `z_p`, the
window id of the last `ZERO_WINDOWS` position before `p`, 0 before the first. Its seal is
`w_p = seal(CURSOR, [c_0, …, c_32, z_p])`: `w_0` seals the zero cursor, and `w_n` the shard counts
by family id with the last id.

The prover computes every batch boundary's `g`, `w` and cursor in one pass over the statement once
pass 1 has fixed it ([streaming.md](streaming.md) §2), never a replay of the statement a batch. A
seal hides what a node must read, so the values travel beside it: a node walking a batch from `a`
takes the cursor's 34 values from its advice and holds them to `w_a` ([recursion.md](recursion.md)
§4.3), the host's from the batch's handoff; and a closing takes `z_n` from its advice, sealed with
the counts into `w_n` (C3), the host's from the block's closing inputs
([orchestration.md](orchestration.md) §2), which keep it once the positions are gone.

### 10.2 Segments

```text
Segment   identity Fp[8], kt Fp[8], glob Fp2[6], a u32, b u32,
          g_a Fp[16], at_a u32, g_b Fp[16], at_b u32, w_a Fp[8], w_b Fp[8],
          read Fp2, write Fp2, input opt<Fp[8]>, output opt<Fp[8]>
```

`glob` is the five memory challenges then the global state digest (§2, G8–G9), as the batch was
verified under them; `(g_a, at_a)` and `(g_b, at_b)` are the global states at `a` and `b`, lanes
and position, and `w_a` and `w_b` the cursor's seals there (§10.1); `read` and `write` are products
of roots; and `input` (`output`) is a string's digest, present exactly when the range holds the
`PUBLIC_INPUT` (`PUBLIC_OUTPUT`) shard. As a chain's entry ([recursion.md](recursion.md) §1.2) a
segment is its 102 lanes in this order, an absent digest a 0 then 8 zero lanes and a present one a
1 then its lanes.

A node lists the segment of a batch `[a, b)` of a block, at most `K` positions
([recursion.md](recursion.md) §4.3), when it has verified, against a key of identity `identity`
and root `kt`, under `glob`, from the global state `(g_a, at_a)` and the cursor `w_a` seals, for
each position from `a` to `b − 1` in order:

1. its G6a messages, absorbed into the global sponge: `SHARD_POSITION` `[f, w]`, `f` its family,
   then a memory commitment, of digest `d_M`;
2. `f` a family of the key: its entry `(f, h, ℓ_M, d_S)` held to `kt`, and the commitment of `ℓ_M`
   lanes;
3. `w` its window: for `ZERO_WINDOWS`, an id above the cursor's last and below
   `advice_first_window(h)` ([memory.md](memory.md) §3.5), which becomes the last; for any other
   window family, its own (`shard_window`, its index the cursor's count); 0 for every other family;
4. a shard proof of family `f` at height `h`, of index the cursor's count of `f`, passing steps 4–9
   under `glob` at window `w`, and, where `f` is a public window, step 10c against a string of at
   most `PUBLIC_PAYLOAD_BYTES` bytes, whose digest it takes as the segment's `input` or `output`;
5. the cursor's count of `f` up by one;

then the batch's opening, step 11 against commitments of digests `d_M`, `d_W` and `d_S`, its setup
claim merged into the node's ([recursion.md](recursion.md) §4.3, §4.5). `(g_b, at_b)` and `w_b` are
the state and the cursor after position `b − 1`, and `read` and `write` the products of the roots
the shards' proofs output.

A segment says nothing of where its `glob`, `(g_a, at_a)` and `w_a` came from: a node takes them
from the advice. Of another statement, or of none, they close nothing (§10.3).

### 10.3 Merging and closing

**Merging.** Segments `σ` and `τ` of one block **merge** when they agree and link: the same
`identity`, `kt` and `glob`; `σ.b = τ.a`, `(σ.g_b, σ.at_b) = (τ.g_a, τ.at_a)` and
`σ.w_b = τ.w_a`; and no string's digest carried by both. Their merge is the segment of
`[σ.a, τ.b)`: `σ`'s start state and cursor, `τ`'s end ones, the products multiplied, and each
string's digest from the one that carries it. Merging is associative, so a block's segments
merged in order, grouped any way, are one segment, of which §10.2's list holds position by
position. A node passes up at most two open segments: a leaf its batch's one, which it never
closes, and a join one for each block across an end of its range, each its parts merged
([recursion.md](recursion.md) §4.4).
`verifier_core::merge_segments(σ, τ)` is the native form, refusing a pair that does not agree or
link as `Statement`, and a string carried twice as `MemoryArgument`.

**Closing.** The merged segment `σ` closes the block of statement `public` under key `vk`, in a
node admitting the list `admitted`, when, in order:

| | class | check |
| --- | --- | --- |
| C1 | as B2 | the header, at layer 0: steps 0 and 1; of step 2, the window families' heights, their counts and the advice windows' fit ([memory.md](memory.md) §3.5), from the counts alone; of step 3, the counts' total `n` below `2^32` and the rows at most `2^32` (§1.1); the identity recomputed from the key ([program.md](program.md) §8), and not an admitted one ([recursion.md](recursion.md) §1.4); `kt = key_root(vk)`; and G1–G6, G6 over the block's `io` |
| C2 | `Statement` | `σ`'s `identity` and `kt` are C1's |
| C3 | `Statement` | both ends: `σ` is `[0, n)`; `(σ.g_a, σ.at_a)` is C1's state after G6, and `σ.w_a` seals the zero cursor; `σ.w_b` seals the counts by family id, with a last id; and G7 from `(σ.g_b, σ.at_b)`, over the boundary, then G8–G9 give `σ.glob` |
| C4 | `MemoryArgument` | `σ` carries both strings' digests, and `io` is their `io_digest` (§2) |
| C5 | `MemoryArgument` | every boundary timestamp below `2^38`; `v_10 = 0`; `reconciles(σ.read, σ.write, boundary_factors(challenges, vk.entry_pc, boundary))` |

Then `(identity, io)` is a block claim. The block's `io` is `io_digest(input, output)`, which a
native closing computes from the statement's strings and a node takes from the advice, C4 holding
it to the digests the windows' nodes took. Of the statement the closing reads its header alone —
the exit status, the counts, the boundary and `io` — and `z_n`, the last zero-window id, which C3
seals with the counts and which any id the walk ended at serves; and of the block `σ` alone, so
its work is a function of the config. What each check stands for:

- **C3, with the merges, is shard-set exactness and B2's global phase.** `σ`'s positions are
  `[0, n)`, each verified once, in order, in a batch of at most `K` ([recursion.md](recursion.md)
  §4.3); its cursor ran from zero to the counts, each position's family a config family by `kt`
  and its index its family's count before it: so the positions are the counts' `(family, index)`
  pairs, each once and each family's in index order, §1.2's rule. Its zero-window ids rose from
  above 0 to below `advice_first_window(h)`, one a shard, the list rules of step 2 that C1 does not
  hold. Its global states run from G6 through every position's G6a messages to G7, and `glob` is
  drawn from the last of them: the statement's global phase, the one every shard and every batch
  was verified under.
- **C2** is step 3's shapes and the key: each position's height, memory commitment's lanes and
  setup commitment's digest are its family's in the key whose identity C1 recomputed, held to it
  by `kt`.
- **C4** is step 10c's strings: each window's string was hashed, by the node that verified the
  window, to the digest it carries (§10.2), and the merges took each once; G6 absorbed their
  `io_digest` before any challenge. No node reads a string past that digest.
- **C5** is step 10b, the products of products being the products of every shard's roots, each
  its own proof's outputs, as B5 takes them.
- **B6 and B7** are the segments' own (§10.2): each batch's shards and opening passed in a node, its
  setup claim merged up the tree and checked once by the final verifier (§10.4).

A block is closed in one join, the lowest whose run covers its leaves, with these checks over its
batches' segments merged there ([recursion.md](recursion.md) §4.4).
`verifier_core::close_segments(admitted, vk, inputs, segments)` is their native form: it merges
`segments` in order, refusing as `merge_segments` does, and closes the merge, reading of `inputs`,
the block's closing inputs (its header and `z_n`, §10.3), its header, its strings' `io_digest` and
its last zero-window id, so that it needs no position of the statement; it answers with the block claim
and the record's digest (below), or with the first check's refusal, and needs `admitted` for C1,
which a node reads from its public input. A child node's block is closed the same way in the node
that verifies it, at the child's layer and with its identity admitted
([recursion.md](recursion.md) §4.4).

**What a closing is equivalent to.** A closing authenticates a record it **reconstructs**: the
positions its segments walked, each position's family, window and memory commitment absorbed into
the global sponge in order, under the header it reads. It holds no caller's order or commitment
list to compare them with, where `verify_block`'s B1 holds its block to the caller's `public`. So
the equivalence is the reconstructed record's: on a block cut into supported batches, each batch's
segment made, the segments closed and every batch's setup claim held, the closing accepts exactly
when `verify_block` accepts the block whose statement is that header with the reconstructed
positions, but for the cut, which `verify_block` holds to the runs of `K` and the closing does not
(§5.1). A closing's claim names no record: the claim is the identity and the strings, exit 0, and
the record is the prover's choice (§1.1). A caller that needs a particular full record — a
differential test, or any holder of a statement — compares its **digest**: `close_segments` answers,
beside the claim, the global state digest of `glob`, which binds every position's G6a messages, the
header and the boundary (§2), and `derive_global_phase` of the caller's statement gives the same
digest exactly when the two records are one, but for a collision of the digest (§11.1).

### 10.4 Claims and the final proof

**The claims chain.** A tree's block claims, in block order, form one chain, as a statement's
positions form one walk: `h_0 = 0`, and `h_{j+1}` is `digest()` of a fresh sponge after
`append_scalars(BLOCK_CLAIM, [h_j] ++ identity_j ++ io_j)`, 24 lanes. A node carries the piece of it
under it as a segment carries a piece of the walk (§10.2): its journal's `h_start` and `h_end`, the
chain's values before and after the claims under it, in block order, and `nblocks`, their count
([recursion.md](recursion.md) §1.2). A leaf closes no block: it passes its batch's segment up open,
even where the batch is the whole block, and its chain is empty. Every block is closed by a join
([orchestration.md](orchestration.md) §3.1). A join
**links** its children's chains in order, each child's `h_start` held to the chain's value after the
claims before it and its `h_end` the value the chain goes on from, and extends the chain by the
claim of each block it closes in its place in block order among its children's claims, no child's
chain holding a block the join closes ([recursion.md](recursion.md) §4.4). A child of no claim adds
nothing and is not linked, and a node of none, every leaf among them, has `h_start = h_end = 0`. A
join's first claim fixes its `h_start`: a link's, its child's, and a closing's, the chain's value
before the closed block's claim, which the join takes from the advice; its parent's link holds it,
and at the top F6 does. So the chain from a node's `h_start` over the claims under it, in block
order, ends at its `h_end`, and a join takes each child's claims as one link, whatever their number:
its work is bounded by its fan-in. Two lists of claims that take one value of the chain to one value
are a collision of the 512-bit digest (§11.1). No description of the tree travels with the claims.

**Counts.** A join's count is its children's and its closings', at most `F` counts below `2^32` and
`F` more, far below `p`, so the sum is exact in the field, and `FINISH` holds it below `2^32` before
it packs it beside `nsegs` into one lane ([recursion.md](recursion.md) §4.6).

**The claims travel once.** No node carries the claims under it: a parent links a child by its
journal's `h_start`, `h_end` and `nblocks` alone (§10.5, [recursion.md](recursion.md) §1.2), and
only the final proof carries a claim.

A **final proof** covers one block: a top node's block and the one claim under it, written by
`verifier::proof_archive::write_final(dir, stem, vk, block, claim)` and read back by
`read_final(dir, stem)`, each file its form's bytes (§9, §10.5):

```text
<stem>.vk        the top node's VerifyingKey
<stem>.public    its PublicInputs, the block's own: input a NodeInput, output a NodeJournal (recursion.md §1)
<stem>.block     its BlockProof
<stem>.claims    its claim, (identity Fp[8], io Fp[8])
```

`verifier::verify_final(admitted, vk, block, public, claim)`, `admitted` the verifier's list of
admitted identities from a channel the prover does not control, refuses in order:

| | class | check |
| --- | --- | --- |
| F1 | `Statement` | `vk.identity` is in `admitted` |
| F2 | `Statement` | `public.input` is a `NodeInput` whose identities are `admitted`, the same list in the same order, and `public.output` a `NodeJournal` with its `fam` and `layer` |
| F3 | as `verify_block` | `verify_block(vk, block, public, layer)`, `layer` the journal's: B7 checks the top proof's own setup claims |
| F4 | `Statement` | `nsegs = 0`: no open segment |
| F5 | `Opening` | `check_setup_claim(vk, journal.setup)`: `S̃(ρ) = s` over the key's prefix |
| F6 | `Statement` | `verifier_core::check_claim`: the journal's `h_start` is 0 and its `nblocks` not 0; the chain from 0 over `claim` ends at its `h_end`; and `nblocks` is 1 |

F5 is the claim every opening below the top merged into ([recursion.md](recursion.md) §4.5):
without it no proof below is sound ([pcs.md](pcs.md) §7.3). F6 recomputes the claims chain
natively, over the final proof's claim: no node walks a claim it did not close. What
`verify_final` accepts holds under the composition assumption of
[architecture.md](../architecture.md) §4, except with §11's error summed over the tree below it.

**The strings.** A claim's `io` is `io_digest(input, output)` (§2), a digest of the two strings'
digests: no node reads a string past the one that verified its window. A final verifier that acts
on a block's input and output holds them and hashes them itself, `verifier_core::io_digest`, to
compare with the claim's `io`.

The `verifier` CLI's one form is `verifier final <admitted> <dir> <stem>` ([tools.md](../tools.md)
§6). `<admitted>` is the admitted list as a file, an identity a line as 128 lowercase hex digits,
which `proof_archive::write_admitted` writes and `read_admitted` reads. The CLI reads the four files
through `read_final`, runs `verify_final` and prints the claim once it accepts: exit 0 accepted, 1
refused, nothing printed, 2 on a usage error. The `block` form is retired, since a block's proof
alone is no final proof (§1).

### 10.5 Wire forms

In §9's encoding:

```text
NodeInput      layer u32, admitted Fp[8][16], count u32                    1,032 bytes
NodeJournal    layer u32, fam Fp[8], rho Fp2[22], s Fp2, nblocks u32, nsegs u32,
               h_start Fp[8], h_end Fp[8], segs Fp[8]                      636 bytes
Segment        identity Fp[8], kt Fp[8], glob Fp2[6], a u32, b u32,
               g_a Fp[16], at_a u32, g_b Fp[16], at_b u32, w_a Fp[8], w_b Fp[8],
               read Fp2, write Fp2, input opt<Fp[8]>, output opt<Fp[8]>     658 to 786 bytes
NodeLists      segments list<Segment>                                       beside a node proof
Record (W)     fam Fp[8], identity Fp[8], rho Fp2[22], s Fp2, |input| u32, |journal| u32,
               input ≤ 308 bytes, journal ≤ 16,380 bytes, 7 a lane         both of W's windows
```

A journal's `h_start` and `h_end` are the ends of its piece of the claims chain and `nblocks` its
count (§10.4); `NodeLists` carries the node's open segments, at most two, and no claim (§10.4).
`verifier_core::node` decodes them, refusing what §9's decoders refuse, a `count` outside `[1, 16]`,
a nonzero identity past it, a `layer` outside `[1, 255]`, a journal of more than two open segments
(§10.3), and a segment's `at_a` or `at_b` above 8. Their order puts every digest's lanes on lane
boundaries behind a public window's length word, where a node reads and writes them as lanes
([recursion.md](recursion.md) §1.1, §1.2).

**W's record** (`verifier_core::wrap`, W17) is the wrap layer's statement, its windows' only
content ([recursion.md](recursion.md) §4.8): its 504 fixed bytes, then the input in 44 lanes, then
the journal, each lane seven bytes, little-endian, its top byte zero, a lane past a string zero;
each payload a zero word, then its lanes of eight bytes, 2,047 in the input window and 409 in the
output window. `Record::read` accepts that one form. W's key carries the commitment to Akita-G's
two fixed setup-prefix columns after its circuits, which no identity digests ([pcs.md](pcs.md)
§9.1); step 11 opens them at the record's `(ρ*, s*)`, the merge of the top's batches' claims and
its journal's, so no setup claim is left to evaluate. `verifier::verify_wrap` is W's block verified
at 256 under that key, answering the record: the verifier that accepts it pins `fam` and the claim
it holds, on Ethereum the app's verifier contract, through `d` (W6).

**The Ethereum proof** is the Groth16 proof, on BN254, of the circuit that verifies W's proof
(`wrap/`, [tools.md](../tools.md) §11): `w.proof`, 384 bytes. Each point is EIP-197's 32-byte
big-endian words: a G1 point's x and y; a G2 point's x and y, each imaginary part first. Its key,
`ApogeeVerifier.Key.vk`, is 28 such words:

```text
w.proof   A G1, B G2, C G1, D G1 at byte 0x100, PoK G1 at byte 0x140           384 bytes
Key.vk    α G1, β G2, γ G2, δ G2, IC0 G1, IC1 G1, IC2 G1, G G2, GσNeg G2        28 words
```

A, B and C are Groth16's; β, γ and δ are as the setup stores them, not negated. D is the circuit's
one commitment, gnark's Pedersen commitment (BSB22) to the values its lookups check and their
counts, and PoK is D's proof of knowledge. G and GσNeg = −σ·G are the commitment's key, σ its
secret. The circuit's one public input is `d`, and its commitment adds a second to the check, `h`;
IC1 and IC2 are theirs, in order:

- `d`, the statement digest: SHA-256 of `apogee-vm/eth/v1` ‖ `fam` ‖ the identity ‖ the input's
  length, 308, as a big-endian `u32` ‖ the input ‖ the journal, `fam` and the identity 64 bytes
  each, with its top three bits cleared (`wrap/digest.go`);
- `h = SHA-256(D) mod r`, over D's 64 bytes, x then y (64 zero bytes for the point at infinity),
  `r` the order of BN254's scalar field. The lookups' challenges are drawn from `h` inside the
  circuit, `h` itself for the range checks and `h²` for the tables of d's SHA-256, so D fixes what
  they check before either is drawn. A verifier computes `h` itself; no caller supplies it. The
  Go prover hashes D the same way, by gnark's `WithProverHashToFieldFunction(sha256.New())`, not
  by gnark's default hash to field.

With `L = IC0 + d·IC1 + h·IC2 + D`, a verifier accepts when both checks hold:

```text
e(−A, B)·e(α, β)·e(L, γ)·e(C, δ) = 1        Groth16's check, D in L
e(D, GσNeg)·e(PoK, G) = 1                   PoK = σ·D
```

The second holds, under BSB22's knowledge assumption, only for a D made from the committed wires'
bases in the proving key: it binds D, and the challenges drawn from it, to the wires the circuit
checks. The two checks are two pairing calls, as gnark's own exported verifier makes them, or one
with a random `ρ`: `ρ` is SHA-256 of the 384 bytes then `d`'s 32, big-endian, mod `r`, drawn after
every point is fixed, and the verifier accepts when `E₁·E₂^ρ = 1`, `E₁` and `E₂` the two
products. The pairing's target group has prime order `r`, so where `E₂ ≠ 1` exactly one `ρ` below
`r` passes, which `q` hashes find with probability at most `q·2^−253.4` (random oracle); where
`E₂ = 1` the check is `E₁ = 1`. Multiplied without `ρ`, the two are unsound: where `G = γ`, as in
every key the ceremony seals, PoK + (d′ − d)·IC1 in place of PoK moves an honest proof for `d′` to
any `d`. `wrap export` refuses a key of other than one commitment, three IC points and no public
input committed, and a key with any of its nine points at infinity: IC1 is there when `d` is in no
constraint, and then every `d` passes. `host json` refuses a key of other than 28 words and a proof
of other than 384 bytes. Before the range checks were lookups the proof was A ‖ B ‖ C, 256 bytes,
the key α to IC1, 18 words, and the check the first alone, with `L = IC0 + d·IC1`.

**Proving.** The proof's witness is the circuit's inputs alone, in order: `d`, its public input;
the data tape's lanes, as many as W's op list reads; and W's record's 2,456 lanes, the last of its
secret inputs. The circuit, compiled from the op list, holds every check, so a batch's proof reads
no op list. `host::eth::prove` starts the Go prover, `wrap wait`, before it proves W, so that the
circuit and the proving key load while W is proved and its op list built for the data tape; then
it hands over the tape and the record ([tools.md](../tools.md) §11). How a prover builds its
witness reaches nothing a verifier checks: the verifier sees `d` and the proof alone.

**Gas.** The Suite's verifier, `ApogeeVerifier`, makes the two checks as one call with `ρ`. Under
a dev setup's key, as `wrap/verifier.json` holds, it makes six pairs: 283,247 gas a check of
`wrap/vector.json`, and 300,930 at the largest journal the vault sends, of 224 withdrawals, as
measured by the Suite's `testGasApogeeVerifier`. Under a key whose G is γ, as a ceremony's, it adds
ρ·PoK to L and makes five: est. 249,537, the five-pair path measured on a stand-in key, since a
check's gas follows its pairs and its statement's length, not the circuit's size. The proof's 384
bytes of call data add at most 6,144 gas, at 16 a byte.

## 11. The soundness error

A check that draws a challenge passes a false statement only when the draw lands in a bad set; its
**term** is that set's density for one draw, over `|E| = p² ≈ 2^128`. A proof's error is the sum of
its draws' terms, a union bound, and a tree's the sum of its proofs' and its nodes' merges. Under
Fiat–Shamir a prover picks the draw it attacks: one of density `ε` costs it about `1/ε` permutation
calls ([transcript.md](transcript.md) §5.1), and a theorem of Akita's form bounds a prover of `Q`
calls by `Q + 1` times a proof's sum ([pcs.md](pcs.md) §7.3). Binding is Module-SIS's, not a term
(§11.3).

### 11.1 The terms

| term | per | bound | page |
| --- | --- | --- | --- |
| GKR: `λ`, the rounds, `τ` | shard | below `2^14/\|E\| = 2^−114`, over a circuit's transitions at its default height | [gkr.md](gkr.md) §5.4 |
| LogUp `g` | shard | `F′ − 1` over `\|E\|` a channel of `L` lookups a row, `F′ = (L + 1)·2^n` its leaves but the padding: at most `2^−98.09`, for 239 lookups a row at `2^22` | [lookup.md](lookup.md) §8, §12.1 |
| LogUp `β` | shard | `(w − 1)·D` over `\|E\|` a channel of width `w` whose table holds `D` distinct rows, at most its committed height: the wide channels alone, `DECODER`, `GENERIC`, `RX_VALUE` and `RX_BINOMIAL`, a range channel being one column, so a window or precompile shard has none. At most `2^−102.8`, `RX_ARITH` at `2^22`; by an argument new in this revision (§11.3) | [lookup.md](lookup.md) §3, §12.1 |
| memory multiset | statement | `N` over `\|E\|` for `N` tuples, at most 85 a row and 66 more: below `2^−89.5` for any statement a verifier accepts, of at most `2^32` rows (§1.1) | [memory.md](memory.md) §4.2, §9 |
| Akita, the paper's | batch | `ε_int`, the paper's (218): at each fold its challenges' blocks over `\|C_0\|` (212), its ring reduction `2d` over `\|E\|` (210), its range-tree, relation and tensor sumchecks (213); at the root the claims' batching, `Λ − 1` over `\|E\|` for `Λ` claims (217) | [pcs.md](pcs.md) §2, §4, §7.2 |
| opening slices (R3) | | none: a slice binds as one Module-SIS instance at its width | [pcs.md](pcs.md) §4, §6 |
| whole-shell sampler (R8) | | none of its own: an accepted coordinate is uniform on `C_0`, so the challenges' terms keep `\|C_0\|`; a refusal, `2^−62.9` or `2^−65.3` a coordinate, costs completeness | [pcs.md](pcs.md) §2; [rx.md](rx.md) §2.4 |
| setup sumcheck (R4) | scan | `2·22` over `\|E\|`; a proof of `F` folds scans `F + 1` times | [pcs.md](pcs.md) §4.1, §7.3 |
| merged claims | merge | `J + 43` over `\|E\|` for `J` claims: `n_sc + 43` in a proof, 45 a node's `MERGE` | [pcs.md](pcs.md) §7.3; [recursion.md](recursion.md) §4.5 |
| evaluated terminal (R5) | batch | `2d + ⌈log₂ n_A⌉` over `\|E\|`, `d = 64`: 132 for `n_A` from 9 to 16 | [pcs.md](pcs.md) §7.2 |
| a 512-bit digest | chain, seal, Merkle root; a state handed between calls or nodes | a collision costs about `2^256` calls; two lists that take one transcript state to one state collide in its 512-bit capacity alike | [transcript.md](transcript.md) §5.1; [recursion.md](recursion.md) §6.4 items 2, 6; §11.4 |

**`β` by family.** A channel's `β` term counts its table's distinct rows, not its lookups
([lookup.md](lookup.md) §12.1): at `2^n` an execution family's `DECODER` and `GENERIC` give
`6·2^n + 3·131,169` over `|E|` however many generic lookups it makes (5 in place of 6 for
`MUL_DIV` and `ATOMICS`, whose decoder tuple has no `imm`), `2^−103.4` to `2^−103.7` at `2^22`;
`RX_IO`'s is `6·2^n`, `RX_ARITH`'s `9·2^n`, `RX_CHAL`'s `8·2^n + 3·32,833` and `RX_ROUNDS` none
([circuits.md](circuits.md) §1, [rx.md](rx.md) §5). The largest at any height is `RX_ARITH`'s at
`2^22`, a node's at that height, `2^−102.8`, and every shard's is below its own `g` term.
Counted by pairs, the previous revision's `(6 + 3·GENERIC)·4^n`, `ATOMICS` at `2^22` was
`2^−78.6` and that `RX_ARITH` `2^−80.1`.

**Akita.** (218) over the schedule's levels, as [pcs.md](pcs.md) §5.1's ledger counts it, has as its
parts the root's ring reduction, 4,096 over `|E|` (`2^−116`) whatever the batch, its claims'
batching, `Λ − 1` over `|E|`, and its root blocks over `|C_0| = 2^129.6`, which grow with the batch.
For `K` `POSEIDON2` shards at `2^22`, the largest batch a registered family makes, it is
`2^−113.05`; and the format's worst, `K` shards of 372 committed columns at `2^22`, wider than any
registry circuit, is `2^−112.74` ([pcs.md](pcs.md) §5.1). Akita-R's own terms, 445 over `|E|` a
batch with the terminal's, are `2^−119.2`.

### 11.2 A block, a node, a tree

A block's error is its shards' GKR and LogUp terms, its statement's memory term and its batches'
Akita terms. A node's is its own block's — its circuit's statement, proved in batches as any
block's — and 45 over `|E|` a `MERGE`, one a claim it takes but the first: a batch's opening's or a
child's journal's ([recursion.md](recursion.md) §4.5). The final proof's own error is its top
node's, the rest of `verify_final` drawing nothing; what it claims rests on the whole tree, whose
error is the sum over its blocks and its nodes:

```text
ε_tree   ≤  Σ_blocks ε_block  +  Σ_nodes ε_node  +  45·m/|E|              m merges
ε_block  ≤  (85·rows + 66)/|E|  +  Σ_shards (ε_GKR + Σ_channels (ε_g + ε_β))  +  Σ_batches ε_int
```

each term at most §11.1's: a statement's memory term below `2^−89.5` at the `2^32`-row cap, a
shard's GKR term below `2^−114`, a channel's `g` term at most `2^−98.09` and its `β` term at most
`2^−102.8`, and a batch's `ε_int` at most `2^−112.74`.

**Joins, counted level by level**, as [orchestration.md](orchestration.md) §3.1 makes them: a level
of `n > 1` proofs, `n = qF + r` with `0 ≤ r < F`, makes `q + [r ≥ 2]` joins and passes `q + [r > 0]`
proofs up, a last group of one passed up unjoined; a tree of one leaf makes one join, of that leaf
alone, since every block closes in a join. Five leaves at `F = 3` make a join of three and a join
of two, then the top over those two: three joins, where `⌈(L − 1)/(F − 1)⌉`, the count of a tree
of full joins alone, gives two and bounds nothing. Every join but the one-leaf tree's has two
children or more, so a tree of `L ≥ 2` leaves has at most `L − 1` joins whatever its shape: the
conservative bound. A quoted error takes the tree's actual counts, its joins level by level and its
merges, one a claim a node takes but its first (§11.1), never the bound where the counts are known.
The sum is the same at every depth up to the format's 255 layers.

A **total** is this sum at a final proof's counts: its block's rows, shards, channels and batches,
its leaves, and its joins and merges as its tree has them at `F`, counted level by level.

**W** (§10.5) adds its own block's error, Akita-G's terms in place of the batches' `ε_int`
([pcs.md](pcs.md) §9), and 45 over `|E|` a merge, one a claim it takes but the first: each of the
top's batches' and its journal's. Its `(ρ*, s*)` is opened, not evaluated, so the Ethereum
pathway's error is `ε_tree + ε_W`, beside the Groth16 proof's own (§10.5). That proof rests on
Groth16's and BSB22's assumptions, and adds two terms far below these: its lookups' checks at
challenges drawn from `h`, est. below `2^−200` for each D a prover hashes (basis: a log-derivative
check's bad challenges are at most a small multiple of its lookups and table entries, est. about
`2^22` here, out of `r` ≈ `2^253.6`: the circuit, 14,618,544 constraints in a domain of `2^24` as
measured on the dev server at e2ccee2, makes est. 3,097,164 lookups for the op list's 651,608 range
checks of two bits or more and d's 72,096 byte and carry checks, by its range checker's cost model
over a count of the list, and est. 0.65M for d's SHA-256's chunks and spreads, into est. 0.42M table
entries; d's pairs, a value and its spread compressed by a second challenge drawn from the first,
meet a row by chance below `2^−218` more, est. 0.43M pairs against at most 65,536 rows each); and,
where its two pairing checks are made as one, `2^−253.4` for each `ρ` a prover hashes.

**What dominates.** In every tree measured so far the memory argument led, then LogUp's `g`, then
its `β`, about 2 bits apart, and GKR, Akita and the merges each 11 bits or more below a total. A
statement's rows decide its memory term, so the densest round a verifier accepts is a statement's
at the cap (§1.1), `2^−89.6`: a Fiat–Shamir prover hunting the likeliest draw needs about `2^89.6`
permutation calls whatever the tree's size. LogUp's densest at any height is `2^−98.1`, 239
lookups a row at `2^22`. Counted by pairs ([lookup.md](lookup.md) §12.1's remark), `β` would lead
instead, its likeliest draw near `2^−78.6`.

### 11.3 What the figures cover

The 128 bits of [pcs.md](pcs.md) §6 are Module-SIS's: the quantum Core-SVP cost of a short kernel
vector of a view, to which binding and Akita's extraction reduce, the advantages Thm. 10.31 adds
beside `(Q + 1)·ε_int` and the setup's distance from uniform. Those of
[transcript.md](transcript.md) §5.1 are the sponge's, its capacity and digests. Neither is a
soundness error, and neither covers:

- the terms of §11.1, a draw's at most about `2^−89.6` in any statement a verifier accepts, summed
  in §11.2;
- the Fiat–Shamir loss, a prover's calls times a density;
- a quantum prover: transcript.md §5.1 counts a draw at half its bits, at most 64 for a draw from
  `E` and 44.8 at the statement cap; no proof covers one (§5.3 there), and Akita's theorem is in
  the classical random-oracle model;
- recursive composition, an assumption ([architecture.md](../architecture.md) §4);
- the paper's Fiat–Shamir budget, which [pcs.md](pcs.md) §5.1 records, a choice for the owner,
  `(λ_FS, Q_max) = (40, 2^64)`, and to which the planner holds every schedule, (219) and the
  extractor's tree bound (172): a prover of at most `2^64` permutation calls opens a false batch
  with probability at most `2^−40` beside the advantages above. It covers Akita alone, not
  §11.2's totals.

**LogUp's `β` term rests on an argument new in this revision** ([lookup.md](lookup.md) §12.1),
one tuple outside the table followed through both challenges, which awaits a second reader's
check. Its fallback, the previous revision's count of pairs, makes `β` lead every total, and
the likeliest draw `2^−78.6`, 39.3 quantum bits.

### 11.4 The order and the split closing

**The order is part of the statement.** G6a absorbs each position's family and window, with its
memory commitment, before G8; every shard's seed follows G9; a batch's O1–O2 follow its shards. A
prover choosing among interleavings chooses among statements, at the price of a global phase
each, which §11's Fiat–Shamir count already covers: no draw's density moves. Nothing else reads
the order. Each shard is checked against its own seed, `(family, index)`, and its circuit; LogUp
and GKR run per shard; the memory argument is a product over every shard's roots (10b, C5); the
occurrence rule makes the `(family, index)` pairs exactly the counts' (§1.2); a zero window's id
is the list's, by index; and which shards share an opening is, in a leaf, the prover's choice
(§5.1), Akita's batched opening being sound for any list its transcript fixes first
([pcs.md](pcs.md) §7), as O2's digests fix it, each shard's kind with it (§5.2). So a block
accepted under one interleaving has the same shards, checks and multiset under any other; only its
challenges differ.

**Kinds.** Natively nothing holds a batch to a list of kinds but O2: each digest binds its shard's
family, whose circuit in the key fixes its kind, and the schedule is the kinds' (§5.2). A node
holds each group it opens to its shard's kind by its claim chains ([recursion.md](recursion.md)
§5.1, item 5), whatever program the prover runs for it.

**The split closing.** Two different lists of G6a messages that take one global state to one state
collide in the sponge's 512-bit capacity, the argument §11.1's last row and
[recursion.md](recursion.md) §6.4 item 6 rest on; the key root, the cursor's seals and the claims
chain are seals, a Merkle root and a chain over 512-bit digests, collision-resistant alike. The
nodes of a block's batches hold every per-position rule the native verifier holds; the merges link
them; and the closing anchors both ends of the walk and draws `glob` from its last state (§10.3).
Both reconcile the roots each shard's own proof outputs (B5, C5). So a closed block's
reconstructed record is one `verify_block` accepts (§10.3). These arguments, the
occurrence rule's and the cursor's, await a second reader's check.

**Error.** The order and the split closing add no challenge, so §11.1's terms stand. A batch is
its own shards' groups and no other's, so its honest nonce fails with probability at most
`(b − a)·2^−40` ([pcs.md](pcs.md) §7.2).
