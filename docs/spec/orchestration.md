# Orchestration: the node class and the tree

How one block becomes one final proof ([proof.md](proof.md) §10.4), `recursion::prove_final`: what
is fixed (§1), the jobs (§2), the tree they form (§3) and what a schedule changes (§6). A **batch**
is a run of at most `K` shards in statement order, which is execution order, so a block's first
batches close while it still runs ([proof.md](proof.md) §1.2, §5.1). The node is
[recursion.md](recursion.md); the block prover, which opens each batch once it is complete, is
[streaming.md](streaming.md).

## 1. What is fixed

`prove_final` fixes what it proves:

- the **standard pairs**: each application family at its **standard height**, one row height a
  family, the same for every guest (§1.2);
- `K = 32`, the most shards in a batch ([proof.md](proof.md) §5.1);
- `F = 3`, the join's fan-in (`recursion::fixed::F`, §1.4);
- the node's one **class**, its numbers constants (`recursion::class`), and its two tables: the
  **leaf**'s, which verifies one batch, and the **join**'s, which verifies at most `F` node proofs
  and closes the block they complete. There are no profiles and no routing: every batch is the
  leaf's.

The class fixes a node's R-profile heights ([recursion.md](recursion.md) §2.1), its frame slots
(§2.2 there), its window height and its advice windows, and so its statement (§1.1) and what it can
verify (§1.4). Each RX family's height is on the trace-height menu ([program.md](program.md) §7),
above its part of each table and its rows in the largest run, and the frame slots and advice
windows are enough for that run. W, the wrap layer at 256 ([recursion.md](recursion.md) §4.8), is
a class of its own by the same rules (`class::WRAP`): its table is the join's over one `NODE` child
and its run one top's, so `RX_IO` and `RX_CHAL` at `2^18`, `RX_ARITH` and `RX_ROUNDS` at `2^22`,
and four advice windows, twelve shards a statement; `recursion::prove_wrap` proves it over a final
proof and the claim's strings, and `verifier::verify_wrap` checks it.

**The class's capacity** is what one node of it verifies: its frame slots but `START`'s and
`FINISH`'s, half of them `FLIP`s ([recursion.md](recursion.md) §2.3); one shard of each RX family
at its heights, every call within it; and its advice windows.

### 1.1 A node's statement

A node's statement has the same shard counts in every run of its class:

```text
INIT_TEARDOWN                                1 at the window height
ADD_SUB_LUI_AUIPC                            1 at 2^16: the driver, two rows a frame slot
PUBLIC_INPUT, PUBLIC_OUTPUT                  1 each at 2^12
ADVICE_WINDOWS                               the class's advice windows, at the window height
RX_IO, RX_ARITH, RX_CHAL, RX_ROUNDS          1 each at the class's heights
ZERO_WINDOWS                                 none: a node touches no stack and no heap
```

The host pads the advice to exactly the class's windows ([public-values.md](public-values.md) §6;
`recursion::prove::io`), so `ADVICE_WINDOWS` counts them whatever the node reads; `INIT_TEARDOWN`
and the public pair count 1 in every statement, and the driver fits one shard. A node whose run
would need a second shard of an RX family, or more advice, is not of the class: `recursion::plan`
refuses its items as beyond the capacity. Its statement order is its execution's
([proof.md](proof.md) §1.2) and may differ from run to run; its counts do not.

**A node's block is one batch**, its whole statement: its parent verifies it as one batch
([recursion.md](recursion.md) §4.3), and the class's statement is within `K` shards. A node's proof
is therefore a function of its class and its items; `K` bounds base batches, and the join's batch
bound is the node statement's shard count ([recursion.md](recursion.md) §6.4).

### 1.2 The standard pairs and `K`

Each application family has one **standard height** (`family::DEFAULT_HEIGHTS`,
[circuits.md](circuits.md) §1.1): the two are a **standard pair**, or **supported pair**
(`recursion::classes::standard_pairs`). `host::setup` sets every guest up at the standard heights
([program.md](program.md) §7), and no guest chooses another. The window families, which every config
has, are among them, the public pair at its pinned `2^12`. A block is accepted whatever subset of
the families its program declares and whatever its counts, a declared family of no shard on its
input included; a guest whose code a standard height cannot hold ([program.md](program.md) §5, §7)
has no setup.

**Batches.** A block's statement of `n` shards is cut into the batches
`[jK, min((j + 1)K, n))`, `j` from 0: runs of statement order, which is execution order — the
shards the execution fills, in fill order, then those that exist only at exit
([proof.md](proof.md) §1.2, §5.1; [streaming.md](streaming.md) §2). A batch's shards are of any
standard pairs in any mix and order, and the leaf verifies the batch as it is
([recursion.md](recursion.md) §4.3). So a block's batches, and every byte of its openings, are a
function of its statement and `K` alone; a block of at most `K` shards is one batch.

**`K` is 32** (`constants::K`). Every batch of at most `K` standard shards fits the leaf's capacity,
its table holding a root for every successor size of its class set, which covers every such batch
in any order (§1.3, §1.4); `RX_CHAL`'s `2^20` cap alone keeps `K` below about 232 at the standard
heights ([recursion.md](recursion.md) §6.4). A larger `K` makes fewer leaves a block.

### 1.3 What a table holds

Each table is a function of the standard pairs ([recursion.md](recursion.md) §5, §6.4), and each
RX family's part of it must stay below the family's height ([rx.md](rx.md) §3.2):

- the **leaf**'s, of the standard pairs and `K`: `SHARD(f, h)` and `GROUP(κ)` for every standard
  pair; `STATEMENT` at every memory commitment length a standard pair has; `ROOT(μ)`,
  `ROOT_END(μ)` and a tail for every successor size `μ` of its class set, every class a batch of
  at most `K` standard shards reaches in any order of its shards, or a conservative superset,
  since the order can move a batch's class, each shared by the classes of its size, generic over
  their rows' `ρ` ([recursion.md](recursion.md) §5.1, §6.4); the opening's walks; and the fixed
  programs. A leaf closes no block, so its table holds no closing;
- the **join**'s, of the node statement and the standard pairs: the programs that verify a node's
  one batch, the takeover and the merge of segments, the closing's header programs, which serve
  every config of standard families, and the fixed programs.

`crates/recursion/tests/capacity.rs` measures the leaf's table from its programs' records, with
every standard pair installed and without proving, and holds every part below its height (§1.4);
`prove.rs`'s `the_node_setups_build` derives both images. A table at or above a height is one whose
image does not derive (`RxTableTooShort`).

### 1.4 What a node holds

A node's run takes of its class's capacity, as the plan lays it out ([recursion.md](recursion.md)
§6.5): each RX family's rows, every call's program's, `START`'s and `FINISH`'s, and a frame row a
slot among `RX_IO`'s; its calls in the prover slots, the `FLIP` after every phase call among them;
and its advice's bytes. An item adds calls and the data they read and takes none away, so a node's
rows, calls and advice grow with its items, and `recursion::plan` refuses items past the capacity
(§2.1). Two bounds hold the node to its class:

- **The leaf holds every batch.** No batch of at most `K` standard shards, at the largest strings,
  passes the leaf's capacity: `capacity.rs` holds a bound none passes, each limit at `K` times the
  most one standard shard takes of it, beside the most a batch's opening takes at `K` shards under
  any class of its class set ([recursion.md](recursion.md) §6.4). This is the leaf's side of `K`
  (§1.2).
- **A join's work is bounded by `F`**: at most `F` children, each with one open segment, and at the
  top the block's closing (§3.1).

### 1.5 The admitted list

The **admitted list** is the two tables' identities ([program.md](program.md) §8), the leaf's then
the join's. Every node takes it in its `NodeInput` ([recursion.md](recursion.md) §1.1), whose `fam`
is the list's digest, and it is what a verifier hands `verify_final`, from its own channel
([proof.md](proof.md) §10.4), as the `verifier` CLI reads it from its `<admitted>` file
([tools.md](../tools.md) §6). The leaf's identity commits to the standard pairs and to `K`, which
its programs hold as constants.

## 2. Jobs

`prove_final(setup, io, max_in_flight)` sets the leaf and the join up, heavy, each committing its
image's setup columns, at a process's first call, and keeps both for the process: neither takes an
input, so every block's are the same. It then runs, in order, each at `max_in_flight` shards in
flight, the caller's for its machine (`prover::DEFAULT_MAX_IN_FLIGHT`, 8, for a caller without its
own), and returns the first job's refusal, `ProveError`:

| job | input | output |
| --- | --- | --- |
| the block | its setup and I/O | as each batch is opened, the batch, handed over; as the block ends, its closing inputs and claim, from the prover's summary: the streaming prover at layer 0 ([streaming.md](streaming.md)) |
| a leaf a batch | one handed-over batch | a `NodeProof` and its lists (§2.1) |
| a join | at most `F` node proofs; at the join closing the block, its closing inputs and key | a `NodeProof` and its lists (§2.1) |
| final | the top `NodeProof` and the block's claim | the final proof ([proof.md](proof.md) §10.4), once `verify_final` accepts it under the admitted list (§1.5) |

A block's **closing inputs** are what its closing reads of its statement: its **header**, all of it
but its positions — its config and counts, its strings, its exit status and its boundary — and, of
its positions, one value, `z_n`, its last `ZERO_WINDOWS` window id, 0 where it has none, which the
final cursor seals beside the counts ([proof.md](proof.md) §10.1, §10.3). Pass 1 fixes them, and
the prover's summary (`prover::BlockSummary`) returns them with the block's claim, the program's
identity and the `io_digest` of its input and journal. A join closes the block from them and the
key; no leaf reads the closing inputs or the claim. No `BlockProof` of the block is assembled.

A handed-over batch, `prover::BatchReady`, is what a leaf needs of one batch `[a, b)`:

```text
block, batch, batches   its block's place, 0, its own in batch order, and the block's batch
                        count
shards                  its shard proofs, statement positions a … b − 1
opening                 its OpeningBatch: a, b and its Opening (proof.md §5.1)
positions               each position's family, window and memory commitment, the statement's
glob                    the five memory challenges and the global state digest (proof.md §2)
start                   pass 1's boundary state at a, the segment's start (proof.md §10.2): the
                        global state (g_a, at_a), and the cursor at a, its 33 counts and its
                        last zero-window id z_a, beside their seal w_a (proof.md §10.1)
strings                 the input and the output, where it holds their public windows
key, layer              the key's handle, its identity, and the layer the block is proved at
```

It owns everything it holds and shares nothing with another batch: the key goes by its handle,
and a leaf takes the key beside it. The block prover makes it as the batch is opened and calls its
hook, `handover`, with it on the thread that opened the batch ([streaming.md](streaming.md) §2).

### 2.1 A node job

A node is proved over its table's `recursion::NodeSetup`, which `prove_final` builds once a
process:

1. `recursion::plan(table, input, items)`, or a join's `plan_join` with its closings, runs the node
   natively and lays out the frames and the advice ([recursion.md](recursion.md) §6.5). A refusal
   there is the items' `VerifyError`, or items the class does not hold — a batch of more than `K`
   shards or of a pair outside the standard pairs, or items beyond its capacity — and no VM runs.
2. The node's image and key, `recursion::NodeSetup`: the table, its image derived at the class's
   heights, the derived config held to the R-profile, and the prover's setup.
3. The streaming prover over that setup and `GuestIo { input: NodeInput, advice }`
   (`recursion::prove::io`), the plan's advice padded to the class's windows, its statement one
   batch (§1.1), at `layer` and `max_in_flight` shards in flight.
4. The `NodeProof`: the block, its `PublicInputs` and its `NodeLists` ([proof.md](proof.md)
   §10.5), at most two open segments, with the journal read back from the statement's output,
   which is the native run's or the job fails. The journal carries its claims as its piece of the
   claims chain, the chain's values at its two ends, and a count ([proof.md](proof.md) §10.4): a
   join's, for a leaf closes no block and its chain is empty.

`recursion::prove_leaf(node, admitted, items, max_in_flight)` is steps 1, 3 and 4 at layer 1, then
`verify_block` of its proof at layer 1, which holds its own opening's setup claims; `prove_join`
is a join's, its proof verified likewise at its layer. A leaf's layer is 1, a join's one more than
its highest child's, at most 255 (§3.1).

## 3. The tree

A batch's leaf needs no other batch: its inputs are its own shards' proofs and opening, handed over
as one; pass 1's boundary state at its start, the cursor's values among it, which pass 1 fixed
before pass 2 claimed any shard ([proof.md](proof.md) §10.2); and its block's key. A leaf closes no
block, so it reads no closing input and no claim. A batch whose shards the execution fills is
handed over while the block still runs; the last batches, which hold the shards that exist only at
exit, as it ends.

### 3.1 The fixed tree

The **leaves** are the block's batches in batch order, `λ_0 … λ_{M−1}`, one leaf a batch. The tree
over them is fixed by `M` and `F` (`recursion::fixed::FixedTree`):

- **Levels.** Level 0 is the leaves. While a level has more than one proof, the next level is made
  from it `F` at a time, in order, from its first: group `i` holds its proofs
  `iF … min(iF + F, L) − 1`, `L` its length. A group of two or more is one join; a group of one,
  only ever a level's last, is passed up unjoined. So a level of `n > 1` proofs, `n = qF + r` with
  `0 ≤ r < F`, makes `q + [r ≥ 2]` joins and passes `q + [r > 0]` proofs up, the count
  [proof.md](proof.md) §11.2's error takes. A block of one batch is the exception: since every
  block closes in a join, its leaf is joined alone, a join of one child. The one proof of the last
  level is the **top**, always a join.
- **Layers.** A leaf's layer is 1 and a join's one more than its highest child's, so the top's is
  at most `1 + max(1, ⌈log_F M⌉)`: within the format's 255 ([recursion.md](recursion.md) §1.4) for
  every `M` up to `F^254`.
- **Closings.** A node covers a run of consecutive leaves. The block closes in the lowest join whose
  run covers every leaf of it, the top, never in a leaf: a leaf passes its batch's segment up open,
  even where the batch is the whole block. The top merges the block's segments from its children
  into one of `[0, n)` and closes it from the block's closing inputs and key ([proof.md](proof.md)
  §10.3, [recursion.md](recursion.md) §4.4), its claim the chain's first, from 0.
- **Bounded outputs.** A node below the top passes up one open segment, its run's, merged, and an
  empty chain of claims. So every join takes at most `F` children of one segment each.
- **The top** covers every leaf, closes the block and passes up no segment. The final proof is the
  top's key and block and the block's claim, over which `verify_final` recomputes the top's chain
  ([proof.md](proof.md) §10.4, F6). `prove_final` runs `verify_final` under the admitted list
  (§1.5), the prover's check of its own tree, before it returns the final proof, which whoever
  accepts it verifies under its own list.

So the tree — each join, its children in order and its layer — is a function of the block's batch
count and `F`: no timing reaches it (§6).

## 6. What a schedule changes

Nothing that reaches a proof. A block's batches are a function of its statement (§1.2); each
opening is a function of its batch, in a transcript of its own ([proof.md](proof.md) §5.2); a
block's shard proofs and openings are the same at any shards in flight
([streaming.md](streaming.md) §5); a node's proof is the same for the same items at any thread
count and any shards in flight, and `recursion::plan` is a pure function of its inputs; and the
tree is a function of the block's batch count (§3.1). So the final proof's bytes are a function of
the block, the same at any timing and at any `max_in_flight` `prove_final` is given.
