# Orchestration: the deployment, two stages and the tree

How a list of blocks becomes one final proof ([proof.md](proof.md) §10.4): what a deployment fixes
(§1), the jobs (§2), the tree they form (§3), the two stages that run them on one machine (§4) and
on many (§5), what a schedule changes (§6), and the measurements and the release test that size a
deployment (§7). A **batch** is a run of at most `K` shards in statement order, which is execution
order, so a block's first batches close while it still runs ([proof.md](proof.md) §1.2, §5.1).
Memory is sized once, as a server starts, by counts of slots and shards over ceilings, a shard's
measured and a batch's derived over every batch the deployment admits: no job is estimated, priced
or refused for memory while it runs, and a batch past a derived ceiling is a defect of the
derivation, which fails its job (§7.1). The node is
[recursion.md](recursion.md); the block prover, which opens each batch once it is complete, is
[streaming.md](streaming.md).

## 1. The deployment

A **deployment** fixes what its servers prove:

- its **supported families**, each at its **standard height**: one row height a family, the same
  for every guest (§1.2);
- `K`, the most shards in a batch, `1 ≤ K ≤ MAX_BATCH_SHARDS` ([proof.md](proof.md) §5.1):
  **TODO**, no value yet, chosen with the server sizes (§1.2);
- `F`, the join's fan-in, at least 2 and at most what the join holds (§1.4);
- its **sizes**: per-shard ceilings measured, a batch's derived over every legal batch, and
  per-class sizes (§7.1).

With them it fixes its two node **classes**: the **leaf**, which verifies one batch, and the
**join**, which verifies at most `F` node proofs and closes the blocks they complete. There are no
profiles and no routing: every batch is the leaf's, and a block is accepted wherever its config's
families are supported at their standard heights (§1.2).

A class fixes a node's R-profile heights ([recursion.md](recursion.md) §2.1), its frame slots
(§2.2 there), its window height and its advice windows, and so its statement (§1.1), its table
(§1.3) and what it can verify (§1.4). They are chosen as the deployment is frozen: each RX family's
height on the trace-height menu ([program.md](program.md) §7), above its part of the class's table
and its rows in the class's largest run, and the frame slots and advice windows enough for that
run. They are re-derived for every deployment (§7.5). The Groth16 wrap, at layer 256 and not
built, is no class here.

**A class's capacity** is what one node of it verifies: its frame slots but `START`'s and
`FINISH`'s, half of them `FLIP`s ([recursion.md](recursion.md) §2.3); one shard of each RX family
at its heights, every call within it; and its advice windows. `recursion::cost` counts what a node
takes of it from the plan's native run, without running the VM (§1.4).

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
([recursion.md](recursion.md) §4.3), and a class's statement is within `MAX_BATCH_SHARDS` shards.
A node's proof is therefore a function of its class and its items; `K` bounds base batches alone,
and the join's batch bound is the larger node statement's shard count ([recursion.md](recursion.md)
§6.4).

### 1.2 Supported families and `K`

A deployment names its supported families, each once and at its standard height: a **supported
pair**. Every guest of the deployment uses that height for that family, and no guest chooses
another. The window families, which every config has ([program.md](program.md) §7), are among
them, the public pair at its pinned `2^12`. A guest bound for the deployment is set up at the
standard heights (`ProgramParams::heights`, [program.md](program.md) §7), and a block is
**supported** where every family of its config is a supported pair: it is accepted whatever subset
of the supported families its program declares and whatever its counts, a declared family of no
shard on its input included. A block whose config has a family the deployment does not support, or
a supported family at another height, is refused before any job, `TreeError::Unsupported` (§4.6),
and a guest whose code a standard height cannot hold ([program.md](program.md) §5, §7) has no setup
at it. No other refusal depends on a guest's config.

**Diagnostics.** `tree::Deployment::check_guest(program)` names, before any setup, each standard
height a guest cannot meet: an instruction family's code past its height
([program.md](program.md) §5), a family the deployment does not support, and the image's file bytes
past window 0, which at the standard window height `2^18` spans 960 KiB from `RAM_ORIGIN`
(`ImageOutsideWindow`, [program.md](program.md) §7). Each is a compatibility limit of the
deployment, never of a workload, reported by name rather than met as a setup's failure.

**Batches.** A supported block's statement of `n` shards is cut into the batches
`[jK, min((j + 1)K, n))`, `j` from 0: runs of statement order, which is execution order — the
shards the execution fills, in fill order, then those that exist only at exit
([proof.md](proof.md) §1.2, §5.1; [streaming.md](streaming.md) §2). A batch's shards are of any
supported pairs in any mix and order, and the leaf verifies the batch as it is
([recursion.md](recursion.md) §4.3). So a block's batches, and every byte of its openings, are a
function of its statement and `K` alone; a block of at most `K` shards is one batch.

**`K` — TODO.** `K` is a parameter of the deployment with no value yet, to be chosen with the
server sizes. A block slot, whose size grows with `K` as `2K·H + O_K` (§4.1), must fit the servers
the deployment runs on (§4.4), and every batch of at most `K` supported shards must fit the leaf's
capacity, its table holding a root for every successor size of its class set, which covers every such batch in
any order (§1.3, §1.4); `RX_CHAL`'s `2^20` cap alone keeps `K` below about 232 at the standard
heights ([recursion.md](recursion.md) §6.4). A larger `K` makes fewer leaves a block. `K` is chosen
only after the gate of [recursion.md](recursion.md) §6.4 passes at it, the leaf's table emitted over
its class set and measured, rows and worst run, and §7's sizes give both sides at each candidate.

### 1.3 What a table holds

A class's table is a function of the deployment ([recursion.md](recursion.md) §5, §6.4), and each
RX family's part of it must stay below the family's height ([rx.md](rx.md) §3.2):

- the **leaf**'s, of the supported pairs and `K`: `SHARD(f, h)` and `GROUP(κ)` for every supported
  pair; `STATEMENT` at every memory commitment length a supported pair has; `ROOT(μ)`,
  `ROOT_END(μ)` and a tail for every successor size `μ` of its class set, every class a batch of
  at most `K` supported shards reaches in any order of its shards, or a conservative superset,
  since the order can move a batch's class, each shared by the classes of its size, generic over
  their rows' `ρ` ([recursion.md](recursion.md) §5.1, §6.4); the opening's walks; and the fixed programs. A leaf closes no
  block, so its table holds no closing;
- the **join**'s, of the two classes' statements and the supported pairs: the programs that verify
  a node's one batch of either class, the takeover and the merge of segments, the closing's header
  programs, which serve every config of supported families, and the fixed programs.

`crates/recursion/tests/capacity.rs` measures each class's table from its programs' records, with
every supported pair installed and without proving, and holds every part below its height: a light
check, run before the heights are fixed (§7.2). A table at or above a height is a class whose image
does not derive (`RxTableTooShort`). A deployment whose tables do not fit is not frozen, and the
fit goes back to the owner as a question, with [recursion.md](recursion.md) §6.4's levers in their
order.

### 1.4 What a node costs

`recursion::cost(table, input, items)`, at a class's table, runs the plan's native run
([recursion.md](recursion.md) §6.5) and counts what the plan lays out. It refuses what the plan
refuses but the capacity — the native run's refusal, and a call whose program is not in the table
— and its `Cost` holds:

```text
rows      each RX family's rows: every call's program's, START's and FINISH's, and a frame row a
          slot among RX_IO's; its permutations are RX_ROUNDS' rows over 16
calls     its calls in the prover slots, the FLIP after every phase call among them
advice    its advice's bytes, as the plan lays them
table     each RX family's part of the class's table
```

`Cost::over` is the first limit of the class the node passes — in the plan's order the frame
slots, the advice windows and one shard of each RX family, then the table's — and `Cost::fits` is
that there is none. An item adds calls and the data they read and takes none away, so a node's
rows, calls and advice grow with its items. Two bounds hold a deployment to its classes, each a
light check (§7.2):

- **The leaf holds every batch.** No batch of at most `K` supported shards, at the largest
  strings, passes the leaf's capacity: `capacity.rs` holds a bound none passes, each limit at `K`
  times the most one supported shard takes of it, beside the most a batch's opening takes at `K`
  shards under any class of its class set ([recursion.md](recursion.md) §6.4). This is the leaf's
  side of `K`'s choice (§1.2).
- **The join holds `F`.** A join takes at most `F` children, each with at most two open segments
  and one link of claims, and closes at most `F` blocks, at most one ending in each child (§3.1).
  `recursion::cost::fan_in(table)` is the most children a join of the class holds at that, a
  closing at the largest header for each child; `F` is at most it, and `Deployment::new` refuses
  a larger one (§1.5). A child at its most, `recursion::cost::worst_child`, is its proof's batch
  over the node statement the table's leaf verifies, at its own successor size, its public strings
  a node's input and journal; `OPEN(0, NODE)` of its header and `CLOSE(0, NODE)`; the takeover;
  two open segments, each with a `PASS`; its claims' link; and one closing at the table's largest
  base header, each program at its costliest sponge position. The standard pairs' join at `N22`
  holds `F ≤ 3`: a child takes about 1.14 million `RX_ARITH` rows, most of them its batch, and
  three take 81.8% of `2^22` (`crates/recursion/tests/cost.rs`).

`recursion::cost::Price::of(class)` forecasts a node's proof in CPU-seconds from three of the
prover's rates — GKR cells, committed entries and opening successor entries a CPU-second — over
its class's statement at its heights. A node proves that statement whatever it verified, its
padding rows proved as any other ([gkr.md](gkr.md) §4.3), so the price is one a class; its rates
are calibration (§7.5).

### 1.5 A deployment

`tree::Deployment` holds the supported pairs, `K` and `F`; for each class, its table, the program
its image derives — the class's R-profile at its heights, or the deployment is refused — and its
identity ([program.md](program.md) §8), one a table; and its sizes, `tree::Sizes`, measured and
derived, which the release test records for the deployment as it is frozen (§7.1). A deployment is
refused where a family is named twice, a window family is missing, `K` is outside
`[1, MAX_BATCH_SHARDS]` or `F` is below 2, before any table is made; then where a class's table
fails (§1.3), or `F` passes the join, `F` above `recursion::cost::fan_in` of its table (§1.4,
`DeploymentError::Join`), before any image is derived; then where a class's image or identity
fails.

The **admitted list** is the two classes' identities, the leaf's then the join's.
`Deployment::input(layer)` is the `NodeInput` every node of the deployment takes at `layer`
([recursion.md](recursion.md) §1.1), whose `fam` is the list's digest, and the list is what a
verifier of the deployment hands `verify_final`, from its own channel ([proof.md](proof.md)
§10.4), as `FinalProof::verify` takes it (§4.6) and the `verifier` CLI reads it from its
`<admitted>` file ([tools.md](../tools.md) §6). The leaf's identity commits to the supported pairs
and to `K`, which its programs hold as constants; the job's record carries `K` and `F` beside the
list (§4.6).

## 2. Jobs

| job | input | output | runs |
| --- | --- | --- | --- |
| `Block(b)` | block `b`'s setup and I/O | its key in storage before its first batch is handed over; as each batch is opened, the batch, handed over (§4.2); as the block ends, its closing inputs and claim, from the prover's summary, to storage, the claim at its place in submission order | the streaming prover at `K` and `s`, at layer 0, in a block slot (§4.1) |
| `Leaf(β)` | one handed-over batch `β` | a `NodeProof` and its lists, to storage | §2.1, in a leaf slot (§4.2) |
| `Join(children, closings)` | at most `F` node proofs; for each block it closes, the block's closing inputs and key and the claims chain before it | a `NodeProof` and its lists, to storage | §2.1, in a join slot (§4.3) |
| `Final` | the top `NodeProof`, and every block's claim from storage, streamed in submission order | the final proof ([proof.md](proof.md) §10.4) | `verify_final` once, then the archive, within one join slot's room |

A block's **closing inputs** are what its closing reads of its statement: its **header**, all of it
but its positions — its config and counts, its strings, its exit status and its boundary — and, of
its positions, one value, `z_n`, its last `ZERO_WINDOWS` window id, 0 where it has none, which the
final cursor seals beside the counts ([proof.md](proof.md) §10.1, §10.3). Pass 1 fixes them, and
the block slot puts them in storage with its claim, the program's identity and the `io_digest` of
its input and journal (§3.1), when the block ends, from the prover's summary
(`prover::BlockSummary`): nothing reads either before the barrier. The block's key, its setup's,
is in storage before its first batch is handed over. A join closes the block
from them and the key; no leaf reads the closing inputs or the claim, and a leaf reads the key from
storage by its handle (below). A block is never assembled whole: its slot keeps nothing of a batch
past the batch's hand-over (§4.1), and no `BlockProof` of it exists.

A handed-over batch, `prover::BatchReady`, is what a leaf needs of one batch `[a, b)`:

```text
block, batch, batches   its block's place in submission order, its own in batch order, and the
                        block's batch count
shards                  its shard proofs, statement positions a … b − 1
opening                 its OpeningBatch: a, b and its Opening (proof.md §5.1)
positions               each position's family, window and memory commitment, the statement's
glob                    the five memory challenges and the global state digest (proof.md §2)
start                   pass 1's boundary state at a, the segment's start (proof.md §10.2): the
                        global state (g_a, at_a), and the cursor at a, its 33 counts and its
                        last zero-window id z_a, beside their seal w_a (proof.md §10.1)
strings                 the input and the output, where it holds their public windows
key, layer              the key's handle, its identity, under which storage holds the block's
                        key, and the layer the block is proved at
```

It owns everything it holds and shares nothing with its block slot or another batch: the key goes
by its handle, and a leaf loads the key from storage into its own slot (§4.2). Its **bytes**,
`BatchReady::bytes`, are what it holds at allocated capacity: its proofs, its opening, its part of
the statement, its boundary state with the cursor's values, its strings and its handle. The block
prover makes it as the batch is opened and calls its hook, `handover`, with it on the thread that
opened the batch ([streaming.md](streaming.md) §2; §4.1); `handover` returns once the queue has
admitted it, which is the hand-over.

### 2.1 A node job

`tree::NodeSetup::prove(class, layer, items, max_in_flight)`, of `recursion::prove`'s parts, runs
over the server's `tree::NodeSetup`, built once as the server starts (§4.4): each class's
`recursion::NodeSetup` from its table and program (§1.5), its key's identity held to the
deployment's, and the admitted list.

1. `recursion::plan(table, input, items)`, at the class's table, runs the node natively and lays
   out the frames and the advice ([recursion.md](recursion.md) §6.5). A refusal there is the
   items' `VerifyError`, or items the class does not hold — a batch of more than `K` shards or of
   a pair the deployment does not support, or items beyond its capacity — and no VM runs.
2. The node's image and key, `recursion::NodeSetup`: the table, its image derived at the class's
   heights, the derived config held to the R-profile, and the prover's setup.
3. The streaming prover over that setup and `GuestIo { input: NodeInput, advice }`
   (`recursion::prove::io`), the plan's advice padded to the class's windows, its statement one
   batch (§1.1), at `layer` and `max_in_flight` shards in flight, the server's `s_L` or `s_J` (§4).
4. The `NodeProof`: the block, its `PublicInputs` and its `NodeLists` ([proof.md](proof.md)
   §10.5), at most two open segments, with the journal read back from the statement's output,
   which is the native run's or the job fails. The journal carries its claims as its piece of the
   claims chain, the chain's values at its two ends, and a count (§3.1): a join's, for a leaf
   closes no block and its chain is empty.

`recursion::prove_node(setup, input, items)` is steps 1, 3 and 4, and `recursion::prove_leaf(setup,
admitted, items)` a leaf's: the node at layer 1, then `verify_block` of its proof at layer 1, which
holds its own opening's setup claims. A leaf's layer is 1, a join's one more than its highest
child's, at most 255 (§3.1).

## 3. The tree

| edge | from | to | when |
| --- | --- | --- | --- |
| E1 | `Block(b)` | the `Leaf` of its batch `j` | batch `j` is opened and handed over, and a leaf slot takes it (§4.2) |
| E2 | `Block(b)` | the `Join` closing `b`, and `b`'s leaves for its key | its key in storage before its first batch is handed over; its closing inputs and claim in storage once it ends, before the barrier |
| E3 | every `Leaf` | stage 2 | the barrier: every leaf of the workload has finished (§4.3) |
| E4 | a `Leaf` or a `Join` | the `Join` taking it | its `NodeProof` is in storage, past the barrier |
| E5 | the top | `Final` | one proof covers every leaf |

A batch's leaf waits for no other batch, of its block or of another: its inputs are its own
shards' proofs and opening, handed over as one; pass 1's boundary state at its start, the cursor's
values among it, which pass 1 fixed before pass 2 claimed any shard ([proof.md](proof.md) §10.2);
and its block's key, in storage before any of its batches was handed over
(E2). A leaf closes no block, so it reads no closing input and no claim, and stage 1 has no
dependency across blocks. A batch whose
shards the execution fills is handed over while the block still runs; the last batches, which hold
the shards that exist only at exit, as it ends.

### 3.1 The fixed tree

The **leaves** are the workload's batches in submission order — block 0's in batch order, then
block 1's, and so on — `λ_0 … λ_{M−1}`, one leaf a batch. The tree over them is fixed by `M`
and `F`:

- **Levels.** Level 0 is the leaves. While a level has more than one proof, the next level is made
  from it `F` at a time, in order, from its first: group `i` holds its proofs
  `iF … min(iF + F, L) − 1`, `L` its length. A group of two or more is one join, whatever blocks
  its proofs carry, for nothing else cuts a group (bounded outputs, below); a group of one, only
  ever a level's last, is passed up unjoined. So a level of `n > 1` proofs, `n = qF + r` with
  `0 ≤ r < F`, makes `q + [r ≥ 2]` joins and passes `q + [r > 0]` proofs up, the count
  [proof.md](proof.md) §11.2's error takes. A workload of one leaf is the exception: since every
  block closes in a join, its leaf is joined alone, a join of one child. The one proof of the last
  level is the **top**, always a join.
- **Layers.** A leaf's layer is 1 and a join's one more than its highest child's, so the top's is
  at most `1 + max(1, ⌈log_F M⌉)`: within the format's 255 ([recursion.md](recursion.md) §1.4) for
  every `M` up to `F^254`.
- **Closings.** A node covers a run of consecutive leaves. A block closes in the lowest join whose
  run covers every leaf of it, never in a leaf: a leaf passes its batch's segment up open, even
  where the batch is the whole block. That join merges the block's segments from its children into
  one of `[0, n)` and closes it from the block's closing inputs and key ([proof.md](proof.md) §10.3,
  [recursion.md](recursion.md) §4.4). Each block a join closes ends in one of its children, and at
  most one ends in each: a leaf child holds one batch, and a join child has closed every block
  whose leaves it covers, so only a block that began before its run can end in it. So a join closes
  at most `F` blocks: at level 1 a leaf child can hold one whole block, and higher up the blocks it
  closes span the boundaries between its children, at most `F − 1`, beside one a leaf passed up
  unjoined may hold.
- **Bounded outputs.** A node passes up at most two open segments: a leaf its batch's one; a join
  one for each block that crosses an end of its run, each merged from that block's segments within
  it. Only a join's journal holds block claims, by its piece of the claims chain, the chain's values
  at its two ends, and a count, never by a list ([proof.md](proof.md) §10.4); a leaf's chain is
  empty. A join takes each
  child's claims as one link and puts the claim of each block it closes in its place in block order
  among them, so the chain keeps submission order ([recursion.md](recursion.md) §4.4). So every
  join takes at most `F` children of at most two segments and one link each, and closes at most `F`
  blocks, whatever the workload: the bound `F` is held to (§1.4) is the most any join meets.
- **The claims chain.** The workload's claims form one chain in submission order
  ([proof.md](proof.md) §10.4). Only joins close blocks, and every join runs in stage 2, past the
  barrier (§4.3), when every block has ended and its claim is in storage (§2). So the
  chain's value before every block is known before any join is proved: the server computes them in
  one pass over the claims in submission order as stage 2 begins. A join whose first claim is a
  block it closes starts its chain at that block's value; any other join's chain starts at its
  first child's with a claim.
- **The top** covers every leaf, so every block is closed at or below it and it passes up no
  segment. `Final` assembles the final proof: the top's block and public input and every block's
  claim in submission order, over which `verify_final` recomputes the top's chain
  ([proof.md](proof.md) §10.4, F6). No node proof carries a claim: each block's job persists its
  claim once, at its place in submission order (§4.3), and `Final` streams them from storage,
  through F6's one pass and into the final proof's `.claims`, one claim at a time, so its memory is
  the top's proof and a claim, within a join slot's room whatever the workload's length. It runs
  `verify_final` under the deployment's admitted list, the prover's check of its own tree, and its
  answer is the final proof, which whoever accepts it verifies under its own list (§4.6). A workload
  of one block of one batch is one leaf, its top a join of that leaf alone.

So the tree — each join, its children in order, its closings and its layer — is a function of the
blocks' batch counts and `F`: no timing, slot count or server reaches it (§6).

## 4. Two stages on one machine

A **server**, `tree::Server`, runs one deployment on one machine. Its parameters are preloaded and
held to the machine once, as it starts (§4.4): nothing about memory is estimated or decided while
it runs, and memory a job does not use stays idle. A workload runs in two stages with a **barrier**
between them:

1. **Stage 1, shards to leaves.** Block slots prove the blocks and open their batches (§4.1), a
   handover queue bounded in bytes passes the batches on, and leaf slots prove one leaf a batch
   (§4.2).
2. **Stage 2, aggregation.** Join slots prove the fixed tree's joins (§4.3). It starts only once
   every leaf of the workload has finished, so it waits for the slowest leaf.

Each stage is sized against the whole machine on its own (§4.4), so a server runs one stage at a
time, across workloads as within one (§4.3): a workload's stage 1, then its stage 2, then the next
workload's stage 1, never two at once. What crosses the barrier waits in storage, the blocks'
closing inputs, keys and claims among it, from which stage 2 computes the claims chain (§3.1).

| parameter | stage | |
| --- | --- | --- |
| `B` | 1 | block slots: blocks proved at once |
| `s` | 1 | a block slot's shards in flight, in each pass |
| `n_L`, `s_L` | 1 | leaf slots, and a leaf's shards in flight |
| `Q` | 1 | the handover queue's bound, in bytes |
| `n_J`, `s_J` | 2 | join slots, and a join's shards in flight |
| `reserve` | 1, 2 | the memory beside the slots and the queue, in bytes (§4.4) |

They are `tree::ServerParams`, each count at least 1. The cores are none of them: every job's data
parallelism is rayon's global pool, which the running jobs share ([streaming.md](streaming.md) §5).

### 4.1 Stage 1: block slots

A free block slot takes the next block in submission order — none while a hand-over waits (§4.2)
— loads the block's program setup, its key and setup openers, and proves it, at `s` shards in
flight in each pass ([streaming.md](streaming.md) §2). A slot holds its own block's setup alone, and
releases it with the block, whatever of its batches still wait: a handed-over batch holds its key's
handle, not the key (§2). What setups share per family, each supported family's circuit at its
standard height, the server loads once, in `reserve` (§4.4).

1. **Pass 1** executes the block, commits each shard's `M` columns as it fills, and fixes the
   statement, its order and its closing inputs, which go to storage with the block's claim when
   the block ends (§2). Then, in one pass over the statement, it computes the boundary state at each batch's
   first position, the cursor's values with their seal ([proof.md](proof.md) §10.1, §10.2).
2. **Pass 2** executes again and claims the shards in statement order, which is the order they
   fill in, at most `s` at a time and under the pause rule (below). A proved shard keeps its
   **held part** — its committed columns, its `M` and `W` openers, and its proof, point, values
   and digest — until its batch is opened, and its proof until the batch is handed over.
3. **The openings.** The slot opens its block's batches itself, in order and one at a time, each
   once it is **complete**, every shard of it proved ([streaming.md](streaming.md) §2): the worker
   whose shard completes a batch opens it once every batch before it is handed over, a batch
   completed meanwhile waiting for the thread that hands the one before it over; a window round's
   batches, the thread that ran the round. That thread opens the batch, the last use of its
   columns, which it then drops, and hands it over (§4.2), waiting until the queue admits it; only
   then is the next opened. Each slot opens its own batches, and no opening runs for another slot;
   no shard, column or batch leaves memory for disk.

The block ends when its last batch is handed over, and the slot keeps nothing of it.

**The pause rule.** A claim of a shard in batch `m` waits until batch `m − 2` has been opened and
handed over. The claim waits on its worker's thread, before it takes the shard, holding no shard
and no lock; the shard stays unclaimed, and the executor, which steps only for a claim
([streaming.md](streaming.md) §5), waits with it. A window round, which claims the shards that
exist only at exit, makes its claims before it starts, as many as the rule admits up to `s` and at
least one: it begins once the round before it has ended, its openings and hand-overs with it, so
every batch before its first shard's is handed over. The batches a round completes are opened and
handed over by the thread that ran it once its tasks have ended, so no task of rayon's pool waits.

**What a block slot holds.** Let `h` be the oldest batch not handed over. Every batch below `h` is
handed over and holds nothing in the slot, and a claimed shard's batch `m` has `m − 2 < h`: only
the shards of batches `h` and `h + 1` are held, at most `2K`. With §7.1's ceilings — `E`, the rest
of a block slot: its block's program setup, the executor at the VM's largest memory image with one
filled shard's rows a supported family waiting, however many one call fills, since emission is
incremental ([streaming.md](streaming.md) §4), and the block's statement, closing inputs and
boundary states; `W₁` and `W`, the largest pass-1 and pass-2 peak of one supported shard, `W` its
held part included; `H`, the largest held part of one supported shard: its committed columns, its
`M` and `W` openers, and its proof, point, values and digest; and `O_K`, the most an opening of at
most `K` supported shards, in any mix and order, holds beside their held parts, its proof included,
derived over every such batch (§7.1) —

```text
RAM_slot = E + max(s·W₁, s·W + 2K·H + O_K)
```

bounds the slot in either pass: pass 1 holds no shard past its commitment, and pass 2 its shards in
flight, two batches' held parts and one opening. While `h` waits to be handed over, its columns
are gone and its proofs and opening, within its held parts and `O_K`, wait in their place. Nothing
in it grows with the block: `E` counts the block's statement at the statement's row cap, `2^32`
rows ([proof.md](proof.md) §1.1), which pass 1 holds before it keeps each commitment, the exit's
window shards counted as far as the run knows them ([streaming.md](streaming.md) §2), and a setup
of every supported family.

### 4.2 The handover queue

One queue serves every block slot and every leaf slot. The batches in it hold at most `Q` bytes, a
batch's bytes its `BatchReady::bytes` (§2). A batch's **age** is its block's place in submission
order, then its own in batch order: the lower, the older.

- **Hand-over.** An opened batch is admitted when no older batch waits to be and its bytes fit
  beside the queue's. Otherwise it waits, and its slot with it: the slot opens no next batch, and
  by the pause rule its claims stop two batches on. The bound holds active blocks as well as new
  ones: while any hand-over waits, no block slot takes a new block.
- **Leaves.** A free leaf slot takes the oldest batch in the queue, whose bytes then leave the
  queue's count and are the leaf's (`R_L`, §4.4). A leaf needs only its batch, pass 1's boundary
  state at its start and the cursor's values there among it, and its block's key, which it loads
  from storage by the batch's handle into its own slot and frees when it ends: no other batch, leaf
  or block, no closing input or claim, and nothing of stage 2. The key is in storage before the
  block's first batch is handed over (E2). So a leaf with its batch starts and runs to its end,
  waiting for nothing, and the leaves always drain the queue.
- **Freed bytes go to the oldest waiting batch first.** When a leaf takes a batch, the waiting
  batches are admitted in age order while each fits; a younger one is never admitted past an older
  one that waits, though it would fit.
- **`Q` is at least `P`**, the bound §7.1 derives on every legal batch's bytes, so every batch
  fits an empty queue. A batch over `P`, which only a defect of the derivation makes, is refused as
  it is handed over, a sizing-invariant error (§4.6), and never waits for room it cannot have.

**The oldest batch finishes.** However later batches fill the queue, an older batch that waits is
admitted and proved: once it waits, only older batches enter the queue before it, of which a
workload has finitely many; the leaves take the queue's batches oldest first, each needing nothing
but itself; and with `Q ≥ P` it fits once the queue is empty, if not before. Admitted, it is taken
after the older batches in the queue, and its leaf runs.

### 4.3 Stage 2 and the barrier

When every block has ended, the queue is empty and every leaf has finished, stage 1 ends and its
slots and queue are released. Every leaf's proof is then in storage, as every block's closing
inputs, key and claim are, and the server computes the claims chain's value before each block, in
one pass in submission order (§3.1). Stage 2 proves the fixed tree's joins (§3.1) in `n_J` join
slots, each at `s_J` shards in flight: a join is ready once all its children exist, and ready joins
start by level, then in order, as join slots free. A join reads its children, its closings' closing
inputs and keys and the claims chain before each block it closes from storage, and its proof goes
to storage until the join taking it starts. When the top exists, `Final` runs alone, within a join
slot's room, streaming the claims (§3.1).

**One stage at a time.** A server runs one stage at a time, across workloads as within one. A
workload's stage 2 starts only once its stage 1 has ended, at the barrier, and the next workload's
stage 1 starts only once that stage 2 has ended with its `Final`: a server never starts a stage 1
while a stage 2 runs, nor a stage 2 while a stage 1 runs. A workload submitted meanwhile waits,
holding nothing. So at any moment the machine holds one stage's slots and nothing of the other,
which is what each stage's side of the startup check assumes (§4.4).

**What storage keeps.** A node proof and its lists, its open segments alone, from its job's end
until its reader starts — the join taking it, or `Final`; a block's closing inputs and key, until
the join closing the block has started, every leaf of it having loaded the key before the barrier;
each block's claim, persisted once by its block's job at its place in submission order, the one
record of the claims, from the block's end until the final proof is written; and the claims
chain's value before each block, from the barrier until the join closing the block has started
(§3.1). Storage is outside both stages' memory and holds nothing but these.

### 4.4 The startup check

`tree::Server::start(deployment, params)` builds the deployment's two node setups once (§2.1) and
holds `params` to the machine. It refuses to start, `tree::StartError`, unless each stage fits the
whole machine on its own, as one stage at a time lets it (§4.3):

```text
stage 1    B·RAM_slot + Q + n_L·R_L(s_L) + reserve  ≤  memory
stage 2                 n_J·R_J(s_J) + reserve  ≤  memory
```

and `Q ≥ P` and `reserve ≥ D`. `RAM_slot` is §4.1's at the deployment's `K` and the server's `s`;
`R_L(s_L)` and `R_J(s_J)` are a leaf's and a join's sizes at those shards in flight, each its job
whole — its inputs, a leaf's block's key among them, its plan and its node prover; `P` is the
most any legal batch holds; and `D` what the server loads once, the two node setups and what program
setups share per family (§4.1, §7.1). `reserve` is what the machine keeps beside the slots and the
queue: `D`, the caller's inputs, the allocator's share and the system's. `memory` is the machine's,
read once as the server starts (`prover::machine_memory`: `MemTotal` lowered to the process's cgroup
`memory.max` on Linux, `hw.memsize` on macOS); a machine whose memory does not read does not start.
Nor does a server whose deployment has no measured size where its parameters read one — `R_L` at
`s_L`, `R_J` at `s_J` — or whose sizes were measured with fewer threads than its pool has (§7.1).

**What is resident.** Beside `D`, a guest's allocations are held by one owner each, inside that
owner's size: a block slot's program setup, its key and openers with it, in `E` (§4.1), freed with
the block; a leaf's block's key, in `R_L`, loaded by the batch's handle and freed with the leaf
(§4.2); a join's closings' keys, in `R_J`. A handed-over batch holds no key but its handle (§2), so
no batch waiting in the queue keeps a guest's allocation alive, whatever guests its block slot has
moved on to, and storage, which holds the keys, is outside memory (§4.3).

A server that starts holds both bounds by construction. A slot's size is its ceiling, held whether
or not its job reaches it, and memory a job leaves unused is idle, never lent to another. No job is
estimated, priced or promised memory; none is grown, requeued or refused for memory; and none waits
for memory, only for its inputs, a slot, the pause rule or room in the queue.

### 4.5 No deadlock

A workload's waits are these: a claim, for the pause rule; a complete batch, for the batch before it
to be handed over; a hand-over, for room in the queue; a free block slot, while a hand-over waits; a
free leaf slot, for a batch; stage 2, for the barrier; a join, for its children and a join slot; and
a workload's stage 1, for the stage 2 before it to end (§4.3). None is made on rayon's pool or under
a lock — a claim waits on its worker's thread before it takes a shard, a window round claims before
it starts, and a hand-over waits on the thread that opened its batch, a worker or the thread that
ran a window round — so a waiting thread holds no shard, no lock and no thread of the pool that an
opening, a shard or a leaf needs ([streaming.md](streaming.md) §5). No wait closes a cycle:

1. **Within a slot.** Let `h` be the oldest batch not handed over. Every batch below `h` is handed
   over, so the pause rule admits every claim in batches `h` and `h + 1`. Claims follow statement
   order, so while batch `h` has an unclaimed shard the next claim is in batch `h`, and is
   admitted. A claimed shard is worked to its end without waiting: its worker fills it, stepping
   the executor if it must, and proves it, needing nothing of another shard, batch or slot. So
   batch `h` completes; its opening needs no claim, no lock a waiter holds and no other slot, so it
   ends; and its hand-over ends, by item 2. The oldest batch not handed over is then `h + 1`, and
   by induction every batch of the block is handed over. Every wait in a slot leads to its oldest
   batch's hand-over, and from there to the queue.
2. **Between a slot and the queue.** Every legal batch holds at most `P` bytes, a bound derived
   from the format over every mix, order and length the deployment admits, not a measurement of
   some (§7.1), and `Q ≥ P`: so every batch fits an empty queue at once, and a hand-over waits only
   while the queue is not empty. A queue that is not empty loses its oldest batch whenever a leaf
   slot frees, and leaf slots free: `n_L ≥ 1`, and a leaf with its batch waits for nothing (§4.2).
   So the oldest waiting batch is admitted (§4.2, "The oldest batch finishes"), then the next, and
   every hand-over ends. A batch over `P`, which only a defect of the derivation makes, waits for
   nothing: the queue refuses it as it is handed over, `TreeError::Sizing`, and the run stops,
   ending every wait (§4.6). So no hand-over waits on room it can never have, as one larger than an
   empty queue would.
3. **Across stages.** Stage 1 waits for nothing of stage 2: no block, hand-over or leaf reads a
   node proof, and a leaf's proof goes to storage. By items 1 and 2 every block a slot takes ends,
   and a free block slot waits only while a hand-over waits, which ends; with `B ≥ 1` every block
   is taken, every batch is handed over and taken, and every leaf ends. So the barrier is reached,
   and stage 2's wait on the end of stage 1 ends. The other wait between stages, a workload's
   stage 1 on the stage 2 before it, ends with that stage 2, by item 4, which waits for nothing of
   a later workload.
4. **In stage 2's fixed DAG.** The joins are the fixed tree's (§3.1). A join's children are proofs
   of the level below it, so its edges point down the levels and close no cycle. A join starts
   with every input it reads already in storage, holds one join slot, and
   waits for nothing until it ends and frees it. At the barrier every leaf exists; once a level's
   proofs all exist, each join of the next level is ready; with `n_J ≥ 1`, by induction over the
   levels every join runs, and then `Final`. A join slot may idle while a level's last joins wait
   for their children, but no job waits on one that waits on it.

### 4.6 Failure, the record and the entry points

- **Failure.** A job's error stops the run: every wait ends, as the pipeline's stop ends a claim's
  ([streaming.md](streaming.md) §5); no job starts after it; a block slot stops at its next claim
  or hand-over, and a running node job runs to its end; and the run returns the earliest error in
  submission order among the jobs that failed. No final proof is written. A block's error is its
  prover's ([streaming.md](streaming.md) §1, §2), a node job's its plan's refusal or its prover's
  (§2.1), and `Final`'s, `verify_final`'s refusal of the top, the tree's own error. None depends on
  the machine or the server's parameters: there is no capacity error.
- **Sizing invariants.** A batch whose `BatchReady::bytes` pass `P`, refused by the queue as it is
  handed over, or whose opening allowance passes `O_K`, refused by its prover before it opens
  (`ProverError::Sizing`), is `TreeError::Sizing { block, batch, size, bound }`: a failure as any
  job's, every wait ending and every waiter woken, named as the derivation's defect (§7.1), never
  the workload's and never a wait. A deployment whose derivation holds meets none.
- **Unsupported blocks.** Before any job, each block's config is held to the deployment's supported
  pairs (§1.2), and a block outside them is refused, `tree::TreeError::Unsupported { block, family,
  height }`: the workload is unsupported on every server of the deployment.
- **The job's record.** A proving job runs under a record, `tree::JobRecord { admitted, k, f }`: its
  deployment's admitted list (§1.5), `K` and `F`. It is made from the deployment as the job begins
  (`Deployment::record`) and returned with its final proof (`FinalProof::record`). A block's
  batches are functions of `K` and the tree of `F` (§1.2, §3.1), so a retry passes the record its
  job began with. `tree::Server::prove` holds it to the server's deployment before anything else
  (`JobRecord::check`) and refuses it, `TreeError::Record`, with its reason, `tree::RecordError`:
  `Admitted`, `Batch` or `FanIn`, a list, a `K` or an `F` not the deployment's — the job began in
  another deployment, and is retried only in the one it began in. No proof is carried from one run
  to the next: a retry proves every job again.
- **The workload's length.** A workload holds 1 to `tree::MAX_WORKLOAD_BLOCKS = 2^32 − 1` blocks,
  so each node's `nblocks` fits the journal's `u32` ([proof.md](proof.md) §10.4, "Counts"). Before
  any job, an empty workload is refused, `TreeError::Empty`, as is a longer one,
  `TreeError::Workload { blocks }`: no job starts, and no final proof is made of no block. Every
  count the server adds over the tree is a checked `u32` addition, which a workload within the
  bound never overflows.
- **Entry points.** `host::prove_final(server, setups, ios) -> Result<FinalProof,
  host::FinalError>` is a new job's, block `i` being `ios[i]` under the program setup `setups[i]`,
  which the block slot that takes the block loads (§4.1): it proves every
  block, builds the tree and returns the final proof, beside its record and a report of each job —
  its wall clock and layer, and for a block the claims the pause rule held back and its time
  waiting to hand over. It is `Server::prove(blocks, record)` under the deployment's record.
  `host::prove_final_as(server, setups, ios, record)` is a retry's, under the record it is given.
  `host::FinalError` is `Lengths { setups, ios }`, not one setup an input, or `Tree`, the tree's
  error (`tree::TreeError`), a record's, an unsupported block's and a workload's length among them.
  A `FinalProof` holds the top's key, block and public input, and the claims by their record in
  storage, read in order and never held whole; `FinalProof::write(dir, stem)` streams them into
  `write_final`'s four files ([proof.md](proof.md) §10.4).
- **Verifying.** `FinalProof::verify(admitted)` is `verify_final` under `admitted`, over the claims
  streamed from their record, the caller's trusted identities from a channel the prover does not
  control, as the `verifier` CLI's `<admitted>` is ([proof.md](proof.md) §10.4,
  [tools.md](../tools.md) §6). A final proof carries no list to be verified under: its top's public
  input records the prover's list, and F2 holds that record to the caller's.

## 5. Many machines

Not built; the transport is not specified here. What crosses the barrier is in storage, and a
block's leaves need nothing of another block, so a workload's blocks and their leaves may be proved
on several machines, each a server of the same deployment under its own startup check, and its
joins on any of them. The leaves are ordered by submission, whichever machine proved them, so the
tree and the final proof's bytes do not depend on the split (§6). What crosses a machine is a node
proof and its lists, and a block's closing inputs, key and claim.

## 6. What a schedule changes

Nothing that reaches a proof. A block's batches are a function of its statement and `K` (§1.2);
each opening is a function of its batch, in a transcript of its own ([proof.md](proof.md) §5.2); a
block's shard proofs and openings are the same at any shards in flight
([streaming.md](streaming.md) §5); a node's proof is the same for the same items and class at any
thread count, and `recursion::plan` is a pure function of its inputs; and the tree is a function of
the blocks' batch counts and `F` (§3.1). So the final proof's bytes are a function of the
deployment and the blocks: the same at any `B`, `s`, `n_L`, `s_L`, `Q`, `n_J`, `s_J` and
`reserve`, at any timing and on every server. A server decides only when each job starts and beside
which others. The dev box holds the bytes equal across those parameters and injected delays (§7.3).

## 7. Measurements and the release test

The startup check (§4.4) is as true as its sizes. Each is a ceiling for one frozen deployment,
recorded with it, `tree::Sizes`: a shard's measured on shards built to reach it, and a batch's
derived from the format over every batch the deployment admits, which measurement confirms and
never sets. None is a sample workload's.

**The order of the work.** The contracts come first: the handoff and the closing inputs (§2), the
key's lifetime and what is resident (§4.4), the claims' one record and the streamed final proof
(§3.1, §4.3), and the derived sizes (§7.1). Beside them, a feasibility prototype of the generic
root's emitter and its RX arithmetic ([recursion.md](recursion.md) §5.1, §6.4) emits the tables.
`K` and `F` come last, once the emitted programs fit their tables at the candidates, the
mixed-layout bounds hold against the planner (§7.2), and the slots' ownership checks pass (§4.4):
a value chosen before them is a guess.

### 7.1 The sizes

| size | the most it bounds | how |
| --- | --- | --- |
| `W₁` | one supported shard in pass 1: its fill and its `M` commitment | measured per supported pair, on a full shard and on partly filled ones, by allocated capacity rather than length |
| `W` | one supported shard in pass 2, its held part included | as `W₁`, through the GKR pass's copy and binding of the shard's base layer |
| `H` | one supported shard's held part: its committed columns, its `M` and `W` openers and its proof | as `W₁` |
| `E` | the rest of a block slot: its block's program setup, the executor at the VM's largest memory image with one filled shard's rows a supported family waiting, and the block's statement, closing inputs and boundary states | measured: a setup of every supported family, its parts shared per family left to `D`; the executor at the largest image; the statement at the row cap ([proof.md](proof.md) §1.1), from each supported pair's commitment bytes |
| `O_K` | an opening of at most `K` supported shards, in any mix and order, beside their held parts, its proof included | derived (below) |
| `P` | a handed-over batch, `BatchReady::bytes` | derived (below) |
| `R_L(s)` | a leaf job at `s` shards in flight: its batch, its block's key, its plan and its node prover | derived (below) at each `s` from 1 to the leaf's statement's shards, its node prover by the streaming prover's model at the leaf class; the largest guest key and the plan's native run measured |
| `R_J(s)` | a join job at `s` shards in flight: its children, its closings' closing inputs and keys, its plan and its node prover | measured at `F` children of two open segments each and `F` closings at the largest supported config and strings, for each `s` as for `R_L` |
| `D` | what a server loads once: the two node setups and what program setups share per family, each supported family's circuit at its standard height | measured once: what `Server::start` adds building and loading them |

`W₁`, `W` and `H` are the largest over the supported pairs, so every shard in flight or held is
counted at the costliest. Each size is measured with rayon's pool at the most threads the
deployment's servers run, since a task's buffers are a thread's ([streaming.md](streaming.md) §5),
under the release build's allocator; `Sizes` records that thread count, and the startup check holds
a server's pool to it (§4.4).

**A batch's sizes are derived.** What a batch holds depends on the kinds it holds, how many and in
what order: a root lays each group's response at a multiple of its plane after the group before
it, so the same shards in another order can end at another length and reach another class
([recursion.md](recursion.md) §6.4), and no set of measured batches dominates every legal one. So
`tree::Sizes::derive(deployment)` computes `P`, `O_K` and `R_L`'s batch part from the format, the
registry's geometry (`root-geometry.txt`) and the planner, as upper bounds over **every legal
batch**: any mix of the supported pairs, in any order, of any length from 1 to `K`, a block's short
last batch among them.

- **The layout bound.** Each per-shard part of a root layout at `K` times its largest over the
  supported kinds; each group's response pushed by a whole plane less one entry and each segment by
  a whole run less one, the most the parts before them can push them ([pcs.md](pcs.md) §4); and the
  per-batch parts at `K` shards. Its length bounds every legal batch's `len`, so its class, `c_K`,
  is at least every class a legal batch reaches, whatever the order.
- **`P`**: `K` times the largest, over the supported pairs, of a shard's proof, whose lengths its
  family's circuit fixes ([proof.md](proof.md) §9), its position, its family, window and memory
  commitment, and its group's part of the opening's root messages; the root's per-batch messages
  and its opening slices' payloads at the layout bound; the tail and the terminal at the largest
  any class up to `c_K` plans, the Rice-coded response at its longest code; both strings at
  `PUBLIC_PAYLOAD_BYTES`; and the fixed fields, the boundary state with the cursor's values and
  the key's handle among them. A `BatchReady` allocates each buffer at its final length, so its
  capacity is the length the bound counts.
- **`O_K`**: `pcs::prove::open_bytes`, the code's model of what an opening holds at each moment
  that can be its peak, with every input at its largest over the legal batches — the root's at the
  layout bound, the tail's at each class up to `c_K` — plus what the model leaves out, a few hundred
  bytes a block and a few kilobytes a group, a slice or a row (`open_moments`), at the layout
  bound's counts, and the opening's proof at `P`'s.
- **`R_L(s)`**: `P`, the batch; the plan's payload, at most the leaf class's advice windows, to
  which the host pads it (§2.1); the node prover at `s`, by the streaming prover's model at the
  leaf class's statement — its shards in flight beside the held ones, its one batch's opening
  allowance and every shard of its statement held (`prover::window_beside_held_of`,
  `opening_allowance`, `held_bytes_of`); and, measured, the largest guest key, a config of every
  supported family, and the plan's native run. A leaf's statement has the same shard counts and
  heights whatever it verified (§1.1), so its node prover's model at each `s` bounds every leaf.

**Measurement confirms, never sets.** The dev box (§7.3) measures each derived size on batches
built to stress it — the costliest kind repeated, mixes ordered to push the alignment furthest, and
short batches of every length a block's last batch can have — and the release test on its
workloads (§7.4); a measured value above its bound is a defect of the derivation, fixed before the
deployment is frozen. At runtime the bounds are invariants, checked where they are cheap: the
queue holds each `BatchReady::bytes` to `P` as it is handed over, and the prover holds each batch's
opening allowance, the model at the batch's own schedule with what it leaves out, to `O_K` before
it opens the batch, the limit its hook carries (`prover::Handover::limits`; a standalone
`Collect` carries none). A batch over either is `TreeError::Sizing`, which fails the job and wakes
every waiter (§4.5, §4.6).

### 7.2 Light checks

Run locally, without proving at full heights:

- `capacity.rs`: each class's table with every supported pair, below its heights (§1.3); the
  leaf's bound at `K` and the join's at `F` (§1.4); at each candidate `K` and `F`, the gate they
  are chosen behind: the leaf's table emitted over its class set, its rows and its worst run
  ([recursion.md](recursion.md) §6.4);
- the startup check against recorded `Sizes` (§4.4);
- the derivation against the planner: `Sizes::derive` at the deployment, then random and
  adversarial batches of 1 to `K` supported shards planned natively, without proving — the
  costliest kind repeated, orders that push each group's response furthest, short batches — each
  one's class in the class set and at most `c_K`, its handoff's bytes at most `P` and its
  opening's model at most `O_K` (§7.1; [recursion.md](recursion.md) §6.4);
- the pause rule's model, a random simulation of claims, proofs, openings and hand-overs: at most
  two batches' shards held, every wait ends, batches opened and handed over in order;
- the emitter at its bursts, at small heights: a raw `MPT_ROOT` call that fills many shards of its
  families, run through both passes with at most one filled shard a family waiting
  (`Source::admit`) and the chunks a run straight through makes; and a run past the row cap
  refused as its running total passes it, with no more commitments kept than the cap's
  ([streaming.md](streaming.md) §2, §4);
- the server under random interleavings and queue bounds from `P` up: every job runs, no slot count
  is passed, the queue never holds more than `Q` bytes, no batch is admitted past an older one that
  waits, the oldest batch finishes while later ones fill the queue, and the tree is the same every
  time;
- the order's and the generic opening's own tests at small heights ([proof.md](proof.md) §5.1,
  [recursion.md](recursion.md) §6.6);
- the handoff's and the closing's inputs alone: a batch past a block's first planned natively
  (`recursion::plan`) from its `BatchReady` and its block's key, nothing else of the block in
  reach, its cursor's values the only record of the batches before it; and a block closed natively
  from its closing inputs and key after every position of its statement is discarded.

### 7.3 The dev box

Every run here needs the owner's permission first:

- the measurements of §7.1, at full heights, the derived sizes' confirmations among them;
- leaves and joins proved at full heights, a leaf of a block's later batch among them proved from
  its handoff alone;
- the final proof's bytes compared across server parameters and under injected delays (§6);
- the release test (§7.4).

Its suites' commands are [tools.md](../tools.md) §10's.

### 7.4 The release test

The release test freezes one deployment first — its supported pairs, `K`, `F`, its classes and
their identities, its sizes, and the dev box's server parameters, which pass the startup
check — and only then chooses the guests and inputs it proves, none of which shaped the
deployment. Each workload runs through `verify_final` under the frozen admitted list, and its final
proof through the `verifier` CLI ([tools.md](../tools.md) §6). Its workloads cover:

- **different family sets**: guests whose configs are different subsets of the supported families;
- **changed counts**: one guest over inputs that move its shard counts, and so its batches' mixes;
- **previously idle families**: a family of no shard on a guest's earlier inputs and of some on a
  later one;
- **long blocks of many batches**: blocks of many times `K` shards, whose segments cross leaves and
  joins and close high in the tree, beside blocks of one batch in the same workload.

Throughout, a sampler holds the process's resident memory in each stage to that stage's side of the
startup check (§4.4). Beside the workloads, it opens batches in random mixes of the supported pairs
and in adversarial ones — the costliest kind repeated, orders that push the alignment furthest, and
short batches of every length a block's last batch can have — and holds each opening's peak below
`O_K`, each handoff's bytes below `P` and each leaf's peak below `R_L`, all three derived over every
legal batch (§7.1): a value above its bound fails the test, and the derivation is fixed.

The test is `crates/host/tests/release.rs`, its openings `crates/tree/tests/release.rs`, both
run on the dev box ([tools.md](../tools.md) §10). Each workload is held first, by pass 1 alone, to
what it is for: its blocks' family sets distinct, its counts moved, a family of no position on the
earlier input and of some on the later, a block of at least four batches beside one of one. A
leaf's peak is measured as live heap over a leaf proved alone, beside its batch's bytes; the
stages' resident memory is sampled from `/proc/self/status`, the dev box being Linux.

### 7.5 Calibration to re-derive

Each is re-derived with the frozen deployment — set from its measurements and light checks
(§7.1–§7.3), then held by its release test (§7.4) — and carried from no earlier workload:

- `K` (§1.2) and `F` (§1.4);
- each class's RX heights, frame slots and advice windows (`recursion::class`);
- the sizes, measured and derived (§7.1);
- the server parameters for each server size, and the prover's default shards in flight
  (`prover::DEFAULT_MAX_IN_FLIGHT`);
- `recursion::cost`'s CPU rates and the classes' prices (§1.4);
- [proof.md](proof.md) §11.2's soundness totals, recomputed for the release test's workload.
