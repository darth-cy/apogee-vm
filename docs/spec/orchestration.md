# Orchestration: classes, joins and the scheduler

How a list of blocks becomes one final proof ([proof.md](proof.md) §10.4): the node classes (§1),
the jobs (§2), the job graph and how it forms the tree (§3), the scheduler on one machine (§4) and
on many (§5), and what a schedule changes (§6). One rule runs through it, the owner's **eager
rule**: a job starts as soon as its inputs exist and the machine admits it, so no job waits for
work it does not read. The node is [recursion.md](recursion.md); the block prover, whose batches
already open as soon as they close, is [streaming.md](streaming.md). The prover's hooks are built
(§2, §4: `prove_block_streaming_events`, `BatchCut::WHOLE`, `BatchCut::for_leaf`), and so are the
batch shapes they cut by ([proof.md](proof.md) §5.3), the classes and their menus (§1, §1.2:
`recursion::class`), a class's table, image and plan ([recursion.md](recursion.md) §2, §6.4,
§6.5), a node's cost (§1.4: `recursion::cost`), a node's proof (§2.1: `recursion::prove`) and the
deployment (§1.5: `tree::Deployment`); the rest of `crates/tree`, the jobs and the scheduler (§2.1,
§3, §4), is to come.

## 1. Node classes

A **class** fixes a node's R-profile heights ([recursion.md](recursion.md) §2.1), its slot count
`K`, its window height and its advice windows `k`, and so its statement's shape (§1.1), its menu
(§1.2), its identity and what it can verify. Its values, from the recursion design's model (§3.4,
§8 there) and §1.3, are fixed as `recursion::class::Class` builds them; the permutations are the
design's estimates:

| class | `RX_ROUNDS` | `RX_ARITH` | `RX_IO` | `RX_CHAL` | `K` | `k` | permutations | typical use |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `N18` | `2^18` | `2^18` | `2^16` | `2^18` | `2^10` | 2 | 16,000 | a join of one node; a leaf of a small profile |
| `N20` | `2^20` | `2^20` | `2^18` | `2^18` | `2^11` | 4 | 65,000 | the reference block's leaf; a join of 7 |
| `N22` | `2^22` | `2^20` | `2^20` | `2^20` | `2^12` | 16 | 262,000 | a 40-to-60-shard block of `2^22` shards; a join of 28 |

Every class runs `ADD_SUB_LUI_AUIPC` at `2^16` and its window families at `2^18`. `RX_CHAL` is at
`2^18` or more, since a leaf draws twelve challenge rows a root block ([recursion.md](recursion.md)
§5.1) — about 80,000 for the reference block, beyond `2^16` — and a menu's shapes are most of its
table (§1.3); `N22`'s is at the cap ([rx.md](rx.md) §1), for a join of 28 `N20` children draws
about 18,000 rows each. Each RX family's height is at or above its program table and its one
shard's rows ([rx.md](rx.md) §3.2): §1.3 puts the tables as built below each height, `RX_ARITH`'s
by sharing program parts.

A class's identity is one per table ([recursion.md](recursion.md) §6.4), a function of its menu. A
**deployment's admitted list** is the identities of the classes it runs, at most 16, and every node
of the deployment takes it as its public input ([recursion.md](recursion.md) §1.1).

**A class's capacity** is what a node of it verifies in one run: its `K − 2` prover slots, half of
them `FLIP`s; one shard of each RX family at its heights, every call within it; and its `k` advice
windows. `recursion::cost` counts what a node takes of it from the plan's native run
([recursion.md](recursion.md) §6.5), without running the VM, and prices the node's proof (§1.4);
§1.2, §3 and §4 use it.

### 1.1 The node's shape

A node's statement is the same for every run of its class (the recursion design's §3.4). In
statement order ([proof.md](proof.md) §1.2):

```text
INIT_TEARDOWN                                1 at the window height
ADD_SUB_LUI_AUIPC                            1 at 2^16: the driver, 2K + 3 rows
PUBLIC_INPUT, PUBLIC_OUTPUT                  1 each at 2^12
ADVICE_WINDOWS                               k at the window height
RX_IO, RX_ARITH, RX_CHAL, RX_ROUNDS          1 each at the class's heights
ZERO_WINDOWS                                 none: a node touches no stack and no heap
```

The host pads the advice to exactly `k` windows, `k·h` words with the length word first
([public-values.md](public-values.md) §6; `recursion::prove::io`, a payload of `4(k·h − 1)`
bytes), so `ADVICE_WINDOWS` counts `k` whatever the node reads;
`INIT_TEARDOWN` and the public pair count 1 in every statement, and the driver fits one shard. A
node whose run would need a second shard of an RX family, or more advice, is not of the class:
`recursion::plan` refuses its items as beyond the capacity. So a class has one statement shape,
`𝔫(c)` ([proof.md](proof.md) §5.3), at the root-geometry blocks of its heights:

| shape | positions `G` | root blocks `B` | `RX_CHAL` ops, `258·G + 12·B` |
| --- | --- | --- | --- |
| `𝔫(N18)` | 10 | 839 | 12,648 |
| `𝔫(N20)` | 12 | 1,099 | 16,284 |
| `𝔫(N22)` | 24 | 2,071 | 31,044 |

**A node block is one batch.** A child is verified as one batch ([recursion.md](recursion.md)
§4.3), so a node is proved under `prover::BatchCut::for_node(𝔫(c))`: `per` the ceiling, no budget
and the menu `[𝔫(c)]`, under which its statement is one batch under its shape, every position
marked, its leading window shards not split off ([streaming.md](streaming.md) §2). A machine whose
memory cannot hold that batch's opening cannot prove the class, and the scheduler does not run it
there (§4).

### 1.2 Menus

A class verifies the batches of the shapes on its **menu** ([recursion.md](recursion.md) §5.1). A
deployment names its classes and, for each app config it serves, one or more **profiles**: the
config and a count for each of its families, 1 for `INIT_TEARDOWN`, `PUBLIC_INPUT` and
`PUBLIC_OUTPUT` and any count for the rest, a family of no shard at 0. A family at 0 has no
position, but it stays: a block's `OPEN` walks every family of its config, so a class's table opens
each of a profile's families, and a profile that left one out would name another config, whose
programs no block of this one reaches ([recursion.md](recursion.md) §6.4;
`verifier_core::Profile::of`). A profile's **shape** is its statement order at those counts
([proof.md](proof.md) §1.2), each position the kind of its family at the config's height. Its
**leaf class** is the smallest class whose capacity holds a leaf of one
batch under that shape, every position marked: the deployment names it (§1.5), and
`recursion::cost` of such a leaf, at the class's table with the profile on its menu, shows that the
class holds it and the class below does not. The menu of class `c` is, in order, each shape once:

1. `𝔫(c′)` for every class `c′` of the deployment, smallest first: every class joins every class;
2. the shape of every profile whose leaf class is `c`, by ascending root class, then in the order
   the deployment names them.

A block bound for recursion is cut by the shapes of its config's profiles (§4,
[streaming.md](streaming.md) §2): one whose counts are at most a profile's is one batch, padded
where it has fewer ([proof.md](proof.md) §5.3); a larger one is several, each a run a shape embeds,
each padded. A block of a config no profile names has no shape to be cut by: the prover refuses it,
`ProverError::Menu`, after pass 1.

**The reference deployment** runs `N20` and `N22` and names one profile, the reference block's
statement (the recursion design's `data/reference-block-model.py`):

```text
INIT_TEARDOWN 1, ZERO_WINDOWS 6                                            at 2^16
ADD_SUB_LUI_AUIPC 1                                                        at 2^22
JUMP_BRANCH_SLT 1, BITWISE 1, MUL_DIV 1, MEM_WORD 2, MEM_SUBWORD 1          at 2^20
PUBLIC_INPUT 1, PUBLIC_OUTPUT 1                                            at 2^12
ADVICE_WINDOWS 6, POSEIDON2 1, POSEIDON2_ROUNDS 9, FALCON 1, FALCON_SPLIT 1,
FALCON_PRODUCT 1, FALCON_SAMPLE 1, FALCON_DECODE 4, MPT 1, MPT_NODES 1,
MPT_ROUNDS 1                                                               at 2^16
```

Its shape has `G = 43` positions and `B = 5,587` root blocks, 78,138 `RX_CHAL` ops; its leaf class
is `N20`. So `N20`'s menu is `𝔫(N20)`, `𝔫(N22)` and the reference shape, and `N22`'s the two node
shapes. A block of that config with five `ZERO_WINDOWS` shards and three `FALCON_DECODE` is one
batch, two positions padded; one with two `ADD_SUB_LUI_AUIPC` shards is two batches, `[0, 8)` and
`[8, 44)`, the first padded at 35 of its 43 positions. A workload whose blocks differ that much is
another profile — the same config at `2^22`, a second app — and each profile's shape is a cost of
its leaf class's table (§1.3).

### 1.3 What a table holds

A class's table is a function of its menu ([recursion.md](recursion.md) §6.4), and each RX family's
part of it must stay below the family's height ([rx.md](rx.md) §3.2). As the programs are built:

- **`RX_CHAL`** holds only openings' challenges, exactly: `258·G + 12·B` a shape (two 128-entry
  power tables and the root's two entries a `GROUP` call, two challenges of six ops a root block),
  and about 2,000 a tail (E).
- **`RX_ARITH`** (E), with [recursion.md](recursion.md) §6.4's sharings: `SHARD(f, h)` once a
  `(f, h)`, about 3 ops a `Fp2` product of its GKR pass and 1,000 besides, 3,000 to 28,000 (design
  §2.3), and `SHARD_END` at its four positions, about 530 each; a shape's `ROOT` at four positions,
  its `PROFILE`, about 10,500, its `GROUP`s, about 100 each for reading the profile and 12 a root
  block, and `ROOT_END`; a tail's `FOLD`s and `TERMINAL`, which reads no response coefficient, and
  the response's walk, about 22,500 a `k`; `OPEN`'s walk, once for both contexts, its programs at
  the positions the statement moves its sponges to and one `FAMILY` and one `POSITION` for the key
  table's families; and the fixed programs. Every phase program reads the ledger's record where it
  lies.
- **`RX_IO`** (E): `SHARD`'s permutations and proof lanes, once a `(f, h)`; the walks' absorbs and
  seals; little else.

| the reference deployment's table | `(f, h)` | shapes | tails | `RX_CHAL` | `RX_ARITH` (E) | `RX_IO` (E) |
| --- | --- | --- | --- | --- | --- | --- |
| `N20` | 31 | 3 | 3 | 131,500 | about 0.95 million | 210,000 |
| `N22` | 12 | 2 | 2 | 51,300 | about 0.35 million | 80,000 |

The menu sets `RX_CHAL`'s height, its shapes 95% of the table: `2^18` holds `N20`'s, as its run
needs. With each program holding its own parts, `N20`'s `RX_ARITH` was about 3.4 million and
`N22`'s 1.5 million, above both classes' `2^20`; the sharings take out about 1.2 million (`SHARD`'s
positions) and 0.6 million each (the response's walk, the run profile) of `N20`'s. `OPEN`'s walk,
a program at each position and in each context, was about 720 programs a profile and 0.69 million
of `N20`'s; shared across positions, contexts and the key table's families, its output read in
two bulk sizes and its blob two sponges ([recursion.md](recursion.md) §6.4 item 4), it is about
200 programs and 0.1 million. With every phase program reading the ledger's record where it lies
(item 5), `N20`'s `RX_ARITH` is about 0.95 million, 91% of `2^20`, and `N22`'s about 0.35 million,
a third (estimates, ±25%). The tables' rows are measured at the first run
(`crates/recursion/tests/table.rs`); a table at or above a height is a class whose image does not
derive (`RxTableTooShort`).

### 1.4 What a node costs

`recursion::cost(table, input, items)`, the table a class's at its menu, runs the plan's native
run ([recursion.md](recursion.md) §6.5) and counts what the plan lays out. It refuses what the plan
refuses but the capacity — the native run's refusal, a batch off the menu among them, and a call
whose program is not in the table — and its `Cost` holds:

```text
rows      each RX family's rows: every call's program's, START's and FINISH's, and a frame row a
          slot among RX_IO's; its permutations are RX_ROUNDS' rows over 16
calls     its calls in the prover slots, the FLIP after every phase call among them
advice    its advice's bytes, as the plan lays them
table     each RX family's part of the class's table
price     the node's proof, below
```

`Cost::over` is the first limit of the class the node passes: the `PlanError::Capacity` the plan
returns for the same items, in its order (the `K − 2` slots, the `k` windows, one shard of each RX
family), then the table's, an RX family's part at or above its height, which derivation refuses
(`RxTableTooShort`). `Cost::fits` is that there is none. An item adds calls and the data they read
and takes none away, so a node's rows, calls and advice grow with its items.

The **price** is the node's proof at its class, `recursion::cost::Price::of(class)`: the recursion
design's §8.1 constants over the class's statement `𝔫(c)` (§1.1) at its heights.

| part | constant | over |
| --- | --- | --- |
| GKR | 4.3 million cells a CPU-s | each shard's cells: its committed columns' entries and each gate list's, `w_k·2^{n_k}` (the design's cells a row, times the rows) |
| commitment | 0.09 CPU-µs a committed entry | each shard's `M`, `W` and `S` columns times its rows |
| opening | 0.72 CPU-µs a successor entry | the node's one batch: each fold's successor, `pcs_verify::relation::Layout`'s `len` |

The opening's constant is stage A's, which corrected the design's 1.8 on 2026-11-30: the reference
block's one batched opening, 0.72 CPU-µs a root-successor entry on the reference box, 0.70 over
every fold's. A node proves its class's statement at its heights whatever it verified, its padding
rows committed and proved as any other row ([gkr.md](gkr.md) §4.3), so the price is one a class:
items move what a node takes of the capacity, never its CPU-s, and a class is cheaper an item the
fuller its nodes. The design put `N20`'s near 151 CPU-s (§8.2 there) with `RX_IO` and `RX_CHAL` at
`2^16` and its own cells a row; at §1's `2^18` and [rx.md](rx.md) §8's cells a row it is nearer
260 (E): 0.7 billion cells, 0.3 billion committed entries and about 100 million successor entries.
The three prices are recorded at the first run (`crates/recursion/tests/cost.rs`).

### 1.5 A deployment

`tree::Deployment::new(classes, profiles)` builds what a deployment's nodes share. It names its
classes, each once, smallest first, and its profiles (§1.2), each with its leaf class, one of its
classes. For each class it holds the class's menu (§1.2), its table at that menu, the program its
image derives — the class's R-profile at its heights, or the deployment is refused — and its
identity ([program.md](program.md) §8), one a table. The **admitted list** is the classes'
identities in that order; `Deployment::input(layer)` is the `NodeInput` every node of the
deployment takes at `layer` ([recursion.md](recursion.md) §1.1), whose `fam` is the list's digest,
and the list is what `verify_final` is handed ([proof.md](proof.md) §10.4).
`Deployment::reference()` is §1.2's reference deployment, and `Deployment::cost(class, layer,
items)` is `recursion::cost` at the class's table and that input.

A deployment is refused where it names no class, where a profile's leaf class is not one of its
classes, and where a class's table, image or identity fails. Every class joins every class (§1.2),
so a small class beside a large one holds the large one's node shape and its `SHARD`s in its
table, and a table at or above a height does not derive (§1.3).

## 2. Jobs

| job | input | output | runs |
| --- | --- | --- | --- |
| `Block(b)` | block `b`'s setup and I/O; its cut (§4) | after pass 1, the statement's memory part and `glob`; as each batch opens, its `BatchReady`; at the end, the `BlockProof` | the streaming prover, at layer 0 |
| `Leaf(items)` | batches (`BatchReady`) or whole blocks | a `NodeProof` | §2.1 |
| `Join(children, closing)` | node proofs; for each block it closes, the block's statement and key | a `NodeProof` | §2.1 |
| `Final` | the top `NodeProof` | the final proof ([proof.md](proof.md) §10.4) | `verify_final` once, then the archive |

`BatchReady` is what a leaf needs of one batch `[a, b)`: the shard proofs of its positions, its
`Opening`, `glob`, the statement's memory commitments and window list, the strings where it holds a
public window, and the key. The prover makes it at the batch's eager opening ([streaming.md](streaming.md)
§2): `prover::prove_block_streaming_events(setup, io, max_in_flight, cut, on_batch, layer)`, the
layer last as at every entry point, calls `on_batch` with each batch as it is opened, in the order
they open, and returns the block as `prove_block_streaming_batched` does. A `prover::BatchReady`
holds:

```text
batch, batches   its place in batch order, and the block's batch count
shards           its shard proofs, statement positions a … b − 1
opening          its OpeningBatch: a, b, its shape and mask (proof.md §5.3), and its Opening
glob             the five memory challenges and the global state digest (proof.md §2, G8–G9)
statement        pass 1's PublicInputs, shared: the strings, counts, window list, boundary and
                 memory commitments; no roots, which the shard proofs carry
vk, layer        the key, shared, and the layer the block is proved at
```

`batches` tells the scheduler at a block's first event whether the block is one batch (E2, §3) or
several (E1). `on_batch` runs on the thread that opened the batch, before the next opening begins,
so its calls come one at a time; it hands the batch over and returns.

### 2.1 A node job

`tree::prove_node(class, layer, items)`, of `recursion::prove`'s parts:

1. `recursion::plan(table, input, items)`, the class's table at its menu, runs the node natively and
   lays out the frames and the advice ([recursion.md](recursion.md) §6.5); a refusal there is the
   items' `VerifyError`, or a batch off the class's menu or items beyond its capacity, and no VM
   runs;
2. the node's image and key, `recursion::NodeSetup`: the table, its image read and derived at the
   class's heights, the derived config held to the R-profile, and the prover's setup, built once a
   class;
3. `prove_block_streaming_batched` over that setup and `GuestIo { input: NodeInput, advice }`
   (`recursion::prove::io`), the plan's advice padded to the class's `k` windows, under
   `BatchCut::for_node(𝔫(class))` (§1.1), at `layer`;
4. the `NodeProof`: the block, its `PublicInputs`, and its `NodeLists` ([proof.md](proof.md) §10.5),
   with the journal read back from the statement's output, which is the native run's or the job
   fails.

`recursion::prove_node(setup, input, items)` is steps 1, 3 and 4. `recursion::prove_leaf(setup,
admitted, items)` is a leaf's: the node at layer 1, then `verify_block` of its proof at layer 1,
which holds its own opening's setup claims. A leaf's layer is 1, a join's one more than its highest
child's, at most 255.

## 3. The job graph

| edge | from | to | when |
| --- | --- | --- | --- |
| E1 | `Block(b)`, a block of several batches | `Leaf` of batch `k` | `on_batch` for `k` |
| E2 | `Block(b)`, a block of one batch, or a small block | `Leaf` of the block | `Block(b)` ends |
| E3 | `Block(b)` | the `Join` closing `b` | `Block(b)` ends: the statement's roots and the key |
| E4 | a `Leaf` or `Join` | a `Join` | its `NodeProof` exists |
| E5 | the last proof | `Final` | every block is a claim of it |

A batch's leaf never waits for the rest of its block (E1): its inputs exist once its shards are
proved and opened, and pass 1 fixed `glob`, the commitments, the windows and the strings. A block
of one batch, which closes only at exit, is one leaf over the whole block, which needs the roots
of every shard (E2).

### 3.1 Forming the tree

- **Leaves.** A block of several batches has a leaf a batch, each listing one segment. A block of
  one batch has one leaf, which opens, verifies and closes it ([recursion.md](recursion.md) §4).
  Blocks too small to fill a leaf share one, consecutive blocks while the class's capacity holds.
- **Order.** Claims keep the order the blocks were submitted in: a node lists its items' claims in
  order ([recursion.md](recursion.md) §1.2), and a join's children are consecutive in submission order.
- **Joins.** The scheduler holds the node proofs not yet taken, in order. A join forms over the run
  of consecutive ready proofs that starts at the first untaken one, as soon as the run reaches the
  fan-in that the largest affordable class's capacity allows, or a node worker is idle and the run
  holds two proofs, or every job upstream of the run has ended. A join that is not full is not
  delayed: it holds fewer items, and its unused slots run nothing.
- **Closings.** A block's segments close in the first join whose children carry all of them: it
  opens `ctx1` for the block from E3's statement and key and routes the segments into it as it takes
  them over ([recursion.md](recursion.md) §4.4). A join that holds some of a block's segments carries
  them up, open.
- **The top.** When every block is a claim of one proof with no open segment, that proof is the
  top: `Final` runs. Depth is `1 + ⌈log_F M⌉` layers for `M` leaves at fan-in `F`.

## 4. One machine

`tree::Scheduler` holds the job graph and runs ready jobs concurrently:

- **Resources.** The machine's memory and cores, `prover::machine_memory` and
  `prover::machine_cores` ([streaming.md](streaming.md) §2). Each job has a memory estimate:
  `Block(b)`'s from its cut's model, its in-flight window, held columns and one opening's tables
  ([streaming.md](streaming.md) §1, §2); a node job's from its class: its shards' `shard_bytes` at
  `max_in_flight` and its one batch's opening, 16 to 48 GB by class (design §7.1).
- **Admission.** A ready job starts when its estimate fits the memory not yet promised to running
  jobs. Ready jobs are taken downstream first — `Final`, then joins, then leaves, then a new block —
  and within a kind in submission order; a new block's pass 1 starts only when nothing downstream is
  ready or nothing downstream fits.
- **Cores.** Every job's own parallelism is rayon's global pool ([streaming.md](streaming.md) §5),
  which running jobs share; `max_in_flight` is the machine's, as `prove_block_streaming` takes it.
- **The cut for recursion.** A block bound for recursion is cut by the shapes of its config's
  profiles (§1.2): `BatchCut::for_leaf(shapes, machine)` is `machine`, the machine's cut
  ([streaming.md](streaming.md) §2), under the menu `shapes`, by ascending root class, so each
  batch is a run a shape embeds, opened under it, of at most `per` shards, the shape's class within
  `budget`; its leaf is of the class whose menu holds that shape. The machine sets `per` and
  `budget` and the deployment the shapes, which already fit a leaf; the prover, below `recursion`,
  takes the shapes and not the class. A machine whose budget admits none of them cannot prove the
  block for recursion, as one that cannot hold a class's opening cannot prove the class: the
  scheduler places the `Block(b)` where a shape's class fits. The machine's cut reads the
  statement's in-flight window, which pass 1 fixes; before pass 1 the scheduler bounds it by
  `max_in_flight` shards of each of the program's families (`ProverSetup::window_bytes`), and passes
  the cut to `prove_block_streaming_events`.
- **Failure.** A job's refusal stops the run with its error, the earliest in submission order, as
  the streaming pipeline returns its earliest failure ([streaming.md](streaming.md) §5); no partial
  final proof is written.

`host::prove_final(setups, ios, deployment) -> Result<FinalProof, String>` is the entry point: it
proves every block, builds the tree and returns the final proof, beside a report of each job's wall
clock, memory and layer.

## 5. Many machines

- **The unit is the batch.** A worker proves a consecutive range of a block's shards, opens them
  as one batch and runs their leaf, returning a node proof with one segment; columns never leave
  it. `prover::prove_range(setup, io, statement, [a, b))` is pass 2 restricted to the range: it
  executes the block and proves and opens only the shards of `[a, b)`, under the statement and
  `glob` of one pass 1, which a coordinator runs once and ships.
- **Closing and joins** run on any machine: a closing takes the block's statement and key as
  advice and hashes the statement's shard list once, about 12 permutations a shard.
- **What crosses a machine** is a node proof, about 300 KB, its lists, and for a closing the
  statement and key. The transport is not specified here.

## 6. What a schedule changes

A join takes the proofs that are ready when it forms (§3.1), so the tree's shape, and the final
proof's bytes, depend on the timing of a run; its claims, and their order, do not. Each node proof
is the same for the same items and class at any thread count ([streaming.md](streaming.md) §5),
and `recursion::plan` is a pure function of its inputs. Tests that compare bytes fix the tree:
`tree::Scheduler::with_shape` forms joins of a given fan-in over proofs in order, and waits.
