# Orchestration: classes, joins and the scheduler

How a list of blocks becomes one final proof ([proof.md](proof.md) §10.4): the node classes (§1),
the jobs (§2), the job graph and how it forms the tree (§3), the scheduler on one machine (§4) and
on many (§5), and what a schedule changes (§6). One rule runs through it, the owner's **eager
rule**: a job starts as soon as its inputs exist and the machine admits it, so no job waits for
work it does not read. The node is [recursion.md](recursion.md); the block prover, whose batches
already open as soon as they close, is [streaming.md](streaming.md). The prover's hooks are built
(§2, §4: `prove_block_streaming_planned`, `prove_block_streaming_events`, `BatchCut::WHOLE`,
`BatchCut::for_leaf`), and so are the batch shapes they cut by ([proof.md](proof.md) §5.3), the
classes and their menus (§1, §1.2: `recursion::class`), a class's table, image and plan
([recursion.md](recursion.md) §2, §6.4, §6.5), a node's cost (§1.4: `recursion::cost`), a node's
proof (§2.1: `recursion::prove`), the deployment and its planning policy (§1.5: `tree::Deployment`,
`tree::Planning`), and `crates/tree`'s jobs, graph and scheduler (§2.1, §3, §4:
`tree::{NodeSetup, Job, JobGraph, Scheduler}`, `tree::prove` and `host::prove_final`).

## 1. Node classes

A **class** fixes a node's R-profile heights ([recursion.md](recursion.md) §2.1), its slot count
`K`, its window height and its advice windows `k`, and so its statement's shape (§1.1), its menu
(§1.2), its identity and what it can verify. `K` and `k` are the recursion design's (§3.4, §8
there), but for `N20`'s `k`, the owner's (below); the heights are measured, each family's a height
of the trace-height menu ([program.md](program.md) §7) that holds the reference deployment's
tables (§1.3) and its runs (§1.4). They are fixed as `recursion::class::Class` builds them; the
permutations are `RX_ROUNDS`' height over 16, and the fan-ins §1.4's estimate:

| class | `RX_ROUNDS` | `RX_ARITH` | `RX_IO` | `RX_CHAL` | `K` | `k` | permutations | typical use |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `N20` | `2^22` | `2^22` | `2^18` | `2^18` | `2^11` | 6 | 262,144 | the reference block's leaf; a join of 6 |
| `N22` | `2^22` | `2^22` | `2^20` | `2^20` | `2^12` | 16 | 262,144 | a 40-to-60-shard block of `2^22` shards; a join of 6 |

Every class runs `ADD_SUB_LUI_AUIPC` at `2^16` and its window families at `2^18`. `RX_CHAL` is at
`2^18` or more, since a leaf draws twelve challenge rows a root block ([recursion.md](recursion.md)
§5.1) — about 80,000 for the reference block, beyond `2^16` — and a menu's shapes are most of its
table (§1.3); `N22`'s is at the cap ([rx.md](rx.md) §1). Each RX family's height is at or above
its program table and its one shard's rows ([rx.md](rx.md) §3.2): §1.3 measures the tables as
built below each height, `RX_ARITH`'s by sharing program parts, and §1.4 estimates the runs within
them. `N20`'s `RX_ARITH` and `RX_ROUNDS` were `2^20`, and `N22`'s `RX_ARITH` `2^20`, until the
tables were first measured: `N20`'s table did not derive, and its run of the reference leaf, and a
join of two children in either class, did not fit. `2^21` would hold `N20`'s table and runs, but
no image derives at a height off the menu (`HeightNotOnMenu`), so `N20`'s are `2^22`. There its
four advice windows, not its heights, bound its joins, at five children, so the owner raised its
`k` to 6: its joins hold six, its `RX_ARITH` binding, and its proof costs 0.6% more (§1.4). The
Groth16 wrap (stage F, not built) is no class here: its class is chosen with stage F.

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
bytes, 6,291,452 for `N20` and 16,777,212 for `N22`), so `ADVICE_WINDOWS` counts `k` whatever the
node reads; `INIT_TEARDOWN` and the public pair count 1 in every statement, and the driver fits
one shard. A node whose run would need a second shard of an RX family, or more advice, is not of
the class: `recursion::plan` refuses its items as beyond the capacity. So a class has one
statement shape, `𝔫(c)` ([proof.md](proof.md) §5.3), at the root-geometry blocks of its heights:

| shape | positions `G` | root blocks `B` | `RX_CHAL` ops, `258·G + 12·B` | root class |
| --- | --- | --- | --- | --- |
| `𝔫(N20)` | 14 | 1,571 | 22,464 | `2^28` |
| `𝔫(N22)` | 24 | 2,287 | 33,636 | `2^29` |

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
`verifier_core::Profile::of`). So a profile **serves** a config, `Profile::serves`, only where it
names exactly the config's families, each once and at the config's height: none left out, none
the config lacks, none at another height. Two configs a family apart are served by different
profiles even where their shapes agree, for their blocks' `OPEN` walks different families. A
profile's **shape** is its statement order at those counts
([proof.md](proof.md) §1.2), each position the kind of its family at the config's height. Its
**leaf class** is the smallest class whose capacity holds a leaf of one
batch under that shape, every position marked: the deployment names it (§1.5), and
`recursion::cost` of such a leaf, at the class's table with the profile on its menu, shows that the
class holds it and the class below, where there is one, does not. The menu of class `c` is, in
order, each shape once:

1. `𝔫(c′)` for every class `c′` of the deployment, smallest first: every class joins every class;
2. the shape of every profile whose leaf class is `c`, by ascending root class, then in the order
   the deployment names them.

A block bound for recursion is cut by the shapes of the profiles that serve its config (§4,
[streaming.md](streaming.md) §2): one whose counts are at most a profile's is one batch, padded
where it has fewer ([proof.md](proof.md) §5.3); a larger one is several, each a run a shape embeds,
each padded. A block of a config no profile serves has no shape to be cut by: the prover refuses
it, `ProverError::Menu`, after pass 1.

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
part of it must stay below the family's height ([rx.md](rx.md) §3.2).
`crates/recursion/tests/capacity.rs` measures, from their programs' records, the table of each class
at each menu a deployment gives it, and holds every one below its heights. As the programs are
built:

- **`RX_CHAL`** holds only openings' challenges, exactly: `258·G + 12·B` a shape (two 128-entry
  power tables and the root's two entries a `GROUP` call, two challenges of six ops a root block),
  and a tail's folds' challenges, 4,490 to 14,154 a tail.
- **`RX_ARITH`**, with [recursion.md](recursion.md) §6.4's sharings. Of `N20`'s: a shape's
  `GROUP`s, about 4,800 each, 24%; `SHARD(f, h)` once a `(f, h)`, 2,300 to 24,200, 19%, and
  `SHARD_END` at its four positions, about 430 each; the tails' `FOLD`s, 18%; a shape's
  `ROOT_END`, about 10,000 and 20 a root block, 13%; `OPEN`'s walk, once for both contexts, its
  programs at the positions the statement moves its sponges to and one `FAMILY` and one `POSITION`
  for the key table's families, 7%; `TERMINAL`, about 30,000 a tail, which reads no response
  coefficient; and a shape's `ROOT` at four positions and its `PROFILE`, about 8,900, the
  response's walk, `RESPONSE(w, n)` at 2,048, 256 and 64 lanes and `RESPONSE_END`, 51,216 at
  `w = 19`, both strings' `WORDS`, the takeover's walks and the fixed programs. Every phase
  program reads the ledger's record where it lies.
- **`RX_IO`**: `SHARD`'s permutations and proof lanes, once a `(f, h)`; the walks' absorbs and
  seals; little else.

| the reference deployment's table | programs | `SHARD`s | shapes | tails | `RX_CHAL` | `RX_ARITH` | `RX_IO` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `N20` | 433 | 30 | 3 | 3 | 160,444 | 1,660,652 | 106,255 |
| `N22` | 176 | 11 | 2 | 2 | 68,152 | 839,905 | 50,050 |

So `N20`'s is 40% of `2^22` in `RX_ARITH`, 61% and 41% of `2^18` in `RX_CHAL` and `RX_IO`, and
`N22`'s 20% of `2^22`; the two node configs' `RX_ARITH` and `RX_ROUNDS` are at one height, so their
`SHARD`s are shared. The menu sets `RX_CHAL`'s height, its shapes 84% of the table: `2^18` holds
`N20`'s, as its run needs. With each program holding its own parts, `N20`'s `RX_ARITH` was about
3.4 million and `N22`'s 1.5 million (E); the sharings take out about 1.2 million (`SHARD`'s
positions) and 0.6 million each (the response's walk, the run profile) of `N20`'s. `OPEN`'s walk,
a program at each position and in each context, was about 720 programs a profile and 0.69 million
of `N20`'s; shared across positions, contexts and the key table's families, its output read in
two bulk sizes and its blob two sponges ([recursion.md](recursion.md) §6.4 item 4), it is 218
programs and 0.11 million. The hand counts the sharings were made by put `N20`'s table at about
0.95 million and `N22`'s at 0.35 million; first measured, at the heights before §1's, they were
1.56 and 0.70 million, the root folds and the tails' folds, counted at about 0.45 million, taking
1.0 million of `N20`'s, and `N20`'s image did not derive. A table at or above a height is a class
whose image does not derive (`RxTableTooShort`).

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

**Without items**, `recursion::cost::estimate(table, calls)` counts a run known by its phase calls'
names alone, as `cost` counts the plan's: each call its program's rows and a `FLIP`'s, `START`,
`FINISH` and a frame row a slot, and each call's data the most its program reads at its data
pointer (`table::Entry::data`). `cost::child_calls(table, c, first)` names a child's calls as the
native run does: `OPEN(0, NODE)` of its statement, its one batch under `𝔫(c)`, every position
marked, then `CLOSE(0, NODE)`, `TAKE`, the takeover's `MERGE` and its lists' walks, at one claim
and no segment, a leaf's lists. A class's **fan-in**, `recursion::cost::fan_in(table)`, is the most
children of one class on its menu that a join of it holds by that estimate: the scheduler's cap on
a join (§3.1, §4), set by the first limit a child more passes; `Cost::fits` over the join's real
items decides each join as it forms. At the reference deployment's menus (E; the leaf's strings
empty, a lower bound):

| run | class | calls | `RX_ARITH` | `RX_ROUNDS` | `RX_IO` | `RX_CHAL` | advice |
| --- | --- | --- | --- | --- | --- | --- | --- |
| the reference leaf | `N20` | 578 | 1,198,379 | 1,038,928 | 84,218 | 92,292 | 1.90 MB |
| a join of 6 `N20` children | `N20` | 1,596 | 3,650,760 | 2,492,016 | 201,945 | 161,724 | 5.23 MB |
| a join of 5 `N22` children | `N20` | 1,830 | 3,633,296 | 2,827,248 | 234,579 | 205,990 | 5.48 MB |
| a join of 6 `N20` children | `N22` | 1,596 | 3,658,952 | 2,492,016 | 205,017 | 161,724 | 5.27 MB |
| a join of 5 `N22` children | `N22` | 1,830 | 3,641,488 | 2,827,248 | 237,651 | 205,990 | 5.52 MB |

So `N20`'s fan-in is 6, or 5 of `N22` children, and `N22`'s 6, or 5 of `N22` children. A seventh
`N20` child passes `RX_ARITH` in either class; a sixth `N22` child passes `N22`'s `RX_ARITH`, and
`N20`'s slots, windows and `RX_ARITH` at once, the slots first in `Cost::over`'s order. A child
takes about 0.61 million `RX_ARITH` ops, 266 calls and 0.87 MB of advice (an `N20` node), or 0.72
million, 366 and 1.09 MB (an `N22`): `N20`'s six windows, 6.29 MB, alone would hold 7 `N20`
children or 5 `N22`, and its 2,046 prover slots 7 or 5. At four windows, 4.19 MB, the windows bound
`N20`'s joins, at 5 children of 12 positions or 3 `N22`; an `N20` child is now two positions
larger, and `N22`'s fan-in, 7 at four, is 6. 36% of an `N20` child's `RX_ARITH` is the terminal
response's walk, 219,901 in 10 calls; the leaf's 578 calls are 28% of `N20`'s prover slots, and its
advice 30% of the six windows.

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
`2^16` and its own cells a row. At §1's heights and [rx.md](rx.md) §8's cells a row, `Price::of`
puts `N20`'s at 588.6 CPU-s (E): 1.55 billion cells, 0.80 billion committed entries and 0.22
billion successor entries; and `N22`'s at 973.5: 2.79 billion, 1.18 billion and 0.30 billion. At
the heights before (§1) they were 300.3 and 855.6, and `N20`'s 398.8 at `2^21` and 585.0 at four
windows. At fan-in 6 a tree of `M` blocks in `N20` has `M` leaves and about `M/5` joins, about 706
CPU-s a block (E) beside the block's own proof, where fan-in 5 took about 731; with `N22`'s joins
of 6, about 783. The two prices are recorded at the first run (`crates/recursion/tests/cost.rs`).

### 1.5 A deployment

`tree::Deployment::new(classes, profiles)` builds what a deployment's nodes share. It names its
classes, each once, smallest first, and its profiles (§1.2), each with its leaf class, one of its
classes. For each class it holds the class's menu (§1.2), its table at that menu, the program its
image derives — the class's R-profile at its heights, or the deployment is refused — and its
identity ([program.md](program.md) §8), one a table. The **admitted list** is the classes'
identities in that order; `Deployment::input(layer)` is the `NodeInput` every node of the
deployment takes at `layer` ([recursion.md](recursion.md) §1.1), whose `fam` is the list's digest,
and the list is what a verifier of the deployment hands `verify_final`, from its own channel
([proof.md](proof.md) §10.4), as `FinalProof::verify` takes it (§4).
`Deployment::reference()` is §1.2's reference deployment, and `Deployment::cost(class, layer,
items)` is `recursion::cost` at the class's table and that input.

A deployment also sets its **planning policy**, `tree::Planning`: what decides a block's batches
and the tree over them. It is versioned, and a job records the one it began under (§4):

| policy | version | a block's cut (§4) | its tree (§3.1, §6) |
| --- | --- | --- | --- |
| `Eager` | 1 | the machine's, from the worker's memory and cores and the statement's in-flight window | the eager joins in the classes the worker affords, or `with_shape`'s where a test fixes it |
| `Pinned { max_children }` | 2 | `BatchCut::WHOLE` under the routes' shapes | `Scheduler::pinned` at `max_children`, at least 2, in the deployment's classes |

Under `Pinned` a block's batches — their ranges, shapes and masks — and every leaf and join, its
class, layer, children and closings, are a function of the deployment, the policy and the blocks:
the same on every worker, at any timing. A worker decides only when each job starts, beside which
others, and with how many shards in flight (§4). `Deployment::new` sets the default,
`Planning::default()`: `Planning::REFERENCE`, `Pinned { max_children: 6 }`, the reference
deployment's policy, its joins of six (§1), and every new job's unless its deployment sets another.
`Deployment::with_planning(planning)` sets another; `Planning::version()` is its number. `Eager`
stays: rolling back is choosing it for new jobs, as switching was choosing `Pinned`, while a job
already begun keeps the policy it records. Neither policy reaches a table, an identity, the proof
format or the verifier.

A deployment is refused where it names no class, where a profile's leaf class is not one of its
classes, and where a profile has more than `MAX_BATCH_SHARDS` shards ([proof.md](proof.md) §5.1),
`DeploymentError::ShapeTooLong`: no batch is opened under its shape, the prover refuses a cut
whose menu holds it ([streaming.md](streaming.md) §2), and so every block of a config it serves
would be refused. These three are refused before any menu is made or any class derived. Then a
deployment is refused where a class's table, image or identity fails. Every class joins every
class (§1.2), so a small class beside a large one holds the large one's node shape and its
`SHARD`s in its table, and a table at or above a height does not derive (§1.3).

## 2. Jobs

| job | input | output | runs |
| --- | --- | --- | --- |
| `Block(b)` | block `b`'s setup and I/O; its routes, its plan made from them once pass 1 has fixed the statement (§4) | after pass 1, its plan — its cut, its batches each with its leaf's class, pass 2's shards in flight and held cap — and its estimate there, and the statement's memory part and `glob`; as each batch opens, its `BatchReady`; at the end, the `BlockProof` | the streaming prover, at layer 0 |
| `Leaf(items)` | batches (`BatchReady`) or whole blocks | a `NodeProof` | §2.1 |
| `Join(children, closing)` | node proofs; for each block it closes, the block's statement and key | a `NodeProof` | §2.1 |
| `Final` | the top `NodeProof` | the final proof ([proof.md](proof.md) §10.4) | `verify_final` once, then the archive |

`BatchReady` is what a leaf needs of one batch `[a, b)`: the shard proofs of its positions, its
`Opening`, `glob`, the statement's memory commitments and window list, the strings where it holds a
public window, and the key. The prover makes it at the batch's eager opening ([streaming.md](streaming.md)
§2): `prover::prove_block_streaming_planned(setup, io, pass1_in_flight, plan, on_batch, layer)`, the
layer last as at every entry point, runs pass 1 at `pass1_in_flight` shards in flight, calls `plan`
once pass 1 has fixed the statement, with its shard counts and the order pass 2 claims its shards
in (`Pass1`), and runs pass 2 under the `Pass2 { cut, max_in_flight, held }` it returns: the batches
that cut makes, that many shards in flight, and what it holds for its openings within its held cap
`held`, if any ([streaming.md](streaming.md) §2).
An `Err` from `plan` refuses the block there, before any shard is proved. It calls `on_batch` with
each batch as it is opened, in the order they open, and returns the block as
`prove_block_streaming_batched` does under that cut. `prove_block_streaming_events(setup, io,
max_in_flight, cut, on_batch, layer)` is it at one concurrency, under the cut its `cut` returns.
`tree::prove` proves every block through the first, its plan the policy's (§4). A
`prover::BatchReady` holds:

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

`tree::NodeSetup::prove(class, layer, items, max_in_flight)`, of `recursion::prove`'s parts, over
a deployment's `tree::NodeSetup`, built once: each class's `recursion::NodeSetup` from its deployed
table and program (§1.5), its key's identity held to the deployment's, and the admitted list:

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
| E1 | `Block(b)`, a block of several batches | `Leaf` of batch `k` | `on_batch` for `k` and for every batch before it |
| E2 | `Block(b)`, a block of one batch, or a small block | `Leaf` of the block | `Block(b)` ends |
| E3 | `Block(b)` | the `Join` closing `b` | `Block(b)` ends: the statement's roots and the key |
| E4 | a `Leaf` or `Join` | a `Join` | its `NodeProof` exists |
| E5 | the last proof | `Final` | every block is a claim of it |

A batch's leaf never waits for the rest of its block (E1): its inputs exist once its shards are
proved and opened, pass 1 fixed `glob`, the commitments, the windows and the strings, and the
batches before it have opened. That last is its segment's start, the chain `h_a`
([proof.md](proof.md) §10.1) over the records of every shard below `a`, whose roots their shard
proofs carry and `BatchReady`'s statement does not; batch 0's is `h_0 = 0`. A multi-batch
statement's batch 0 holds its leading window shards, filled at exit, so it opens last: its leaf
starts at its event, and the leaves of the batches that opened before it start with it. A block
of one batch, which closes only at exit, is one leaf over the whole block, which needs the roots
of every shard (E2).

### 3.1 Forming the tree

The order is the blocks' submission order and, within a block, its batches': a block of `n`
batches is the units `(b, 0) … (b, n − 1)`, a block of one batch the unit `(b, 0)`. Every node
proof covers a run of consecutive units.

- **Leaves.** A block of several batches has a leaf a batch, each listing one segment. A block of
  one batch has one leaf, which opens, verifies and closes it ([recursion.md](recursion.md) §4).
  Blocks too small to fill a leaf share one: when a block's leaf is admitted (§4) it takes the
  blocks of one batch after it that have ended and wait for a leaf of the same class, consecutive,
  while the class's capacity holds (`Cost::fits`). A leaf's class is its batch's route's (§4): the
  class the block's routing chose for the shape the batch is opened under, recorded with the
  batch in the block's plan and carried to its leaf by the batch's index. It is never looked up by
  shape among the deployment's profiles, two of which may name one shape and different leaf
  classes.
- **Order.** Claims keep the order the blocks were submitted in: a node lists its items' claims in
  order ([recursion.md](recursion.md) §1.2), a join's children are consecutive, and a node carries
  open at most one block, after every block it claims. A child's claims are taken over before a
  block it carries open is closed, so a node carrying a later block's claim beside an open block
  would put the open block's claim after it: a join closes every block whose segments its
  children all carry, and leaves no block open before a claim.
- **Joins.** The scheduler holds the node proofs not yet taken, in order. Over each run of
  consecutive ready proofs it reads, from the run's start, the longest prefix a join can take: at
  most `F`, the fan-in of the largest affordable class (§4); the order held; and a class that
  holds it, the smallest affordable class — under `pinned` (§6), the smallest of the deployment's
  classes, affordable or not — whose fan-in reaches the prefix's length, whose capacity holds its
  items (`Cost::fits`) and which closes what it closes; and, until the end, a balanced join
  (Depth, below). The join forms as soon as the prefix reaches the fan-in of the
  class that would take it, or cannot grow — the next proof would break the order, or no proof
  follows it — or a node worker is idle and the prefix holds two proofs: once admission has
  started every ready job that fits, memory remains for the join. The capacity is asked as the
  join forms, and a prefix no class holds whole, or that is not balanced whole, gives the longest
  part of it from its start that is both. A proof that starts no such join of two waits, and the
  run is read on from the next proof; past a prefix that waits, from the proof after it, and an
  idle worker's joins read the prefix the same way from its first proof. A join that is not full
  is not delayed: it holds fewer items, and its unused slots run nothing. Its layer is one more
  than its highest child's.
- **Depth.** A node's layer is at most 255 (§2.1), so the scheduler bounds a join's by what the
  join covers. A node proof's **weight** is the number of leaves under it: a leaf's is 1, a join's
  its children's sum. A join of layer `ℓ` is **balanced** where its weight is at least
  `2^(ℓ−1)`. Until the **end** — every block ended, and the done node proofs no join has taken
  covering every unit, so that no proof will exist but their joins — a join forms only if it is
  balanced. So every node proof formed before the end has layer `ℓ ≤ 1 + ⌊log₂ W⌋` for its weight
  `W`, at most `1 + ⌊log₂ M⌋` for `M` leaves. At the end the joins form balanced or not, every
  prefix at once, since none can grow, and each such round joins the proofs left at least two at a
  time and raises the highest layer by one at most. So for `P ≤ M` proofs left at the end, there
  are at most `⌈log₂ P⌉` rounds, and the top's layer is at most `1 + ⌊log₂ M⌋ + ⌈log₂ M⌉`, capacity
  permitting: 22 for 1,526 leaves, and below 255 for every `M` below `2^127`. Without the rule the
  eager joins grow by a layer a join: an idle worker joins each leaf that ends to the proof before
  it, a layer a leaf, and a full join of a node and `F − 1` leaves adds a layer every `F − 1`
  leaves (layer 256 at 1,526 leaves for `F = 7` and memory for one job). Weight, not equal layers,
  is the test: a node joins the leaves after it while they justify its layer, so fewer proofs
  wait than if a join took one layer only, under the same bound. A join above layer 255 is never
  formed: the scheduler refuses, `ScheduleError::Layer`, and the run fails (§4).
- **Closings.** A block's segments close in the first join whose children carry all of them, once
  the block has ended (E3): the join opens `ctx1` for the block from its statement and key before
  the first child carrying them and closes it after the last, each child's segments sunk into
  `ctx1` or `segs` by name ([recursion.md](recursion.md) §4.4). A join that holds some of a
  block's segments carries them up, open; one whose children carry them all before the block has
  ended waits for it. A block closes in the leaf class of its first batch, whose menu holds the
  block's profile: a class closes only its own profiles' blocks ([recursion.md](recursion.md)
  §6.4), so in the reference deployment `N20` closes and `N22` does not.
- **The top.** When one proof claims every block, it is the top: `Final` runs `verify_final`
  under the deployment's admitted list, the prover's check of its own tree, and its answer is the
  final proof, which whoever accepts it verifies under its own list (§4). Its layer is at most
  `1 + ⌊log₂ M⌋ + ⌈log₂ M⌉` for `M` leaves (Depth), and `1 + ⌈log_F M⌉` for the tree fixed at
  fan-in `F` (§6) where the order cuts no group, as over blocks of one batch, capacity
  permitting. A block of several batches can cut one: `A`, `X` in two batches and `B` at `F = 2`,
  four leaves, reach layer 4.

## 4. One machine

`tree::Scheduler` holds the job graph and runs ready jobs concurrently, under the planning policy
the job's record carries (§1.5, "The job's record" below):

- **Resources.** The worker's limits, `tree::Options`, apart from the policy: its memory and
  cores, `prover::machine_memory` and `prover::machine_cores` ([streaming.md](streaming.md) §2),
  and `max_in_flight`, `k_max`, the most shards a job works at once. The scheduler's **budget** is
  the memory under `Eager`; under `Pinned` it is the usable memory, `prover::usable_memory(memory)`,
  `memory − ⌊memory/8⌋`, the share a machine's cut leaves its jobs ([streaming.md](streaming.md)
  §2), and the cores are not read. Each job has a memory estimate: `Block(b)`'s by the policy (the
  cut for recursion, and admission under `Pinned`, below); a node job's from its class,
  `NodeSetup::memory(c, k_max)`: its statement's window beside the held shards,
  `ProverSetup::window_beside_held` at `k_max`, the opening allowance of `𝔫(c)` (below) and its
  statement's held total, `ProverSetup::held_bytes`, every shard held, since a node's statement is
  one batch, which closes at exit, and a shard in flight holds its held part within that total;
  `Final`'s, none. Under `Eager` a class is **affordable** where its node job's estimate is within
  the machine's memory: joins run in affordable classes, and so do leaves, a block's routes keeping
  only its affordable leaf classes (below). `Pinned` asks no class to be affordable (§6).
- **Admission.** A ready job starts when its estimate fits the budget not yet promised to running
  jobs. Ready jobs are taken downstream first — `Final`, then joins, then leaves, then a new block —
  and within a kind in submission order; a new block's pass 1 starts only when nothing downstream is
  ready or nothing downstream fits. A job whose estimate exceeds the budget starts only when
  nothing runs, and runs alone, all of the budget promised it, until it estimates again below
  that. A running job's new estimate lowers its promise, never raises it, and what it frees admits
  other jobs (`Scheduler::planned`): a block's, once pass 1 has fixed its statement, and under
  `Pinned` a node job's as it starts. Only a pinned block's plan may need more than its promise,
  which the loop grows from the memory not yet promised (`Scheduler::grow`) or meets by making the
  block ready again (`Scheduler::requeue`): "A need above the promise", below.
- **Cores.** Every job's own parallelism is rayon's global pool ([streaming.md](streaming.md) §5),
  which running jobs share. Under `Eager` every job works `k_max` shards at once, as
  `prove_block_streaming` takes `max_in_flight`; under `Pinned` each works the most its promise
  holds, up to `k_max` (below).
- **The cut for recursion.** Before any job, each block bound for recursion is **routed**: the
  profiles that serve its config (§1.2), in the order the deployment names them, each with its
  leaf class, each shape kept once, with the class of the first profile that names it — under
  `Eager` only those whose leaf class is affordable. Those are the block's **routes**. A block with
  no route is refused before any job, `TreeError::NoLeaf`: no profile serves its config, or, under
  `Eager`, none whose leaf class the machine affords; there a profile whose class is not affordable
  drops out of the routes and refuses no block that another serves. `BatchCut::for_leaf(shapes,
  base)`, `shapes` the routes', is the cut `base` under the menu `shapes`, by ascending root class,
  so each batch is a run a shape embeds, opened under it, of at most `per` shards, the shape's
  class within `budget`. Its leaf is of that shape's route's class (the plan, below). The
  deployment sets the shapes, which already fit a leaf; the prover, below `recursion`, takes the
  shapes and not the class. A block whose shards no route's shape embeds is refused by the prover
  after pass 1, `ProverError::Menu` (§1.2). The base is the policy's, and a test's `Options::cut`
  replaces it:
  - `Pinned`: `BatchCut::WHOLE`, `per` the ceiling and no budget, so the shapes alone cut the
    block: the opening's class is the plan's and not the worker's, and the batches are the same on
    every worker. The reference block is one batch, `[0, 43)`, under the reference shape; with a
    second `ADD_SUB_LUI_AUIPC` shard it is two, `[0, 8)` and `[8, 44)` (§1.2), on every worker.
  - `Eager`: the machine's cut ([streaming.md](streaming.md) §2), which sets `per` and `budget`. A
    machine whose budget admits none of the shapes cannot prove the block for recursion, as one
    that cannot hold a class's opening cannot prove the class: the scheduler places the `Block(b)`
    where a shape's class fits. The machine's cut reads the statement's in-flight window, which
    pass 1 fixes, so the block's cut is made then, at the statement's `window_bytes`, the cut the
    prover itself makes there, and its estimate is that window and 32 bytes an entry of the
    largest root class among its shapes within the budget: its held columns and one opening's
    tables ([streaming.md](streaming.md) §1, §2). Before pass 1 the scheduler knows the window
    only by a bound, `k_max` shards of each of the program's families, and reserves the most the
    estimate can come to at any window up to it. A smaller window leaves a larger budget, which
    may admit a larger shape, so the estimate peaks at the bound or at the largest window that
    still admits some shape (`BatchCut::max_window`). The cut pass 1 allows therefore always fits
    what was reserved, and the promise only falls. The reference block, 43 shards one batch under
    its shape at a `2^30` class, 32 GiB of opening: on 96 GiB at eight shards in flight its bound
    is about 124.6 GiB, past the machine, so it runs alone, and its window, about 49.5 GiB, gives
    an estimate of 81.5 GiB; on 64 GiB at two its bound, about 31.1 GiB, leaves no budget for the
    shape, but any window up to 24 GiB would, so admission reserves 56 GiB, the usable memory, and
    its window, about 22.8 GiB, gives 54.8 GiB.
- **The plan.** Once pass 1 has fixed the statement, the block's plan is made by the hook
  `prove_block_streaming_planned` calls with its shard counts and claim order (§2): its cut; its
  batches, `ProverSetup::statement_batches` under that cut, each with its range `[a, b)`, its shape
  and mask, and its leaf's class, its shape's route's (`tree::RoutedBatch`); pass 2's shards in
  flight; under `Pinned` its held floor and cap (`JobReport::held`); and its estimate there, which
  its promise becomes. The hook hands the plan to the loop
  before pass 2 begins, so the loop has recorded it before any of the block's batch events, and
  matches each to it by the batch's index: the batch count must be the plan's and the batch's
  range and shape the recorded ones, and its leaf is of the recorded class. A batch other than its
  plan's, or under a shape no route names, which only a cut not kept makes, is
  `TreeError::Shape`. Under `Eager` pass 2 runs at `k_max`; under `Pinned`, as below.
- **The opening allowance.** The **opening allowance** of a shape is what the opening of a batch
  under it holds at once beside the batch's held shards: `prover::opening_bytes_of(shape)`, the
  opening's peak from its simultaneous allocations, its padded positions included
  ([streaming.md](streaming.md) §2). The tree prices an opening at it through one function,
  `tree::opening_allowance`, alike in a pinned block's admission before pass 1, in its plan's
  price after (below), and in a node job's estimate (above); an eager block's estimate keeps the
  cut's 32 bytes an entry (the cut for recursion, above). The reference shape's is 15.09 GiB; at
  eight shards in flight a node job's estimate is 28.00 GiB for `N20`, whose opening is 5.36 GiB,
  and 51.85 GiB for `N22`, whose opening is 7.67 GiB.
- **Admission under `Pinned`.** A worker turns one knob, `k`, the shards a job works at once, from
  `k_max` down to 1; no batch, class or byte of a proof moves with it ([streaming.md](streaming.md)
  §5).
  - A `Block(b)` is submitted at `window_bound(k_max) + a_max + h_max`, `window_bound(k)` the
    `window_bytes` of `k` shards of each of its program's families, `a_max` the largest opening
    allowance among its routes' shapes and `h_max` the largest held bound of a full batch under one
    of them, the held total of the shard counts of the profile that names the shape, every position
    held (`ProverSetup::held_bytes`): before pass 1 no statement is known, and this is the most its
    plan can come to at any `k ≤ k_max` where its held cap is within `h_max`, as a block of one
    batch's is, capped at its statement's total. The floor, known only once pass 1 has fixed the
    statement, may pass that allowance, as a block of several batches' may: the loop then grows the
    promise or requeues the block ("A need above the promise", below), so the estimate need not
    bound every plan. As it starts, it is refused, `Capacity`, where the least opening allowance
    among its routes' shapes exceeds its promise, which is then the budget, the estimate being more:
    every plan of it prices at least that allowance and a floor beside it (below), so none fits the
    worker. Otherwise pass 1 runs at the largest `k ≤ k_max` whose pass-1 bound,
    `ProverSetup::pass1_window_bytes` of `k` shards of each family ([streaming.md](streaming.md)
    §1), fits the promise — `k_max` wherever the whole estimate was promised — or the block is
    refused, `Capacity`.
  - Once pass 1 has fixed the statement, the plan is priced at `k` at the most a capped pass 2
    holds ([streaming.md](streaming.md) §2, "What a capped pass 2 holds"): the statement's window
    beside the cap, `ProverSetup::window_beside_held` at `k`; the largest opening allowance among
    its batches' shapes; and its **held cap**, the held floor of its batches in pass 1's claim order
    (`ProverSetup::held_floor`) with room for the other `k − 1` shards in flight, whose claims
    reserve them, the `k − 1` largest held bounds (`ProverSetup::held_window`), at most the
    statement's **total**, every shard held (`ProverSetup::held_bytes`). Each shard is reserved
    once, from its claim to the end of its batch's opening, so the reservations never pass the
    total and no cap above it is used: a block of one batch, whose floor is already every shard,
    is capped at its floor at every `k`, its room being shards the floor reserves. Pass 2 runs at
    the largest `k ≤ k_max` whose price fits the promise; where none does, the block's need is
    above its promise (next). Of what the promise leaves at that `k` the cap takes, as **slack**,
    up to what the floor one batch behind adds (`held_floor(…, 1)`), within the total, so that a
    batch can fill and close while the one before it opens, as the eager openings intend, where
    the floor alone holds the claims back. The promise falls to the price and the slack, and pass 2
    runs under that cap (`Pass2::held`). The floor is the statement's and its batches': no worker
    moves it, only the room and the slack above it.
  - **A need above the promise.** Where no `k`'s price fits the promise, the floor has passed the
    allowance the block was submitted with. The hook sends the loop its price at each `k ≤ k_max`
    and the most its plan comes to, its price at `k_max` with the slack its cap there takes, the
    whole slack within the total, and waits for the answer, which the loop makes from its own state
    alone (`decide`):
    1. **grown**: the largest `k` whose price fits the promise and the memory not yet promised; the
       promise grows to that price (`Scheduler::grow`), never past the budget, and pass 2 runs at
       that `k` under its cap, with no slack;
    2. **requeued**: where no `k`'s price does but the one at `k = 1` fits the budget, the attempt
       ends there, before any shard is proved: its promise is released as an end releases it, and
       the block is ready again (`Scheduler::requeue`), its estimate the most its plan comes to,
       admitted as a new block is. Its pass 1 runs again as it starts and fixes the same statement,
       the execution a function of the block ([streaming.md](streaming.md) §2), so the same plan,
       whose price at some `k` its promise holds: that estimate or, past the budget, the whole
       budget. A block is requeued only where its first promise was its whole estimate, less than
       the budget, and its price at `k = 1` is more than that: its pass 1 runs again at least as
       wide. A block is requeued once; a second need of it is the tree's own error,
       `TreeError::Requeue`, never a worker too small;
    3. **refused**: where the price at `k = 1` exceeds the budget, `ProverError::Capacity`, that
       price and the budget: no worker of this budget runs the block, idle or not.

    So a block whose price at one shard in flight fits the budget finishes on that worker, a
    requeue costing a second pass 1. The loop answers a need after the other events it took with
    it, whose ends free memory, and before it admits any job, so a block whose pass 1 has run is not
    passed over by one not started. **No deadlock.** The loop waits only in `Inbox::take`, for the
    next event of any job, never for one job's; it answers each need in the pass that takes it,
    from its own state; and it ends only once no job runs or `Final` has run, after every block's
    end. The hook waits on its own job's thread between the passes, every pass-1 worker joined and
    no pass-2 shard claimed, holding no lock and no worker of rayon's pool, so no job, the loop
    included, waits on it: its need is taken and answered, and its wait ends. A loop that ends by a
    panic drops the needs it holds, and a need dropped unanswered ends its wait as a refusal.
  - A leaf or a join of class `c`, as it starts, runs at the largest `k ≤ k_max` with
    `NodeSetup::memory(c, k)` within its promise, which falls to that, or is refused, `Capacity`.

  The reference block's estimate at eight shards in flight, 124.6 GiB of window bound, 15.09 GiB of
  opening allowance and a full batch's held bound under its shape, 8.49 GiB, 148.15 GiB in all, is
  past a worker of 96 GiB, whose budget is 84 GiB: it runs alone, pass 1 at eight, bounded by 43.3
  GiB, and its plan, one batch, its floor every shard, 8.49 GiB, the statement's total and so its
  cap at every `k`, and none behind it, takes 65.96 GiB at eight: 42.38 GiB beside the cap, 15.09
  GiB of opening allowance and the cap, where the floor and room for the seven other shards in
  flight would come to 15.44 GiB. On 64 GiB, a budget of 56 GiB, where `k_max` is eight it runs
  alone and pass 2 at four, 53.06 GiB; where it is two its estimate, 54.72 GiB, fits the budget and
  is promised, and both passes run at two, 42.91 GiB. On 48 GiB, 42 GiB, pass 2 runs at one, 36.77
  GiB; each under the same cap. On 32 GiB, 28 GiB, its opening allowance fits and pass 1 runs, but
  its price at one, 36.77 GiB, does not: it is refused after pass 1; on 16 GiB, 14 GiB, its 15.09
  GiB of opening allowance alone exceeds the budget: refused before pass 1. The reference statement
  with 64 `2^22` add/sub shards, 106 shards in 64 batches under its route, which may hold 158.62 GiB
  without a cap, has a floor of 10.86 GiB, past the full batch its submission allows: on 64 GiB it
  runs at two under a cap of 14.53 GiB, the promise's whole 56 GiB, and on 256 GiB, promised its
  estimate, 148.15 GiB, at eight under 27.55 GiB, its price about 10 MiB within the promise. Neither
  needs more than its promise, the larger statement's floor past the allowance held within the
  window bound's margin over its window beside the cap; a need above the promise takes a statement
  larger than these.
- **What a block's estimate bounds.** Under `Pinned` a block's estimate, the promise its plan sets
  once pass 1 has fixed its statement, is a bound on what its pass 2 holds for its shards and
  openings: its shards in flight beside its held cap, an opening allowance and the cap, which pass 2
  keeps, the cap being at least the floor, by the held cap's theorem ([streaming.md](streaming.md)
  §2, "The floor"); each term the prover's model of what it holds, `shard_bytes`, `held_bytes` and
  `opening_bytes_of` ([streaming.md](streaming.md) §1, §2), and beside it the share of the machine
  left to the system. Under `Eager` it prices one opening, 32 bytes an entry of its class — its
  tables, and the held columns of the batch being opened and the one filling behind it — and the
  shards in flight, `window_bytes` at `k_max`, and caps nothing: one opening runs at a time, and a
  shard proved while it runs is held until its own batch opens, so a block of many batches can hold
  the completed shards of several while an earlier one opens ([streaming.md](streaming.md) §2,
  "Eager openings"), and for such a block the eager estimate is not a bound. The measurement:
  `crates/tree/tests/prove.rs` proves the reference block at a shard a batch, 43 batches, on
  workers of 64 and 96 GiB, each opening delayed (`APOGEE_OPEN_DELAY_MS`) so that proved shards
  back up behind it; it samples the process's resident memory on `tree::prove`'s own clock
  (`FinalProof::begun`), holds each sample taken while the block runs to the resident memory
  before the run, the promises of the jobs then running, the block's among them, and the eighth of
  the memory the budget leaves to the system, and reports the floor, the cap and the claims the
  cap held back (`JobReport::held_waits`), on the dev server.
- **Capacity and unsupported.** A job this worker cannot run even idle at `k = 1` is refused,
  `TreeError::Capacity { job, required, available }`: the bytes it needs there — before a block's
  pass 1, its routes' least opening allowance, less than any plan of it needs; after, its plan's
  price at `k = 1` — and the budget; a block's comes from its plan as `ProverError::Capacity`
  ([streaming.md](streaming.md) §1). The caller may retry it on a larger worker. An **unsupported
  workload** is one that forms no valid plan: `TreeError::NoLeaf`, no route, and
  `ProverError::Menu`, no route's shape embeds the statement; under `Pinned` neither depends on the
  worker.
- **What the loop keeps.** A job's inputs are kept only until the last job that reads them has
  started, as its memory is promised only while it runs. An opening batch of a block of several
  batches is kept from its event until its leaf starts; after that only its shards' roots remain,
  two `F_{p^2}` values a shard, until the block's last leaf starts, since the chain `h_a` of a
  later batch's leaf reads them (§3). Of a block of one batch, nothing of its batch is kept, its
  leaf being the block's (E2), and its proof from its end until its leaf starts. Of a block of
  several batches, only what closing it needs is kept, from its end until the join closing it
  starts (E3): its statement, the `PublicInputs` its proof carries, with every shard's roots
  gathered. Its key is its setup's, which the caller holds, and its shard proofs and openings are
  dropped when it ends. A node proof is kept from its end until the join taking it starts (E4),
  and the top's until the final proof is returned (E5).
- **Failure.** A job's refusal stops the run with its error, the earliest in submission order, as
  the streaming pipeline returns its earliest failure ([streaming.md](streaming.md) §5); no partial
  final proof is written. A capacity refusal is one: its job's promise is released as any job's end
  releases it, no job starts after it, and every running job runs to its end, so the run returns
  with nothing promised. A requeue is none: its attempt ends and its block is ready again (above);
  a block's second need is the tree's own error, `TreeError::Requeue`. The scheduler's refusal
  stops it too, `TreeError::Schedule`: a join above layer 255 (§3.1), or a fixed tree that cannot
  progress (§6). It falls after every block in submission order, as `TreeError::Stuck` does, where
  no class holds a join of two of the proofs left.
- **The job's record.** A proving job runs under a record,
  `tree::JobRecord { admitted, routing, planning }`: its deployment's admitted list (§1.5); its
  **routing**, the deployment's profiles, each with its leaf class, in the order it names them
  (§1.2); and its planning policy. It is made from the deployment as the job begins
  (`Deployment::record`) and returned with its final proof (`FinalProof::record`). The routing is
  recorded because no identity holds it: a class's identity commits to its menu's shapes, not to
  the order that routes a block's batches among the classes, the first profile naming a shape
  winning (the cut for recursion, above). Two deployments that give one profile to `N20` and to
  `N22`, in the two orders, admit one list, yet route its blocks to `N20` in one and to `N22` in
  the other: other leaves, costs and workers. A retry passes the record its job began with, so the
  job finishes under the policy it began under, whichever the deployment sets for new jobs now;
  under `Pinned` it makes the same plan on any worker, a larger one included. `tree::prove` holds
  the record to its nodes before anything else (`JobRecord::check`) and refuses it,
  `TreeError::Record`, with its reason, `tree::RecordError`: `Admitted`, its admitted list not
  the nodes', and `Routing`, its routing not theirs — the job began in another deployment, and is
  retried only in the one it began in — then `Planning`, a policy that forms no tree, `Pinned` of
  fewer than two children a join, as a record restored from storage may hold: refused, never a
  panic. The reasons share one variant because each is a record no worker runs, which a caller
  tells apart from `Capacity`, a job a larger worker may take. No proof is carried from one run to
  the next: a retry proves every job again.

`host::prove_final(setups, ios, deployment) -> Result<FinalProof, host::FinalError>` is the entry
point of a new job, block `i` being `ios[i]` under `setups[i]`: it proves every block, builds the
tree and returns the final proof, beside its record, each block's plan and a report of each job's
wall clock, memory, shards in flight and layer. It is `tree::prove(nodes, blocks, record, options)`
over the deployment's `NodeSetup`, the deployment's policy in its record (`Deployment::record`) and
the worker's limits in its options (`Options::machine`), apart. `host::prove_final_as(setups, ios,
deployment, record)` is a retry's, under the record it is given, held to the deployment
(`JobRecord::check`, above) before any node is set up. `host::FinalError` is why either returns
no proof: `Lengths { setups, ios }`, not one setup an input; `Nodes`, the deployment's nodes not
set up (`tree::NodeSetupError`); `Tree`, the tree's refusal (`tree::TreeError`), a record's among
them. `FinalError::capacity()` is `Some((required, available))` for `Capacity` alone, so a caller
tells a job to retry on a larger worker from an unsupported workload or a refused record without
reading the error's text. A test's options set a worker's limits, a cut or, under `Eager`, the
tree's shape (§6), which `Pinned` does not read.
`FinalProof::verify(admitted)` is `verify_final` under `admitted`, the
caller's trusted identities from a channel the prover does not control, as the `verifier` CLI's
`<admitted>` is ([proof.md](proof.md) §10.4, [tools.md](../tools.md) §6). A final proof carries no
list to be verified under: its top's public input records the prover's list, and F2 holds that
record to the caller's.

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
`tree::Scheduler::with_shape(policy, F)` gives each batch, or each block of one batch, its own
leaf, and joins by **level**, the leaves the first: a level's proofs, in order, are joined `F` at
a time once all `F` exist, fewer at the level's end or where the order or a class's capacity cuts
the group (§3.1), and a group of one is passed up to the next level unjoined. On one machine the
tree is then a function of the blocks, their cuts and `F`, at any timing; its classes are those
the machine affords (§3.1, §4), so on another it may differ. Passing a proof up changes only its
level, never what a join of it holds: where the proofs of the top level, from the first unit,
would all be passed up with no join, as the same proofs were at the level below, every level above
repeats them, and the tree cannot form. The scheduler refuses there, `ScheduleError::NoProgress`,
rather than pass them up forever; and it never forms a join above layer 255 (§3.1).

**The pinned tree.** `tree::Scheduler::pinned(policy, F)`, `F` the most children a join takes as the
deployment sets it (six for the reference deployment), forms `with_shape`'s tree at `F` and chooses
each join's class from the deployment alone: the smallest of its classes, in its order, whose own
fan-in (§1.4, from its table) reaches the join's children and whose capacity holds them
(`Cost::fits`); a join that closes a block is of the class the closing needs (§3.1). No join takes
more than `F` children or more than its class's fan-in, and a group waits for no more proofs than
the largest class's fan-in. Whether the machine affords a class (§4) is never asked: a node job of a
class whose estimate exceeds the machine's memory still forms, and starts only when nothing runs,
all of the memory promised it (§4). The tree, every leaf and each join's class, layer, children in
order and closings, is then a function of the deployment, the blocks, their cuts and routes (§4),
and `F`: neither the machine nor the timing reaches it. A machine decides only when each job starts,
a requeued block's twice, beside which others, and with how many shards in flight (§4); under one
cut none of that reaches a proof ([streaming.md](streaming.md) §2, §5). The tree waits where the
eager one would not, each group for all its proofs, and shares no leaf across blocks; `NoProgress`
and the layer limit hold as under `with_shape`.

`tree::prove` forms the tree its record's policy names (§1.5): under `Planning::Pinned {
max_children }`, `Scheduler::pinned(policy, max_children)`, the policy's memory the worker's
budget (§4), and since the blocks' cuts are then the deployment's too, the whole tree, its batches
with it, is the same on every worker; under `Planning::Eager`, `Scheduler::new`, or
`Scheduler::with_shape(policy, F)` where a test's `Options::shape` sets `F`, which `Pinned` does
not read.
