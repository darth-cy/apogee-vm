# Circuits

Every shard is proved by its family's circuit, a `constraints::CircuitArtifact` in
[gkr.md](gkr.md)'s model, fixed by the format, the family and the height. This page lists the
circuits and their shapes (§1) and the height each family is verified at in recursion (§1.1), how
one is assembled (§2) and how `crates/checker` checks one independently (§3); each family's own
page specifies its columns, gates and lookups.

## 1. The registry

`constraints::family_circuit(family, trace_vars)` is the registry, and `VmConfig::circuit` reads
it. It returns a `FamilyCircuit`, the artifact and its channel specs ([lookup.md](lookup.md) §11).
A verifying key loads only if its circuits are the registry's at its heights
([proof.md](proof.md) §7), and the prover registers the same (§2).

Families 0–6 (`constants::family`) are the **execution** families, one executed instruction a
row ([add-sub.md](add-sub.md), [jump-branch-slt.md](jump-branch-slt.md),
[bitwise.md](bitwise.md), [mul-div.md](mul-div.md), [memory-ops.md](memory-ops.md) §3,
§4, §6); 7–11 the **window** families, one memory word a row ([memory.md](memory.md) §3,
[public-values.md](public-values.md) §4); 12–14 and 21–28 the **delegation** families, a block of
1 to 128 rows an entry of a precompile call: the call, the call's arrays, a decode call with every
word it touches, or an op of the call's program ([precompiles.md](precompiles.md) §1); 15–20 are
retired, never to be reassigned. 29–32 are RX's ([rx.md](rx.md)); the table below has no rows for them yet: they are filled in
from the code at the first test run on the dev server.

Shapes at the earlier default height `2^n`, `DEFAULT_HEIGHTS` before the standard heights (§1.1),
to re-measure at them: committed columns,
enforcing gates, obligations per channel (`TIMESTAMP/RANGE16/GENERIC/DECODER`), row-wise gate
lists (the halving ones are `n`), inner columns, artifact bytes, and a shard proof's bytes,
[proof.md](proof.md) §9's layout over the shape:

| id | family | `n` | `M` | `W` | `S` | gates | lookups | row-wise | inner | bytes | proof |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | `ADD_SUB_LUI_AUIPC` | 22 | 28 | 37 | 11 | 59 | 8/5/1/1 | 5 | 356 | 43,534 | 32,520 |
| 1 | `JUMP_BRANCH_SLT` | 22 | 27 | 51 | 11 | 55 | 8/11/2/1 | 5 | 392 | 47,372 | 33,304 |
| 2 | `BITWISE` | 22 | 27 | 48 | 11 | 39 | 8/0/8/1 | 5 | 330 | 41,384 | 31,560 |
| 3 | `MUL_DIV` | 20 | 27 | 98 | 11 | 87 | 13/26/6/1 | 6 | 458 | 68,761 | 32,800 |
| 4 | `MEM_WORD` | 22 | 37 | 34 | 11 | 48 | 12/6/1/1 | 5 | 370 | 43,175 | 32,840 |
| 5 | `MEM_SUBWORD` | 22 | 37 | 59 | 11 | 64 | 12/21/1/1 | 6 | 472 | 58,121 | 36,288 |
| 6 | `ATOMICS` | 20 | 37 | 93 | 10 | 81 | 12/15/12/1 | 5 | 430 | 66,122 | 31,128 |
| 7 | `INIT_TEARDOWN` | 22 | 2 | 0 | 1 | 0 | — | 1 | 46 | 3,019 | 17,912 |
| 8 | `ZERO_WINDOWS` | 22 | 2 | 0 | 0 | 0 | — | 1 | 46 | 2,794 | 17,896 |
| 9 | `PUBLIC_INPUT` | 12 | 3 | 0 | 0 | 0 | — | 1 | 26 | 1,759 | 5,992 |
| 10 | `PUBLIC_OUTPUT` | 12 | 2 | 0 | 0 | 0 | — | 1 | 26 | 1,714 | 5,976 |
| 11 | `ADVICE_WINDOWS` | 22 | 3 | 0 | 0 | 0 | — | 1 | 46 | 2,839 | 17,912 |
| 12 | `POSEIDON2` | 16 | 164 | 130 | 0 | 98 | 0/210/0/0 | 9 | 1,344 | 208,518 | 44,376 |
| 13 | `POSEIDON2_ROUNDS` | 16 | 35 | 65 | 0 | 84 | — | 4 | 62 | 58,609 | 15,088 |
| 14 | `MUL_DIV_U256` | 16 | 91 | 135 | 0 | 48 | 0/239/0/0 | 9 | 1,218 | 180,932 | 41,272 |
| 15 | retired | | | | | | | | | | |
| 16 | retired | | | | | | | | | | |
| 17 | retired | | | | | | | | | | |
| 18 | retired | | | | | | | | | | |
| 19 | retired | | | | | | | | | | |
| 20 | retired | | | | | | | | | | |
| 21 | `FALCON` | 16 | 27 | 13 | 0 | 10 | 0/25/0/0 | 6 | 254 | 30,823 | 19,776 |
| 22 | `FALCON_SPLIT` | 16 | 86 | 145 | 0 | 50 | 0/225/0/0 | 9 | 1,344 | 212,715 | 43,368 |
| 23 | `FALCON_PRODUCT` | 16 | 101 | 144 | 0 | 84 | 0/192/0/0 | 9 | 1,344 | 222,800 | 43,592 |
| 24 | `FALCON_SAMPLE` | 16 | 67 | 82 | 0 | 41 | 0/162/0/0 | 9 | 1,218 | 152,197 | 40,040 |
| 25 | `FALCON_DECODE` | 16 | 67 | 114 | 0 | 118 | 0/119/0/0 | 8 | 704 | 190,235 | 31,296 |
| 26 | `MPT` | 16 | 84 | 71 | 0 | 45 | 0/117/0/0 | 8 | 704 | 101,942 | 30,880 |
| 27 | `MPT_NODES` | 16 | 80 | 57 | 0 | 38 | 0/112/0/0 | 8 | 830 | 186,210 | 32,608 |
| 28 | `MPT_ROUNDS` | 16 | 36 | 67 | 0 | 85 | 0/3/0/0 | 4 | 110 | 64,811 | 16,416 |

The bytes are the GKR pass and outputs; the witness commitment comes on top, and the opening is
its batch's ([proof.md](proof.md) §5.1, §9, [pcs.md](pcs.md) §7).

**Heights.** The registry returns `None` above `MAX_TRACE_VARS` = 30, and below the floor
[lookup.md](lookup.md) §3 derives from the family's channels: 19 with `TIMESTAMP`, else 16 with
`RANGE16`, else 0. `ADD_SUB_LUI_AUIPC` has a second circuit, its compact form
([add-sub.md](add-sub.md) §6), at `constants::family::ADD_SUB_COMPACT_HEIGHT = 2^16` and no
other height: channels `RANGE16` and `DECODER`, 28 `M`, 39 `W` and 7 `S` columns, 60 gates,
0/22/0/1 obligations, 6 row-wise lists and 256 inner columns. The registry's arm takes that height
before the floor applies, so the family has a circuit at 16 and from 19, none at 17 or 18. A
height changes `trace_vars`, each list's variable count and the number of halving lists, one per
variable and as wide as the outputs, and no gate below them: at `2^20` `ADD_SUB_LUI_AUIPC` has
336 inner columns, 42,162 bytes and a 28,584-byte proof.

**Shared circuits.** `PUBLIC_OUTPUT`'s circuit is `ZERO_WINDOWS`' and `ADVICE_WINDOWS`' is
`PUBLIC_INPUT`'s, byte for byte at one height, all `constraints::memory` constructors
([memory.md](memory.md) §3). Every other family's is its own module's `artifact`, the delegation
families' on `constraints::delegation`'s builder: `poseidon2::{artifact, rounds_artifact}`,
`mul_div_u256::artifact`, `falcon::{artifact, split_artifact, product_artifact, sample_artifact}`,
`falcon_decode::artifact` and `mpt::{artifact, nodes_artifact, rounds_artifact}`, the two rounds
families on one builder, `poseidon2::rounds`, keyed for a call or a hash op.

### 1.1 The standard heights

A deployment's recursion verifies each family at one height, its **standard height**, the same for
every guest program and never chosen by one: a leaf holds one shard verifier a family, at that
height ([recursion.md](recursion.md) §6.4), and opens any sequence of such shards
([proof.md](proof.md) §5.1), so a guest built only from supported families at these heights is
accepted whatever its mix, and a config with a family at any other height has no verifier in the
deployment. The native prover and verifier stay generic over the menu ([program.md](program.md)
§7), and tests use small heights; a deployment's recursion accepts only these. The table below is
the standard, as the owner approved it (2026-12-03): `constants::family::DEFAULT_HEIGHTS` is this
table, so `ProgramParams::defaults()` builds a guest the deployment accepts. §1's shapes were
measured at the earlier defaults and are re-measured at these heights.

The table starts from the earlier `DEFAULT_HEIGHTS` and departs from them only where the earlier
default does not suit every guest, with the reason:

| id | family | earlier default | standard | why it departs |
| --- | --- | --- | --- | --- |
| 0 | `ADD_SUB_LUI_AUIPC` | `2^22` | `2^20` | the `TIMESTAMP` floor (§1): a block pays a whole shard of each family it runs, so the default pads a family run fewer than `2^22` times by nearly `2^22` rows; the compact `2^16` refuses `addiw`, `addw` and `subw`, which compiled RV64 code uses throughout |
| 1 | `JUMP_BRANCH_SLT` | `2^22` | `2^20` | as family 0 |
| 2 | `BITWISE` | `2^22` | `2^20` | as family 0 |
| 3 | `MUL_DIV` | `2^20` | `2^20` | |
| 4 | `MEM_WORD` | `2^22` | `2^20` | as family 0 |
| 5 | `MEM_SUBWORD` | `2^22` | `2^20` | as family 0; at `2^22` the costliest shard of the defaults, its GKR layers alone 16.4 GiB ([streaming.md](streaming.md) §1), which would size every block slot |
| 6 | `ATOMICS` | `2^20` | `2^20` | |
| 7 | `INIT_TEARDOWN` | `2^22` | `2^18` | the window height, one for 7, 8 and 11 ([memory.md](memory.md) §3.5): every block proves window 0 and the stack's, two shards of it however small, and one more per `4h` bytes of heap or advice it touches (§3.2 there); `2^18` still holds 960 KiB of an image's file bytes in window 0, where `2^16` would cap them at 192 KiB |
| 8 | `ZERO_WINDOWS` | `2^22` | `2^18` | the window height (family 7) |
| 9 | `PUBLIC_INPUT` | `2^12` | `2^12` | |
| 10 | `PUBLIC_OUTPUT` | `2^12` | `2^12` | |
| 11 | `ADVICE_WINDOWS` | `2^22` | `2^18` | the window height (family 7) |
| 12–14, 21–28 | the delegation families | `2^16` | `2^16` | |
| 29–32 | `RX_IO`, `RX_ARITH`, `RX_CHAL`, `RX_ROUNDS` | `2^16` | none | no app guest is meant to declare `RX_RUN` ([rx.md](rx.md) §1); a node's heights are its class's ([orchestration.md](orchestration.md) §1) |

**What the execution heights trade.** At `2^20` a family run `c` times in a block is `⌈c/2^20⌉`
shards, its padding below `2^20` rows; at `2^22` a quarter as many shards, its padding below `2^22`.
A deployment's block slots are sized for its costliest supported shard, its pass-2 peak and its
held part, and `K` for a batch of the costliest ([streaming.md](streaming.md) §2), so one `2^22`
execution family sets them at about four times a `2^20` one's, for every guest. Against that, a
long run's leaves verify four times as many execution shards at `2^20`, a GKR pass each, though no
more root blocks: the opening's work follows the committed entries, not the shards. The
frozen-deployment release test measures the trade at the deployment's `K` and the join's fan-in.

## 2. How a family circuit is assembled

```text
layer 0        M ‖ W ‖ S in layout order, beside the V tables' closed forms
gate list 0    memory leaves: the read side, then the write side, each padded to a power of
                 two with the literal 1
               per channel, in spec order: (−mult, T + g), then (1, E_l + g) per lookup,
                 then (0, 1) up to a power of two                      (lookup.md §6)
               every enforcing gate
lists 1 … r    row-wise: each tree combines sibling nodes, a product by a·b, a fraction by
                 (n_a·d_b + n_b·d_a, d_a·d_b); a tree already at one node is copied up
lists r+1 …    halving, one per variable: TreeProduct on a product, TreeCross (num) and
                 TreeProduct (den) on a fraction
top            no variables: read_root, write_root, then (num, den) per channel
```

`r` is the largest tree's depth, so the circuit has `r + 1` row-wise lists; it ends in a top with
no variables, as Law 3 requires ([gkr.md](gkr.md) §4.2). `crates/constraints/src/build.rs`
assembles it, writing the flat relation list and an all-zero padding row, `zero_row_valid` read off
the gates' constants, and validating ([gkr.md](gkr.md) §4). `constraints::memory::assemble` gives
it the product trees and `lookup::channel_trees`' fraction trees ([lookup.md](lookup.md) §11), then
runs `memory::check_memory` ([memory.md](memory.md) §8) and `lookup::check_discharge`: a
constructor panics on a refusal, so every circuit that exists has passed them. Its callers:

- `memory::frame_with_channels_artifact(queries, trace_vars, FamilySpec)`, the execution families:
  [memory.md](memory.md) §2's frame over `memory::frame_queries(family)`, or its compact frame
  (§2.4 there, `ADD_SUB_LUI_AUIPC` at `2^16`), then the family's witness columns after the frame's
  `w + 4` (`2w + 4`), setup columns from `S[0]`, virtual tables, enforcing gates after the frame's,
  lookups after its `2w` gap obligations (`4w`), and a non-empty channel list; its
  own `M` columns after the frame's, and a leaf folded into `rd`'s write leaf (`ADD_SUB_LUI_AUIPC`'s
  request, [precompiles.md](precompiles.md) §2);
- the window constructors ([memory.md](memory.md) §3);
- `delegation::Builder`, the delegation families: `M[0] live`, each leaf masked by it or by an `M`
  column held boolean, zero where `live` is (`leaf_under`), each range obligation selected by it and
  each table lookup by it or by a boolean column zero where `live` is, which the builder reads off
  the gates at assembly (from `live`, a gate leaving one column once those found are 0, as
  `x − x·live`, or boolean bits weighted with one sign below `p`, a packed mask's), columns named
  once, leaves padded to one power of two a side, `lookup::check_copowers` over its scaled chunks,
  and one channel for each of `RANGE16`, `DECODER`, `RX_VALUE` and `RX_BINOMIAL` it has a lookup on,
  in that order, each multiplicity a `W` column after every column it names
  ([precompiles.md](precompiles.md) §1).

Beyond the frame, each execution family has `m_pc` as the row's liveness and every other mask
held to `m_pc` times the kinds making that query (`<q>_mask_rule`, [memory.md](memory.md) §2); its
decoded row as `W` columns, bound by `decode_row` to its table at the row's `pc`, and
`decoded_mask_bits`, the mask as boolean kind bits, one-hot by the table's domain
([lookup.md](lookup.md) §10, [program.md](program.md) §6); a `next_pc_rule`
([memory.md](memory.md) §5); a bound on each register value it writes
([memory-ops.md](memory-ops.md) §5); and channels ordered `TIMESTAMP`, but in the compact frame,
`RANGE16` and `GENERIC` where used, `DECODER`. Every circuit's channels ascend by id
([lookup.md](lookup.md) §11).

`prover::family_fill(family)` is the prover's side: a `prover::Fill` writes a shard's committed
columns but the multiplicities, which `trace::build_multiplicities` counts. `prover::register`
pairs fill and circuit for each family of a `VmConfig` (`ProverError::Unregistered` if either is
missing).

## 3. Checking a circuit independently

`crates/checker`'s validators enforce the rules again in code sharing nothing with
`crates/constraints/src/laws.rs`, never calling `validate`. They evaluate a gate only through the
kernel `gkr_verify::eval_gate` ([gkr.md](gkr.md) §3), so they re-read the rules, not the gates'
meaning. Sampled checks use eight pseudo-random points from fixed seeds.

| | checks |
| --- | --- |
| `check_laws` (`check_law1` … `check_law4`) | the four laws, then the lookup rules ([gkr.md](gkr.md) §4); Law 4 and selector booleanity by evaluation, where `validate` compares expansions |
| `check_padding`, `check_padding_identity` | the padding contract and its product-tree clause, fraction trees exempt |
| `check_lookup_discharge` | [lookup.md](lookup.md) §11's discharge rule, each channel's table fraction included, gating and compression re-derived; and the specs' shape: channels ascending by id, a range table its closed form, a table channel's setup columns but `RX_VALUE`'s `M` columns |
| `violated_relations`, `violated_lookups` | a witness row's row-local relations and range obligations |
| `evaluate_rows` | a whole shard's base: every row-local relation on every row, the first broken one's row and name, and the outputs, the halving lists folded over the rows rather than materialized ([streaming.md](streaming.md) §7) |
| `channel_sums`, `check_channel_roots` | each channel's sum and denominator product, folded row by row rather than by a tree, naming every tuple no table row holds; then the circuit's root pairs against them |
| `memory_roots` | the two roots as products over the rows the halving phase reads |
| `memory_columns_from_log`, `frame_witness_from_log` | an execution family's frame columns from the memory event log, where `trace` builds them from a shard's rows |

They do not re-implement `check_memory`, the copower rule ([lookup.md](lookup.md) §11), the
delegation builder's selector rule (§2), or `validate`'s other construction rules, the degree
ceiling among them.

**`checker::TamperHarness`** re-proves a statement with witness cells or boundary scalars changed,
as an honest prover would prove the changed witness — each channel's multiplicities recounted unless
one is what changed or the changed tuple is in no table, a fresh global commit phase where the
boundary or a memory column moved, the changed memory columns recommitted in it, every shard
re-proved — then verifies a shard or the block and asserts the refusal's class (a `Lookup`'s channel
too), a multiset fault through the block, whose memory argument alone reads every shard's roots
([proof.md](proof.md) §6), or that a change breaking nothing verifies. A setup column cannot be
recommitted, the key fixing it, so a twin that moves one — the image column, a generic-table row —
is refused by the opening, `Opening`. It relies on the prover checking nothing ([gkr.md](gkr.md) §5)
and runs on the archived path ([streaming.md](streaming.md) §6). `checker::tamper_columns` is its
cell writer, the tamper and the recount on one shard's columns, which `host::check`'s twins write
into the streamed witness ([streaming.md](streaming.md) §7).

**A dump** (`checker::dump`, CLI in [tools.md](../tools.md) §4) prints the columns by address and
name, each list's gates in [gkr.md](gkr.md) §1's template with their relations, the flat relations
over `scratch[i]`, the scratch bijection, outputs, lookups and padding row. Relations are numbered
list by list, producing before enforcing; a producing one is `define_<column>`, an enforcing one
bears its gate's name; a node is named for its tree and layer (`range16_3_1_num`, `read_root`), a
leaf for what it holds (`write_pad_0`, `rd_hi_range_den`). A literal below `2^32` prints in decimal,
`p − k` for such a `k` as `-k`, any other as `0x` and 64 big-endian hex digits; a challenge as
its `constants::challenge_slot::NAMES` entry.
