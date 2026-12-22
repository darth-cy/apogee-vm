# Recursion: the node program and the verifier compiler

A **node** is a guest whose execution verifies other proofs: base blocks, or a part of one, and the
proofs of lower nodes. It is an ordinary program, proved by the VM under the recursion profile (§2),
and its block is verified by `verify_block` like any other ([proof.md](proof.md) §6). Its RV64 code
only calls `RX_RUN` ([rx.md](rx.md)); the verification is RX programs, which a **verifier compiler**
writes from one description of the verifier, run natively or emitted as RX (§6). This page is the
node: what it proves (§1), its image (§2), how its calls keep state (§3) and what they check (§4,
§5), the generic opening that verifies a batch of any supported shards (§5.1), and the compiler
(§6). Segments, closing and the claims chain, what nodes pass between them, are [proof.md](proof.md)
§10; the node's class, the jobs and the tree of joins that prove a block are
[orchestration.md](orchestration.md) §1–§3. The node's numbers are `constants::recursion` and tags
36 and 38 to 41 ([transcript.md](transcript.md) §4), and its formats and digests
`verifier_core::node`.

A node of layer `ℓ` verifies only proofs of lower layers, its own proof is made at `ℓ`
([proof.md](proof.md) §2), and the pathway that ends at a top node is post-quantum: its final
verifier is [proof.md](proof.md) §10.4, and it assumes Module-SIS and a hash alone, though no
proof covers a quantum prover ([proof.md](proof.md) §11.3). The Ethereum pathway adds the wrap
layer W at layer 256 (§4.8), which a Groth16 proof verifies.

## 1. What a node proves

### 1.1 The public input

A node's public input ([public-values.md](public-values.md) §3) is 1,032 bytes,
`verifier_core::NodeInput`:

```text
layer      u32               ℓ, 1 ≤ ℓ ≤ 255
admitted   Fp[8] × FAM_MAX   the admitted identities, count of them, then zero identities
count      u32               1 ≤ count ≤ FAM_MAX = 16
```

Behind the window's length word ([public-values.md](public-values.md) §3) every identity's lanes
lie on lane boundaries, and `(length, layer)` and `(count, 0)` are the lanes around them: `START`
loads each as one lane, canonical as every lane RX reads is ([rx.md](rx.md) §4.1).

`fam`, the **admitted digest**, is `digest()` of a fresh sponge after one message, `ADMITTED`:
`[count, admitted's 128 lanes]` ([transcript.md](transcript.md) §4). The list is data, not
identity: a node cannot contain its own identity, so whoever accepts a top proof pins the list
and checks the top proof's identity against it (§1.4).

### 1.2 The journal

A node's journal is 636 bytes, `verifier_core::NodeJournal`, fixed whatever it verified:

```text
layer      u32               ℓ, as in its public input
fam        Fp[8]             the admitted digest of its public input
setup      ρ Fp2[22], s Fp2  the node's setup claim, S̃(ρ) = s (pcs.md §7.3)
nblocks    u32               the block claims under it
nsegs      u32               the open segments' count, at most 2
h_start    Fp[8]             the claims chain before its claims
h_end      Fp[8]             the claims chain after them
segs       Fp[8]             the open segments' chain
```

Behind the length word, `(636, layer)` and `(nblocks, nsegs)` are lanes and every other field's
lanes lie on lane boundaries, so `FINISH` stores the window's first 80 lanes, each canonical.

The **claims chain** ([proof.md](proof.md) §10.4) runs over block claims in block order, one fresh
sponge and one message a claim ([transcript.md](transcript.md) §3):

```text
h_{j+1} = digest(BLOCK_CLAIM: [h_j, identity, io])        24 lanes;   h_0 = 0
```

A node's journal holds the piece of it under the node, as a segment holds a piece of a statement's
walk: `h_start` the chain before the node's first claim, `h_end` after its last, `nblocks` their
count, and `h_start = h_end = 0` where it has none, as a leaf's always is: a leaf closes no block
(§4.4), so only joins carry claims. A join's claims are, in block order, those of the blocks it
closes (`CLOSE(1, BASE)`, §4.4) and its children's, each child's taken as one **link**: the child's
`h_start` held to the node's chain so far, and its `h_end` the chain from then on, a child of no
claim not linked. The node's first claim sets its `h_start`: a link's, the child's, and a closing's,
the chain's value before the closed block's claim, from the advice. Its parent's link holds that
value, and at the top the final verifier does. `segs` is `g_n` of `g_0 = 0`,
`g_{j+1} = digest(SEGMENT: [g_j, the segment's lanes])`. Its `nsegs` segments, in order, travel
beside the proof, never in it, and a reader holds them to `nsegs` and `segs`
([proof.md](proof.md) §10.5). The claims under it travel with no node: a parent links a child by
its journal's `h_start`, `h_end` and `nblocks` alone, so a child's claims are one link however many
there are; each block's claim is persisted once, in submission order, by its block's job, and only
the final proof lists them, over which the final verifier recomputes the top's chain once,
streaming ([proof.md](proof.md) §10.4). Two lists with one chain are a collision of the 512-bit
digest.

### 1.3 What the journal claims

A node's proof, verified at its layer, with its setup claim and its own opening's claims true,
establishes:

1. every claim `(identity, io)` of its piece of the claims chain, from `h_start` to `h_end`, its
   own and, through each link, its children's: the program of that identity, on the public input
   and journal whose `io_digest` is `io`, exited 0 — by a base block closed in this node or in a
   node below it;
2. every segment in `segments`: the shards `[a, b)` of the block it names verified under its
   `glob` and its key root `kt`, the statement's positions walked from its `g_a` and `w_a` to its
   `g_b` and `w_b` (§4.1), as [proof.md](proof.md) §10.2 states;
3. nothing more: no segment is a block's claim before closing ([proof.md](proof.md) §10.3), and the
   setup claim stands for every opening below, which is why it must be checked (§1.4).

### 1.4 Layers and admission

| item | its layer | its identity |
| --- | --- | --- |
| a base block's batch | 0 | recomputed at the block's closing (§4.2) and **not** in the admitted list: no recursion program is accepted at layer 0 |
| a node proof | the `layer` of its statement, below `ℓ` | recomputed and **in** the admitted list; its public input's `fam` is the node's own |

A node takes over a child's claims and segments only after verifying and closing the child's
block at the child's layer and holding its input's and journal's `fam` and `layer` (§4.4). By
induction over the tree every claim a top node stands for rests on base blocks closed at layer 0
and on nodes of admitted identities, and every opening below it has merged its setup claim into the
top journal's (§4.5): the final verifier checks that one claim and the top proof's own
([proof.md](proof.md) §10.4).

**What the induction assumes.** Each step passes from a node's proof to its children's statements.
The proof shows that the node's execution accepted its advice; that the children it names are true
needs its prover to have known accepting proofs of them, and those to be sound with Poseidon2,
computed in the node, as their Fiat–Shamir hash: [architecture.md](../architecture.md) §4's
composition assumption. The layer rule keeps a node from computing its own proof's challenges
([transcript.md](transcript.md) §5.3), the form of the known attacks on that assumption. The
induction's error is [proof.md](proof.md) §11's, summed over the tree; its extraction's cost grows
with every layer it descends.

## 2. The image

### 2.1 The recursion profile

A node's `VmConfig` ([program.md](program.md) §7) is the **R-profile** at its class's heights,
constants of `recursion::class` ([orchestration.md](orchestration.md) §1):

```text
ADD_SUB_LUI_AUIPC    2^16, its compact form (add-sub.md)        the driver
INIT_TEARDOWN, ZERO_WINDOWS, ADVICE_WINDOWS at the window height; PUBLIC_INPUT, PUBLIC_OUTPUT at 2^12
RX_IO, RX_ARITH, RX_CHAL, RX_ROUNDS                              the class's heights, RX_CHAL ≤ 2^20
```

No other family: the image holds no instruction of one and declares only `RX_RUN`. The node runs
no stack and no heap and touches no zero window, and its shard counts are its class's: one
statement a class ([orchestration.md](orchestration.md) §1.1).

### 2.2 Layout and driver

The image is not compiled from a guest crate: `recursion::image(table)`, of a table, the leaf's or
the join's (§6.4), emits the ELF bytes, which `loader::load_elf` reads as any image
([program.md](program.md) §1), so the identity is a function of the compiler's output alone. With
`T` the class's frame slot count:

```text
.text     at RAM_ORIGIN       the driver, 2T + 5 instructions
.data     FRAMES              on the page after .text: T frames of 4 words (rx.md §4.1), contiguous;
                              slot 0's and slot T − 1's words set (§2.3), every other word 0
.bss      LEDGER_IN           right after the frames: 8 lanes, then LEDGER_OUT, 8 lanes: the ledger's
                              two slots (§3)
.apogee.delegations           RX_RUN's record;   .apogee.rx   the table's programs (§6.4); neither loaded
```

Two segments are loaded, the driver and the frames with the ledger's zeros behind them.
`recursion::image::layout(class)` is where the programs address the frames and the ledger, and the
table is emitted at it.

```text
_start:  lui  a0, %hi(FRAMES);  addi a0, a0, %lo(FRAMES)
         addi a7, x0, RX_RUN;   ecall                              slot 0
         addi a0, a0, 16;       ecall                              slots 1 … T − 1, T − 1 times
         addi a7, x0, 93;       addi a0, x0, 0;   ecall            exit 0
```

`a0` and `a7` survive each call ([precompiles.md](precompiles.md) §1), so a slot costs two
instructions, two `ADD_SUB_LUI_AUIPC` rows and its frame row. There is no `crt0`.

### 2.3 Slots

| slot | frame | program |
| --- | --- | --- |
| 0 | in the image: `START`, its count, `DATA = ADVICE_ORIGIN + 4` | copies the frame list, opens the ledger (§4.6) |
| 1 … T − 2 | written by `START` from the advice | the prover's: any program, any count, any data pointer; an unused one has `COUNT = 0` and runs nothing |
| T − 1 | in the image: `FINISH`, its count, `DATA = ADVICE_ORIGIN + 4 + 16(T − 2)`, right after the frame list | writes the journal (§4.6) |

`START` writes the frames of slots 1 to `T − 2` and no other; no other program writes a frame.

### 2.4 Advice

```text
word 0              the payload's byte length, which the executor writes (public-values.md §3, §6)
frame list          the payload's first (T − 2) × 16 bytes, from ADVICE_ORIGIN + 4: each prover
                    slot's PROG, COUNT, DATA, 0; START's data
FINISH's data       R, the node blob and the running claim, at the pointer slot T − 1's frame fixes
call data           after it: what each call reads at its data pointer, laid out by the plan
                    (§6.5) in call order: a ledger record and the blobs it touches (§3.4), proof
                    bytes, hints
```

The plan's advice is the **payload**, word 0 excluded, as the host hands it to the executor
(`GuestIo::advice`): payload byte `i` lies at `ADVICE_ORIGIN + 4 + i`, and no program reads word 0.
The host pads it with zeros to exactly the class's `k` windows ([orchestration.md](orchestration.md)
§1.1): a payload of `4(k·h − 1)` bytes, which with its length word fills `k·h` words.

Nothing in the advice is trusted. A call reads it at `dp + c` ([rx.md](rx.md) §2.3); what it reads
is either absorbed into a transcript that checks it, as a verifier absorbs a proof, or held to a
seal in the ledger (§3).

## 3. The ledger

### 3.1 What the prover chooses

The frame list is the prover's, and with it, at each prover slot, the program, how many of its
ops run and the data pointer. So a call may run a whole program, a prefix of one, a run of ops
from inside one, or ops of two programs in sequence, and every RAM address it reaches through
`dp` is the prover's. A value one call leaves in RAM at an address a later call finds through its
own `dp` is therefore a value the prover may replace with one of its choosing, and an op that
stores a value read from the advice writes what the prover chose wherever `dp` points. The
**ledger** is what makes the frame list harmless: no state crosses a call except through it.

### 3.2 The rules

| | rule |
| --- | --- |
| L1 | **One trusted word set.** The ledger's state between calls is one digest `Σ`, 8 lanes, at `LEDGER_IN`, an absolute address. Every other value a call reads is in the advice, re-supplied by the prover |
| L2 | **The record.** `Σ = seal(LEDGER, R)`; a program loads `Σ` at its op 0, reads `R` at its `dp`, and asserts `seal(LEDGER, R) = Σ` |
| L3 | **Absolute stores only.** No op stores at a `dp`-relative address. A phase program stores one op, `Σ′ = seal(LEDGER, R′)` at `LEDGER_OUT`; `FLIP` copies `LEDGER_OUT` to `LEDGER_IN`; `START` stores the frames of slots 1 to `T − 2` and `Σ_0` at `LEDGER_IN`; `FINISH` stores the journal window |
| L4 | **Stores last.** A program's stores are its last ops, after every assertion, and a phase program's only store is its last op |
| L5 | **The anchor.** Every lane a program stores is computed from its op 0: a phase program's and `FINISH`'s through a zero that the ledger check asserts (L2), `FLIP`'s as the lanes op 0 loads, `START`'s `Σ_0` from the public input op 0 loads. `START`'s frame stores are exempt (§3.3) |
| L6 | **One phase.** `R.phase` names the step in progress; each phase program asserts the phase it continues and writes the next (§4.7) |

`seal(k, x)` is `digest()` of a fresh sponge after `append_scalars(NODE_SEAL, [k] ++ x)`; the kind
`k` (§3.4) keeps two seals of the same lanes for different uses apart.

### 3.3 What a call can do

Within a call every op's operands, ports and states are earlier ops' of the same call
([rx.md](rx.md) §2.5): a read naming an op before the call's first resolves to no value, and a call
that makes one has no witness. A call touches each RAM word once ([rx.md](rx.md) §4.1): a second
access reads a write at its own timestamp, which the gap's range refuses ([rx.md](rx.md) §5.2).
So, for a call over the ops `rpc_0 … rpc_0 + n − 1`:

1. **It starts inside a program, past its op 0.** Its ops cannot reach op 0's lanes, so by L5 they
   compute no stored lane: it stores nothing. Its loads write back what they read.
2. **It starts at a program's op 0 and stops before its last op.** By L4 a phase program or `FLIP`
   then stores nothing; a prefix of `START` stores frames, which the prover chooses anyway, and a
   prefix of `FINISH` part of the journal, which the full `FINISH` of slot `T − 1` overwrites.
3. **It runs a whole program.** Its effect is that program's.
4. **It runs past a program's end into the next.** Every program touches `LEDGER_IN`: op 0 of a
   phase program and of `FINISH` loads it, the last op of `FLIP` and of `START` stores it. So the
   next program can neither load it at its op 0 nor store it at its last: a phase program or
   `FINISH` stops at op 0, `FLIP` after its load, `START` after its frames.

So every call stores nothing, or runs at most one whole program, beside frames or a journal
prefix the last slot overwrites. `LEDGER_IN` holds 0 or a `Σ` a whole `START` or `FLIP` stored,
and `LEDGER_OUT` 0 or one a whole phase program stored, `seal` of a record that program computed
from a record whose seal it held (L2). Follow the records back from `FINISH`: they form one chain
of whole programs from a `START`, each run on its predecessor's output; a program run on a stale
`Σ` starts another such chain, and only the chain `FINISH` reads reaches the journal. No `R` has
`seal(LEDGER, R) = 0`, short of a preimage.

**The ledger theorem.** If the node's block verifies, its journal is `FINISH`'s on a record `R`
reached from `START` by whole phase programs, each of whose assertions held; §4 states, step by
step, what those assertions establish, and §1.3 is their conjunction.

### 3.4 The record

`R`, 33 lanes, holds seals of blobs; a program reads and re-seals only the blobs it touches.

| field | lanes | |
| --- | --- | --- |
| `phase` | 1 | §4.7 |
| `node` | 8 | `seal(NODE, N)`: `layer`, `fam`, `items`, `claim` (`seal(CLAIM, ρ, s)` of the running setup claim, 0 before the first), `nblocks`, `h_start`, `h_end`, `nsegs`, `segs`: 44 lanes |
| `ctx0`, `ctx1` | 8 + 8 | `seal(CONTEXT, C)` of a block context (§4.1) or the takeover form (§4.4), 0 when none |
| `batch` | 8 | `seal(BATCH, B)` of the batch in progress (§4.3), or, while `OPEN` runs, `seal(CONTEXT, S)` of its walk blob (§4.2); 0 when neither |

| kind | sealed |
| --- | --- |
| 1 `LEDGER` | `R` |
| 2 `NODE` | the node blob `N` |
| 3 `CONTEXT` | a block context; while `OPEN` runs, its walk and work blobs and `BOUNDARY`'s hand-off (§4.2) |
| 4 `BATCH` | the batch blob |
| 5 `CLAIM` | a setup claim `(ρ, s)`, 46 lanes |
| 6 `LINK` | a claim chain's link (§4.3) |
| 7 `KEY` | a key root's leaf or node (§4.1) |
| 8 `LIST` | a list walk's link (§3.5) |
| 9 `CURSOR` | the cursor (§4.1) |

A commitment's digest, `d_M`, `d_W` or `d_S`, is [proof.md](proof.md) §10.1's, not a seal. The
key root `kt` and the cursor's seal are [proof.md](proof.md) §10.1's values, which `KEY` and
`CURSOR` seals make (§4.1).

### 3.5 Lists

A list one step makes and a later one reads is sealed as a **chain**: `χ_0 = 0`,
`χ_{i+1} = seal(k, χ_i ++ e_i)`. The producer extends its chain as it makes each entry; the
consumer reads the entries from the advice, in order, and extends a chain of its own; a step that
asserts the two equal has read exactly the producer's entries, in its order. The node's lists:

| list | producer | consumer | equal at |
| --- | --- | --- | --- |
| a batch's claims, one link a shard | `SHARD` (§4.3) | `GROUP` (§4.3) | `ROOT_END` |
| a batch's opening payloads, one link a payload | `OPENINGS` (§5.1) | `OPENSLICE` (§5.1) | `ROOT_END` |
| a statement's header: each family's `(f, h, count)` | `HEADER` (§4.2) | `IDENTITY` | `KEY` |
| a statement's key: each family's `(f, h, ℓ_M, d_S, count)` | `IDENTITY` | `KEY` | `KEY` |
| a statement's circuit digests, one a family | `IDENTITY` | `ADMIT` | `ADMIT` |
| a child's segments | the child's journal chain | `TAKE_SEGMENTS` (§4.4) | `TAKE_END` |

A message whose length the statement varies — a count of families, a public string, a batch's
opening payloads — is absorbed by a walk of calls, each a fixed program, its sponge state carried
in a blob (§3.4): [rx.md](rx.md) §2.3's lane-at-a-time mode. The statement's global sponge is
carried so from position to position, in the batch blob within a batch and in the segments from
batch to batch (§4.1). A program's ops fix where its duplex permutes, so a carried sponge is
resumed at a fixed position: the blob holds the sponge's 16 lanes and its `absorbed` count, and a
walk program takes that count as a parameter and asserts it. Every commitment and circuit digest
message is `2 mod 8` lanes, so a walk's positions cycle, and the plan picks each call's variant. A
digest needs no position: it permutes the state as it lies ([transcript.md](transcript.md) §2), so
a program that only takes one reads the count nowhere.

### 3.6 What it costs

A phase call loads `Σ`, seals `R` twice (33 lanes, about 5 permutations each), reads and re-seals
the blobs it touches, stores `Σ′` (one op) and is followed by a `FLIP` (a frame row and two ops). As
once measured, that was 20 to 40 permutations a call over 100 to 2,000 calls: 5 to 12% of a node's
permutations. It is the price of a frame list nothing rests on; a node whose frames were fixed would
verify one fixed run.

## 4. Steps

Each step is a fixed sequence of phase programs, some repeated per family, per position or per
slice; their names, parameters and counts are §5's.

### 4.1 Block contexts

A **block context** `C` holds a block's **merged segment** (§4.4): the segments of one block
verified so far, from position `a` to `b`, merged into one ([proof.md](proof.md) §10.2), and once
`OPEN` has run, the statement's values it is closed against. Two may be open: `ctx0` a child's
block, verified whole here (`NODE`), and `ctx1` a base block's (`BASE`), from the node's batch or
its children's segments (§3.4):

```text
kind       BASE or NODE        layer   0, or the child's, as its statement's header gives it (§4.2)
segment    identity, kt, glob, a, b, g_a, g_b, w_a, w_b, read, write, input?, output?
opened     0 until OPEN_END; then the statement's values: identity, kt, g_0, n, w_n, io, glob,
           factors (§4.2)
```

A segment's fields are [proof.md](proof.md) §10.2's, and four of them carry the statement walk
from batch to batch:

- `g_a`, `g_b`, the **global sponge** of the statement's transcript ([proof.md](proof.md) §2)
  where position `a`'s messages begin and where position `b − 1`'s end, each its position and its
  16 lanes;
- `w_a`, `w_b`, the **cursor**'s seal at `a` and at `b`: `seal(CURSOR, …)` of one count a family
  id, `constants::family::COUNT` of them, and the last `ZERO_WINDOWS` id taken, 0 before the
  first, 34 lanes; a position's shard index is its family's count before it;
- `kt`, the **key root**: the depth-6 Merkle root over 64 slots, family `f`'s entry
  `(f, h, ℓ_M, d_S)` at slot `f` — its height in rows, its memory commitment's lanes and its setup
  commitment's digest — and every other slot empty, its leaves and nodes `seal(KEY, …)`; the
  directions of slot `f`'s path are `f`'s bits.

`read` and `write` are the products of the shards' roots, and `input` and `output` the strings'
digests, each present where the range holds its public window.

### 4.2 `OPEN`: a statement's header

`OPEN(k, kind)` computes what closing holds `ctx_k`'s merged segment to ([proof.md](proof.md)
§10.3): C1, `derive_global_phase`'s steps 0–3 and G1–G6 ([proof.md](proof.md) §6, §2) as the header
fixes them, with the identity recomputed and `kt`; then, for C3 and C5, G7–G9 from the segment's
last global state and the boundary's checks. It reads the statement's header alone — its status,
config, counts and boundary — and its key, never a position's messages or a string, which enter as
the digests the segment carries: its work is its config's, whatever the block's length. It runs on
`ctx_k` holding a merged segment, so only `OPEN(0, NODE)` and `OPEN(1, BASE)` exist:

1. `HEADER(k, kind, m)`, a program for each count `m` of config families: copies the segment's
   strings' digests and `g_b` into the walk (below); `exit_status = 0` (step 0); the config, its
   families ascending; one count per family; the window families found at an index the advice
   gives, at their heights (`window_height`), one shard each of `INIT_TEARDOWN`, `PUBLIC_INPUT` and
   `PUBLIC_OUTPUT`, and the advice windows' fit (step 2, `check_memory_windows`; the zero windows'
   ids are the positions', §4.3); the counts' total `n`, below `2^32`, and the statement's rows,
   `Σ count·h`, at most `2^32` ([proof.md](proof.md) §1.1), each `h` the one `IDENTITY(f, h)`
   takes from the header chain (item 2). It absorbs identity messages 1–3 and G1–G3, and starts the
   header chain with each family's `(f, h, count)`. For `NODE`, the child's layer from the advice,
   absorbed at G1 where a base block has 0.
2. `IDENTITY(f, h)`, one call a family in config order: consumes the family's header entry;
   absorbs its setup commitment into the identity sponge (message 4) and takes its digest `d_S`
   ([proof.md](proof.md) §10.1); extends the key chain with `(f, h, ℓ_M, d_S, count_f)`, `ℓ_M`
   the lanes of the family's memory commitment, a constant of the program; and extends the circuit
   chain with the family's circuit digest, a constant of the program. `ADMIT(kind, m)` asserts
   that the work blob's kind, which only `HEADER` writes, is its own `kind`; absorbs the circuit
   digests from the advice, held to that chain (message 5), takes `identity = digest()`
   ([program.md](program.md) §8), reads the admitted list, holds it to `fam`, and asserts
   `identity` outside it (`BASE`, each slot by a lane the advice names, an `INV`) or at an index
   the advice gives, below `count` (`NODE`).
3. `KEY`: the key's 64 slots from the advice, each config family's entry at its id and every other
   slot empty, the entries held, in slot order, to the key chain; `kt`, their root (§4.1); and the
   final cursor, `count_f` at each config family's id and 0 at every other with the last
   `ZERO_WINDOWS` id from the advice, sealed: `w_n`. The host takes that id, `z_n`, from the
   block's closing inputs ([orchestration.md](orchestration.md) §2), its positions long gone.
4. `GLOBAL(m)`: `io`, the statement's `io_digest`, from the strings' digests `d_in` and `d_out` the
   segment carries, as [proof.md](proof.md) §10.3 computes it, a string the segment lacks refused
   (C4); G5, `identity`, and G6, `io`: `g_0`, the global sponge where position 0's messages begin.
5. `BOUNDARY(g)`: from the segment's `g_b`, at its position `g`: G7, the boundary; G8 and G9,
   whose challenges and digest are the statement's `glob`; step 10b's range and `v_10 = 0` checks
   on the boundary, and `factors`, `boundary_factors(challenges, entry_pc, boundary)`.
   `OPEN_END(k)` seals the statement's values into `ctx_k` and clears `R.batch`.

**The walk.** While `OPEN(k)` runs, `R.batch` seals its **walk blob**
(`recursion::programs::open::walk`): a stage, which orders the walk; the seal of the **work blob**
(`open::lanes`: the counters, the chains and the values already known), whose lanes ride beside
it; and the two sponges carried between calls, each its position then its 16 lanes, the
identity's and the global sponge. Every walk program asserts the phase `OPEN_0` or `OPEN_1`, and
only `HEADER(k)`, which enters `OPEN_k` and copies what the walk reads of `ctx_k`, and
`OPEN_END(k)`, which holds it, are a context's: the walk is one for both. `BOUNDARY`, which absorbs
where the statement's positions leave the global sponge, reads and writes the walk blob alone and
hands `glob` and the boundary's seal on in it; every other walk program is a **body**, which reads
the work blob as well and reseals it (§6.4).

### 4.3 `BATCH`: an opening batch

`BATCH(sink)` verifies one opening batch `[a, b)` of a base block or of a child's block — for each
of its positions the statement's G6a ([proof.md](proof.md) §2) and `verify_shard_local` on its
shard, then `verify_opening_batch` ([proof.md](proof.md) §6, B6) — and makes a segment of it
([proof.md](proof.md) §10.2):

1. `BATCH_BEGIN`: from the advice, the block's `identity`, `kt` and `glob`, `a` and `b` with
   `0 < b − a ≤ K`, the table's batch bound (§6.4), and the walk's state at `a`, `g_a` and `w_a`,
   with the cursor's 34 lanes at `a`, held to `w_a`, which the host takes from the batch's handoff
   ([orchestration.md](orchestration.md) §2); the batch transcript's O1. Nothing else it reads is
   held here: closing holds the segment (§4.4).
2. One position at a time, `s` from `a`, in order:

   - `STATEMENT(ℓ, g)`: G6a for position `s`, into the global sponge carried from `g_a`, at its
     position `g` (§3.5): `SHARD_POSITION` `[f_s, w_s]`, the position's family and window from the
     advice, then its memory commitment of `ℓ` lanes, whose digest `d_M` it takes; it leaves
     `f_s`, `w_s`, `ℓ` and `d_M` to the next call.
   - `SHARD(f, h)`, the program of the position's family at its height, which fixes the circuit,
     the shapes and S1's family: it holds `f_s = f` and `ℓ = ℓ_M`; takes the shard's index, its
     family's count in the cursor, and advances the count; holds `w_s` to its window — for
     `ZERO_WINDOWS` an id above the cursor's last and at most `2^29/h − 1`, which becomes the last
     ([memory.md](memory.md) §3.5), for another window family the one `shard_window` gives its
     index, for any other family 0; and holds its key entry `(f, h, ℓ_M, d_S)`, `d_S` from the
     advice, to `kt` by its path, the siblings from the advice. Then steps 5–8 over the shard proof
     in the advice: step 5's digest against `glob`'s, S1–S3 at the index, the GKR
     pass (O1, L1–L4 per transition), the layer-0 point `u` and values; S5's digest; step 9 per
     channel; the roots, which are the outputs, into the products. Last, the claim chain's link
     `seal(LINK, [s, κ, d_M, d_W, d_S, u, values])`, `κ` the kind of `(f, h)` (§5.1), four lanes and
     a constant of the program, and `d_W` the witness commitment's digest; and its kind's part of
     the layout's totals (§5.1). A circuit naming a challenge slot no shard draws is refused at its
     GKR pass as `Malformed`, as `verify` refuses it.
   - `SHARD_END(at)` absorbs `SHARD`'s digest as the batch's O2 at the batch sponge's position
     `at` (§3.5): O1 is 6 lanes and each O2 10, so the positions cycle through 6, 8, 2 and 4, four
     variants of one small program, where `SHARD` is one program a `(f, h)` (§6.4). Between the two
     the batch blob is in the stage `SHARD_END`, its pending state the digest and the seal of the
     public window's walk to come, 0 when none: `SHARD_END` absorbs the one and leaves the other
     pending, so a public window's `WORDS` follow its `SHARD_END`.

   Each shard is therefore the statement's at its position: `STATEMENT` absorbs the position's
   family, window and memory commitment into the global sponge that closing holds to the
   statement at both ends (C3), and `SHARD` holds them to its own constants, the cursor and `kt` —
   its family, index and window, its memory commitment of its family's shape, its family's height
   and setup commitment. No record of a shard is kept: B3's exactness is the cursor's final
   counts, which closing holds to the statement's (C3).

   **A public window** leaves step 10c to a walk, the string's length varying: its `SHARD` keeps its
   value column's claim `(u, v)` (`M[2]` for `PUBLIC_INPUT`, `M[1]` for `PUBLIC_OUTPUT`) in a
   pending blob, begins the string's digest with the advice's `len`, at most 16,380 bytes (step 2),
   and sets the sum to `len·eq(u, 0)`. `WORDS(string, n, last)` then reads the window's words for
   `n` 7-byte lanes in order, `n = 8·2^j` up to 256 while more remain and the last piece below 8:
   it holds each word below `2^32`, packs them into the lanes `append_bytes` absorbs (7 words a 4
   lanes), absorbs them, and adds `w_i·eq(u, i)`, the weight `E_hi[i >> 6]·E_lo[i & 63]` read from
   the two 64-entry `eq` tables of `u`'s low and high six coordinates. A last piece holds the bytes
   past its last lane 0; it takes the digest, asserts the sum `v` (step 10c, `MemoryArgument`) and
   records the digest as the batch's `input` or `output`. Words past the string add nothing, being
   0, and the digest binds the words to the string closing takes `io` from (C4): a cheating
   prover's words are chosen after `u` but not after the statement.

   While the positions run, `batch` seals the batch blob's **shard form**
   (`recursion::programs::shard::Batch`): a stage, `a`, `b`, `s`, `identity`, `kt`, `glob`, the
   global sponge at `a` and at `s`, each its position then its 16 lanes, the cursor's seal at `a`
   and at `s`, the products, the claim chain, the layout's totals, the strings' digests seen, the
   pending blob's seal (0 when no walk runs) and the batch sponge, its position then its 16 lanes;
   the cursor's lanes ride beside it under their seal. The opening starts at `s = b`, in the stage
   `SHARDS`, with no walk pending.
3. The opening, step 11 over the batch's `Opening` as [pcs.md](pcs.md) §7 verifies it, by §5.1's
   generic root: the `OPENINGS(at, n)` walk absorbs the root's opening payloads; `ROOT(μ, at)`
   holds the totals to the successor size `μ`, computes the rows' `ρ` from them, and runs the root fold's messages from `ζ` to the fused
   and setup sumchecks' ends; `PROFILE` computes, once a root, the `B` view's run profile at the
   root's `ρ` and `r₂` ([pcs.md](pcs.md) §4.1, §4.2), which every `GROUP` reads (§6.4); one
   `GROUP(κ)` call a shard, in order, reads its shard's commitments' payloads, point and values
   from the advice, digests the payloads, extends the consumer claim chain with the shard's link,
   `s` the next shard and `κ` the program's, draws its blocks' challenges at their coordinates and
   adds its terms to `m_local(r₂)`, the targets and `ω̃(ρ)` at the running offsets (§5.1); one
   `OPENSLICE` an opening slice, its terms likewise; `ROOT_END(μ)` makes the root's last checks; one
   `FOLD` a level of the tail, a fixed program of the root's successor size `μ` (R10); `TERMINAL`,
   then the walk
   of its response, `RESPONSE(w, n)` and `RESPONSE_END(w, r)` (§6.4), which ends with the
   terminal's and [pcs.md](pcs.md) §7.3's merge's last checks: the merge of the proof's claims to
   one, which `MERGE` (§4.5) takes into the node's.

   The batch blob keeps its fields; its stage orders the programs, `s` counts within a stage, and
   the pending seal holds the state a stage carries between calls, whose lanes ride beside the blob
   (`recursion::node::batch`). A larger blob a stage writes once and reads unchanged, the `B`
   profile or the deferred checks (§6.4), rides beside it too, under a seal the state holds:

   | stage | programs | `s` | the pending state |
   | --- | --- | --- | --- |
   | 1 `SHARDS`, from `BATCH_BEGIN`, `SHARD_END` or a walk's last `WORDS` | `STATEMENT(ℓ, g)` while `s < b`; at `s = b`, the first `OPENINGS` | the next position | none |
   | 9 `POSITION`, from `STATEMENT` | `SHARD(f, h)` | the position | its family, window, commitment lanes and `d_M` |
   | 6 `SHARD_END`, from `SHARD` | `SHARD_END(at)`, back to 1 `SHARDS` | the next position | the shard's digest; the seal of the walk to come, 0 for none |
   | 10 `OPENINGS`, from `OPENINGS` | `OPENINGS(at, n)` while payloads remain, then `ROOT(μ, at)` | `b` | the payloads absorbed and their chain |
   | 7 `PROFILE`, from `ROOT` | `PROFILE` | `a` | as in `GROUPS`, the profile's seal not yet among it |
   | 2 `GROUPS`, from `PROFILE` | `GROUP(κ)` while `s < b`, then the first `OPENSLICE` | the next shard | `c`; the layout's segment starts and running offsets (§5.1); `ζ`'s power; the root fold's state, `r₂` and `τ₁` among it; the consumer claim chain; the payloads' chain; the seal of the `B` profile, beside it |
   | 11 `SLICES`, from `OPENSLICE` | `OPENSLICE` while slices remain, then `ROOT_END(μ)` | `b` | as in `GROUPS`, the next slice and the slices' consumer chain among it |
   | 3 `FOLDS`, from `ROOT_END` | `FOLD(h)`, then `TERMINAL` | `h` | the successor size `μ`; the last fold's claim and its successor, the chain of its payloads or, from the final fold, the transcript's states around them (§6.4 item 6); the folds' setup claims |
   | 8 `RESPONSE`, from `TERMINAL` | `RESPONSE(w, n)` while the bulk of the lanes remains, then `RESPONSE_END(w, r)` | — | the walk, sealed with `w`: the next chunk, the transcript's state as it absorbs the lanes, `α_T`, `Z`, three points and their sums over the fields, `‖z‖²` so far; the seal of the deferred checks, beside it |
   | 4 `MERGE`, from `RESPONSE_END` | `MERGE` | — | the opening's claim `(ρ*, s*)` |
   | 5 `END`, from `MERGE` | `BATCH_END` | — | none |

   A batch is grouped by shard ([pcs.md](pcs.md) §7.1): one group a shard, so `GROUP(κ)` takes the
   shard at `s`. The **class** `c = (μ, ρ)`, the root's, is no lane of the
   advice: `ROOT(μ)` writes it into the state, `ρ` computed from the totals, and `ROOT_END(μ)`
   holds it to its own. The tail and
   the terminal are functions of `μ` alone (R10), so each program from `ROOT_END` on seals the state
   with `μ` as a constant: one tail serves every class of its successor size, and a program of
   another `μ` cannot read a state another sealed. `GROUP`, `OPENSLICE` and `PROFILE` serve every
   class (§5.1). `ROOT_END(μ)` asserts that the running
   offsets are the totals and that `s = b`, so a `GROUP` ran for every shard, and holds the
   consumer chain to the producer's, which holds the shards `a … b − 1`, in order, to the groups,
   kind by kind (§5.1): each link carries the shard's kind, point, values and commitment digests.
   The batch transcript ends at `TERMINAL`.
4. `BATCH_END(sink)`: the segment, its `g_b` and `w_b` the walk's at `b`, then its **sink**, the
   advice's choice: into `ctx0`, empty, for a child's block, which `OPEN(0, NODE)` and
   `CLOSE(0, NODE)` then close; or, a leaf's base batch, appended to the node's `segs` as its 102
   lanes ([proof.md](proof.md) §10.2), `nsegs` and `items` counting it, open even where the batch
   is its whole block: a leaf closes no block (§4.4).

A child's block is one batch, its class's whole statement ([orchestration.md](orchestration.md)
§1.1): its `BATCH` sinks into `ctx0`.

### 4.4 `CLOSE`, the takeover and the merge

`CLOSE(k, kind)` closes `ctx_k` of its kind ([proof.md](proof.md) §10.3): its merged segment is
held to the statement's values `OPEN` sealed — C2, its `identity` and `kt` the recomputed ones;
C3, `a = 0`, `g_a = g_0` and `w_a` the empty cursor's seal, `b = n` and `w_b = w_n`, and its
`glob` the statement's, which `BOUNDARY` drew from its `g_b`; C4, both strings present, `io` their
digests' (§4.2); C5, `reconciles(read, write, factors)` (step 10b). Then:

- `BASE`, `CLOSE(1, BASE)`: `(identity, io)` extends the node's claims chain (§1.2),
  `h_end ← digest(BLOCK_CLAIM: [h_end, identity, io])`, from an `h_start` the advice gives where
  it is the node's first claim; `nblocks` and `items` count it, and `ctx1` is cleared.
- `NODE`, `CLOSE(0, NODE)`: the **takeover**. `ctx0` becomes the **takeover form**
  (`recursion::node::take::Take`): a stage, the child's layer, `d_in` and `d_out`, the journal's
  claim seal, counts and chains once `TAKE` has read them, whether its link is taken, and the
  segments' walk's count and consumer chain; the phase becomes `TAKE`. `TAKE` reads the child's
  public input as its 258 words and its journal as its 159 words from the advice, each word below
  `2^32`, packs each into the lanes `append_bytes` absorbs, as `WORDS` packs a window (§4.3), and
  holds their digests to `d_in` and `d_out`. The input's first word, its layer, is the context's
  and from 1 to `ℓ − 1`, and its `ADMITTED` digest of its count and identities, an identity's lane
  a pair of words, is the node blob's `fam`, so the child admits the node's list at a lower layer
  (§1.4); the journal's `fam` is the node's and its `layer` the context's. `MERGE` takes the
  journal's setup claim, held to the form's seal of it, and returns to `IDLE` with the form at its
  **lists**, which three programs take, each from `IDLE`:
  - `TAKE_CLAIMS`, once: the child's link (§1.2). Where the child's `nblocks` is nonzero, its
    `h_start` is the node's `h_end`, or becomes the node's `h_start` before its first claim, and
    its `h_end` becomes the node's; `nblocks` adds the child's, and `items` counts the link;
  - `TAKE_SEGMENTS(sink)`, once a segment of the child's list, in order: its 102 lanes from the
    advice, extending the form's consumer chain (§1.2), then sunk into `ctx1`, the merge, or
    appended to the node's `segs`, `nsegs` and `items` counting it;
  - `TAKE_END`, last: the consumer chain and its count held to the journal's `segs` and `nsegs`,
    and the link taken; `ctx0` cleared.

**The merge.** `ctx1` holds one merged segment, which the segments of its block extend in order,
each held as it is taken by [proof.md](proof.md) §10.3's per-segment checks. A segment sunk into an
empty `ctx1` becomes its segment. One sunk into a held one extends it: its `identity` and `kt` the
held one's (C2), and its `glob`; its `a`, `g_a` and `w_a` the held one's `b`, `g_b` and `w_b` (C3);
no string in both (C4). The merged segment keeps the held one's start and takes the sunk one's end,
`read` and `write` multiplied (C5) and each string from whichever has it. A merged segment from `0`
that covers its block is closed, `OPEN(1, BASE)` then `CLOSE(1, BASE)`, which alone tell it covered,
by the statement's `n` (C3); one that will not be is passed up: `PASS` appends it to the node's
`segs`, `nsegs` and `items` counting it, and clears `ctx1`.

**A node's items.** A leaf verifies one batch of a base block and appends its segment to `segs`,
open even where the batch is its whole block: a leaf closes no block, runs no `OPEN` or `CLOSE`,
and its claims chain is empty, `nblocks = 0`. A join takes up to `F` children in order
([orchestration.md](orchestration.md) §3.1): for each, `BATCH(ctx0)`, `OPEN(0, NODE)`,
`CLOSE(0, NODE)` and the takeover, whose lists run in block order — a segment from `a > 0`, which
continues the block `ctx1` holds or begins it where the join's range starts, then the child's link,
then a segment from `0`, which begins a block. A block is closed as soon as `ctx1`'s merged segment
covers it: one a child's segment from `a > 0` completes, before that child's link; one a leaf
child holds whole, after the leaf's link, which is empty. Either way its claim falls in the chain
in block order among the children's. One that began before the join's range is passed up before
the next block begins, and the one open at the range's end after the last child. So a node passes
up at most two segments, a leaf its one and a join one for each end of its range, each merged into
one, which `FINISH` asserts; its chain runs over its claims in block order; and a join closes at
most `F` blocks, at most one ending in each child. `items` counts each `CLOSE`, each link and each
segment appended to `segs`.

### 4.5 Merges

`MERGE` merges a setup claim `(ρ_b, s_b)` into the node's running claim `(ρ_a, s_a)`: a fresh
sponge absorbs `CLAIM_MERGE` `[ρ_a, s_a, ρ_b, s_b]`, then runs [pcs.md](pcs.md) §7.3's merge of the
two, `ζ` and 22 rounds of degree 2 under `PCS_CHALLENGE` and `PCS_MESSAGE`, the rounds and `s*`
from the advice; the merged claim replaces the running one, and a false close is refused as
`Opening`, "the merge does not close", `setup::merge`'s, which no native verifier runs on two
claims as a node does. The first claim a node takes becomes its running claim with no merge:
`MERGE(first)` holds the node blob's `claim` 0 and seals the claim into it. Nested merges are C4.3 ([pcs.md](pcs.md) §7.3): if the final
claim holds, each merged one does except with probability `45/|E|` a merge. Every `BATCH` merges
its opening's claim, every `NODE` takeover its child's journal claim; the child's own opening's
claim, from the `BATCH` of its block, is merged there.

### 4.6 `START`, `FINISH`, `FLIP`

- `START`, slot 0: loads the public input window, asserts its length 1,032, `1 ≤ layer ≤ 255`,
  `1 ≤ count ≤ 16` and zero identities past `count`; computes `fam`; copies the frame list from its
  `dp` into slots 1 to `T − 2`; stores `Σ_0 = seal(LEDGER, R_0)`, `R_0` the `IDLE` phase, the node
  blob `(layer, fam, 0, 0, 0, 0, 0, 0, 0)` and no context or batch.
- `FINISH`, slot `T − 1`: the ledger check; the phase `IDLE`, no context or batch open; `items`
  nonzero and `nsegs` at most 2; `nblocks` below `2^32`, a `RANGE`, before it packs it beside
  `nsegs` into one lane, the sum of at most `F` children's counts and `F` closings being exact in
  the field ([proof.md](proof.md) §10.4, "Counts"); the running claim from the advice held to
  `claim`; stores the journal (§1.2) and its length word in the public output window.
- `FLIP`: loads `LEDGER_OUT`, stores it at `LEDGER_IN`. The plan runs one after every phase call.

### 4.7 Phases

| phase | `R.phase` | entered by | the next phase programs |
| --- | --- | --- | --- |
| `IDLE` | 0 | `START`, `OPEN_END`, `BATCH_END`, `CLOSE` of a `BASE`, a takeover's `MERGE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS`, `TAKE_END`, `PASS` | `HEADER`, `BATCH_BEGIN`, `CLOSE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS`, `TAKE_END`, `PASS`, `FINISH` |
| `OPEN_k` | `1 + k` | `HEADER` | `IDENTITY`, `ADMIT`, `KEY`, `GLOBAL`, `BOUNDARY`, `OPEN_END`, in §4.2's order, by a stage in the walk blob `R.batch` seals and counters in the work blob |
| `BATCH` | 3 | `BATCH_BEGIN` | `STATEMENT` and `SHARD` while `s < b`, each `SHARD` followed by `SHARD_END` and a public window's then by its `WORDS`; at `s = b` the `OPENINGS` walk and `ROOT`; then `PROFILE`, `GROUP` one a shard, `OPENSLICE` one an opening slice, `ROOT_END`, `FOLD`, `TERMINAL`, `RESPONSE` and `RESPONSE_END`, `MERGE`, `BATCH_END`, by stages and counters in the batch blob |
| `TAKE` | 4 | `CLOSE` of a `NODE` | `TAKE`, then `MERGE`, which leaves the takeover form at its lists (§4.4) |

`OPEN_END` returns to `IDLE` with `ctx_k` opened. `HEADER(k)` needs `ctx_k` holding a merged
segment not yet opened and `R.batch` 0; `BATCH_BEGIN` no batch open; `BATCH_END` its sink's state,
`ctx0` empty where it sinks there; `CLOSE(k)` `ctx_k` opened; `PASS`
`ctx1` holding a segment not opened; `TAKE_CLAIMS`, `TAKE_SEGMENTS` and `TAKE_END` `ctx0` at the
takeover form's lists; `FINISH` nothing open. Each program asserts its phase and its blob's
counters, so between `START` and `FINISH` the whole programs run only in the orders this table and
§4.2–§4.5 allow. The numbers are `constants::recursion::phase`, as the seal kinds of §3.4 are
`constants::recursion::seal`.

### 4.8 W, the wrap layer

W is a join of one child, the top, at layer 256, under P2BN254 and opened by Akita-G
([proof.md](proof.md) §10.5). Its table is the join's over a `NODE` child (`table::wrap_table`),
with its own `START` and `FINISH`; its class is its own (`class::WRAP`): `RX_IO` and `RX_CHAL` at
`2^18`, `RX_ARITH` and `RX_ROUNDS` at `2^22`, four advice windows.

Its windows hold its **record** (`verifier_core::wrap`, W17), seven bytes a lane, each lane's top
byte zero: 504 fixed bytes — `fam`, the top claim's identity, the setup claim `(ρ*, s*)`, the
input's and the journal's byte lengths, `u32` each — in lanes 0–71; the app's input, at most 308
bytes, in lanes 72–115; its journal, at most 16,380 bytes, from lane 116. A payload is a zero word,
then its lanes, eight bytes each: lanes 0–2,046 in the input window, 16,380 bytes, and the rest,
409, in the output window. Lanes past a string are zero in the one form `Record::read` accepts.

- `START`: the input window's length 16,380; `fam` from lanes 0–9, each lane split at the byte
  where a field lane starts and bounded below `2^56`; `R_0` at layer 256, as §4.6's.
- Between them, the join's calls for the top (F1–F3): `ADMIT(NODE)` finds its identity in the list
  `fam` digests, `TAKE` holds its journal's `fam` and layer, and each batch's setup claim and the
  journal's are merged (§4.5).
- `FINISH`: §4.6's checks to the running claim; `nsegs = 0` (F4); the fixed lanes split, the claim
  the running one (F5); each string's `string_digest` from its lanes, every block of eight absorbed
  and the state where the string ends selected at the `(m, k)` the advice names; then
  `h_start = 0`, `nblocks = 1` and `h_end` the one link of the identity and
  `io_digest_of(d_in, d_out)` (F6). It stores the output window's length word, its zero word and
  the journal's tail.

W computes no SHA-256 and evaluates no setup claim: its opening discharges `(ρ*, s*)` through its
key's two fixed prefix columns, and the circuit that verifies W hashes `d`.

## 5. Programs

| program | parameters | calls | native counterpart |
| --- | --- | --- | --- |
| `START`, `FINISH`, `FLIP` | — | 1, 1, one a phase call | — |
| `HEADER` | `k`, `kind`, the family count | 1 a closing | steps 0–2; identity messages 1–3; G1–G3 |
| `IDENTITY` | `(f, h)`, position | 1 a config family | `identity_digest`, message 4; a key entry |
| `ADMIT` | `kind`, the family count | 1 | message 5; §1.4 |
| `KEY` | — | 1 | `kt`; the final cursor (C3) |
| `GLOBAL` | the family count | 1 | `io` from the strings' digests; G5, G6 |
| `BOUNDARY`, `OPEN_END` | position; `k` | 1, 1 | G7–G9; 10b's ranges; `factors` |
| `BATCH_BEGIN`, `BATCH_END` | —; sink | 1, 1 a batch | O1; [proof.md](proof.md) §10.2 |
| `STATEMENT` | lanes `ℓ`, position | 1 a position | G6a; step 3's commitment |
| `SHARD`, `SHARD_END` | `(f, h)`; position | 1, 1 a position | steps 4–9; S1–S5; O2; the cursor, `kt` |
| `WORDS` | string, lanes a call, last | 1 a piece of a public window | 10c; `string_digest` |
| `OPENINGS` | position, payloads a call | 1 a piece of the opening payloads | [pcs.md](pcs.md) §4's opening payloads |
| `ROOT`, `ROOT_END` | the successor size `μ`, generic over the rows' `ρ` (§5.1); `ROOT` also the position | 1, 1 a batch | [pcs.md](pcs.md) §7.2's root fold; its fused and setup sumchecks |
| `PROFILE` | — | 1 a batch | `B`'s run profile |
| `GROUP` | the kind `κ` | 1 a shard | a group's terms (R8, R9) |
| `OPENSLICE` | — | 1 an opening slice | a `D` slice's terms |
| `FOLD`, `TERMINAL` | level class; terminal class, position | 1 a level; 1 | the tail (R10); §7.2's terminal (R5, R6) |
| `RESPONSE`, `RESPONSE_END` | a field's bits `w`; lanes a call `n`, or chunks left `r` | 1 a piece of the response | the response (R7); (159)–(161), the terminal's scan, the proof's merge |
| `MERGE` | first | 1 a claim | [pcs.md](pcs.md) §7.3 |
| `CLOSE` | `k`, kind | 1 a context | C2–C5; [proof.md](proof.md) §10.3 |
| `TAKE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS`, `TAKE_END` | —; —; sink; — | 1, 1, 1 a segment, 1 a child | §4.4 |
| `PASS` | — | 1 a segment passed up | §4.4 |

A parameter `(f, h)` ranges over the standard pairs ([orchestration.md](orchestration.md) §1.2) and
the node statement's families at theirs; `κ` over their kinds; and a root's and a tail's `μ`
over the successor sizes of the class set, the root classes their batches reach or a superset
(§5.1, §6.4). Of `OPEN`'s programs only `HEADER` and `OPEN_END` take the
context `k` (§4.2). Every program's ops fit one call: fewer than `2^20`, its `RX_ARITH` and
`RX_CHAL` ops within the class's heights ([rx.md](rx.md) §7); a step too large for one is split
into calls by its blob's counters.

**A leaf's calls.** A leaf of one batch of `n` shards and `B` root blocks makes `START`;
`BATCH_BEGIN`, for each position a `STATEMENT`, a `SHARD` and a `SHARD_END`, the strings' `WORDS`
where it holds a public window, `⌈B/2048⌉` `OPENINGS`, `ROOT`, `PROFILE`, `n` `GROUP`s,
`⌈B/256⌉` `OPENSLICE`s, `ROOT_END`, its tail's `FOLD`s and `TERMINAL`, the response's walk,
`MERGE` and `BATCH_END`; and `FINISH`, with no `OPEN` or `CLOSE`, since a leaf closes no block. That
is `4n + ⌈B/256⌉ + ⌈B/2048⌉` phase calls and about 20 more beside the strings', each followed by
its `FLIP`, within the class's `T − 2` prover slots (§6.4). A closing, always a join's, is
`OPEN(1, BASE)`'s `m + 6` calls, `m` the config's families, and its `CLOSE`.

### 5.1 The generic opening

`OPENINGS`, `ROOT`, `PROFILE`, `GROUP`, `OPENSLICE` and `ROOT_END` verify [pcs.md](pcs.md) §7's
batched root for whatever list of kinds a batch's shards have, in order, as `pcs_verify::verify`
does: no list is compiled into them. A shard's **kind** is `κ = (v, |M|, |W|, |S|)`,
`verifier_core::Kind`: its trace variables and its circuit's `M`, `W` and `S` column counts by
group (`verifier_core::committed_groups`), 0 for a group it has not, never counted off a shard's
commitments in order; `INIT_TEARDOWN`'s counts are `[2, 0, 1]` ([memory.md](memory.md) §3.3), not
`[2, 1, 0]`. A family at a height has one kind, which fixes its commitments' shapes and root level
([pcs.md](pcs.md) §5) and is a constant of `SHARD(f, h)`. Everything the root's layout takes from
the list is a value the programs compute and the batch blob carries:

1. **Totals.** A kind `κ` has `n(κ) = (|M| + |W| + |S|)·2^v / (2048·m)` root blocks, `m` its root
   level's block length (`root-geometry.txt`'s `blocks`), and at its root level a response, its
   blocks' partials and images, a fold row and `n_A` inner rows, an outer slice for each `slice`
   blocks of a commitment with its `n_B` rows and its chain, and a claim a column. Each
   `SHARD(f, h)` advances the batch's **totals** by its kind — blocks, response digits, image and
   quotient runs, rows, outer slices, chains and claims — each part at a multiple of its run, as
   [pcs.md](pcs.md) §4 lays a group after the one before it.
2. **The class.** A batch's **root class** is `c = (μ, ρ)`, `ρ = ⌈log₂ rows⌉`: its successor's
   `2^μ` entries and `τ₁`'s length, which fix every message the root fold reads and draws after its
   opening payloads, and its tail (R10). The programs are a successor size's, generic over `ρ`:
   `ROOT(μ, at)` holds the totals to `μ` — the layout they give, [pcs.md](pcs.md) §4's segments
   each after the one before it at a multiple of its longest run, ends at a `len` with
   `⌈log₂ len⌉ = μ` — computes the segments' starts and the rows' count, and draws `τ₁` at that
   count's `ρ`, data. `ρ` lies in the band `[ρ_lo(μ), ρ_hi(μ)]` the class set holds for `μ`
   (§6.4): `ROOT` draws the first `ρ_lo(μ)` coordinates as any challenge and each later `j` under
   the bit `b_j = [rows > 2^j]`, item 6's comparison. A challenge absorbs its tag and squeezes, so
   every one leaves the batch sponge at the positions `(0, 2)` ([transcript.md](transcript.md) §3),
   the state before a conditional draw's and the state after it alike: `ROOT` saves both, keeps
   the second where `b_j = 1` and the first where not, lane by lane, `s + b_j·(s′ − s)`, and
   restores the sponge from the kept lanes, and the coordinate is `b_j·c_j`. So the sponge draws
   the native `⌈log₂ rows⌉` challenges, the transcript is `pcs_verify::verify`'s, and `τ₁` is
   carried padded with zeros to `ρ_hi(μ)`: `eq` at a point padded with zeros is `eq` at the point
   for every row below `2^ρ` (item 4), so one `ROOT(μ)` and one `ROOT_END(μ)` serve every `ρ` of
   the band. A conditional draw costs its permutation and about 40 rows; the bits, `[rows > 2^j]`
   for `j` in the band, four rows each.
3. **Coordinates.** Block `λ`'s challenge is drawn at coordinate `λ`, the blocks numbered group by
   group ([pcs.md](pcs.md) §7.1). `GROUP(κ)` draws its `n(κ)` blocks' at `F + k`, `k < n(κ)`, `F`
   the running **first block**, the blocks of the groups before it: each at `α` and, the root being
   a packing level, at `α^stride` (the paper's (114)), each a `CHECK` in `RX_CHAL`'s data mode
   ([rx.md](rx.md) §5.4), its coordinate an `OUT1` of `F + k`, which `GROUP` computes. So every
   coordinate reaches its `CHECK` through a port the program writes, never from the advice, and is
   the one `pcs_verify::verify` draws for that block. A `GROUP(κ)` call holds `258 + 12·n(κ)`
   `RX_CHAL` ops: two 128-entry power tables and the root's two entries, and two challenges of six
   ops a block. `ROOT`, `PROFILE`, `OPENSLICE` and `ROOT_END` draw none; `FOLD` and `TERMINAL`
   draw `[0, B_h)` of their level in the constant mode, constants of the root's successor size
   (R10).
4. **Offsets.** Every place of the root's layout a term reads — a response's planes, a block's
   partials and images, a row's quotients, a slice's chain, each segment's start — and the rows'
   and the claims' numbering are values: the starts `ROOT` computes and the **running offsets**,
   which each `GROUP` advances by its kind as `SHARD` advanced the totals, `F` among them, and
   `ζ`'s power, claim `a`'s weight `ζ^a`, carried from group to group. A term at a data offset is
   the term at a constant one, its factors read where they lie ([pcs.md](pcs.md) §4.2). A run of
   `2^j` entries at `A`, a multiple of `2^j`, weighs
   `eq(r₂, A + w) = eq(r₂_{<j}, w)·eq(r₂_{≥j}, X)`, `X = A/2^j` its index among runs of its length;
   with `A` data, `X` is too, and its factor is a product of six-bit digits' factors, each `READ`
   from a 64-entry table of six of `r₂`'s coordinates built once a call. A row's weight `eq(τ₁, row)` at a data row is a digit product the
   same way. `r₂` and `τ₁`, which `ROOT(μ)` draws at `μ` and at `ρ` (item 2), are carried padded with zeros to
   the table's longest: `eq` at a point padded with zeros is `eq` at the point for every index the
   point covers, so one `GROUP(κ)` serves every class.

   - **The digit split**, `DIGITS(x, k)`, of a base value `x` the program computed: `x_0 = x`; for
     `i < k − 1`, `x_{i+1} = SPLIT(2^10·x_i)` at 16, its high part, and the digit
     `d_i = x_i − 64·x_{i+1}`, a `MUL` by a constant, the `SPLIT` and a `MULADD`; and
     `d_{k−1} = x_{k−1}`. RX's `SPLIT` takes shifts of 16 to 32 and answers for its high part only
     once a later op bounds it ([rx.md](rx.md) §2.2); here every digit is the index of its factor's
     `READ`, which holds it below 64, the last high part `d_{k−1}` among them. The recomposition
     `x = Σ_{i<k} 64^i·d_i` holds in the field by construction, each `d_i` being
     `x_i − 64·x_{i+1}`, and with every digit below 64 the sum is below `64^k ≤ 2^48 < p` for
     `k ≤ 8`, so it holds on the integers: the digits are `x`'s, the only ones, each `x_{i+1}` is
     `⌊x_i/64⌋`, below `2^42` as `SPLIT` at 16 asks, and each low part `2^10·d_i` lies in
     `[0, 2^16)`. An `x` of `64^k` or more has no digits and the run fails there, so `k` is a
     constant of the program, fixed at emission above every offset a legal batch reaches (its
     layout bound, §6.4). It costs `3(k − 1)` rows, beside the
     `k` `READ`s and `k − 1` products its factor takes.
   - **Carries.** The runs a part lays one after another, `X + u` for `u` below `U`, a constant of
     the program (a kind's blocks, say), split `X` once, `X = 64H + a`, `a = d_0` and `H = x_1`. Run
     `u`'s low digit is `(a + u) mod 64` and its high part `H + ⌊(a + u)/64⌋`, a carry the data `a`
     decides, which may run through `H`'s digits. So no digit is adjusted by hand: the program
     builds one **joined table**, `J[i] = T[i mod 64]·E_{⌊i/64⌋}` for `i < U + 63`, `T` the 64-entry
     table of the six coordinates after the run's and `E_c` the high factor `eq(r₂_high, H + c)`,
     each the product of `DIGITS(H + c, k − 1)`'s factors, `H + c` split afresh; and it reads run
     `u`'s weight as `J[a + u]`, a `READ` at index `a` among the 64 entries from `J[u]`, which holds
     `a` below 64. Building `J` takes `U + 63` products and `⌈(U + 63)/64⌉` high factors, each but
     `E_0`, which `X`'s own digits give, a split of `H + c`; each run then takes one `READ` and its
     term's `MULADD`, where a constant offset takes the `MULADD` alone.
5. **Kinds held.** `SHARD(f, h)` puts its kind in its claim link (§4.3) and `GROUP(κ)` its `κ` in
   its own, so `ROOT_END`'s chain equality holds the shards `a … b − 1`, in order, to the groups,
   kind by kind, besides their digests, points and values. The prover chooses which `GROUP` runs at
   a shard; one of another kind breaks the chain there. Without the kind, two kinds alike in
   variables, column total and every commitment's payload count could trade columns between
   commitments, and the opening would check a claim against another column. With it, the totals,
   `SHARD`'s from its constants, and the running offsets, `GROUP`'s from its, are functions of the
   same kinds, which `ROOT_END` holds equal, and the layout, the coordinates and the numbering are
   the ones `pcs_verify::verify` computes from the batch's own kinds.
6. **Opening slices.** One opening matrix `D` binds the partials in `⌈B/256⌉` slices, `B` the
   batch's blocks ([pcs.md](pcs.md) §4). `OPENINGS(at, n)` absorbs their payloads into the batch
   transcript, `n` a call from the batch sponge's position `at`, and extends a `LIST` chain with
   each. `OPENSLICE`, one call a slice in order, reads its slice's payload and extends a chain of
   its own with it, and adds the slice's opening rows' terms, its `D` view's weights in `ω̃(ρ)`,
   its quotients' and its chain's, each at the slice's data offsets. `ROOT_END` holds the two
   chains equal, so every slice is taken once, in order, with the payload the transcript absorbed.
   An outer slice's chain terms are its group's, in `GROUP`.

   **Width and rank.** The matrix is `w = min(B, 256)` root blocks wide at rank `n_D`, the least
   the ℓ∞ table gives at `w`'s columns at the root's fixed fields ([pcs.md](pcs.md) §6), as
   `Schedule::plan` takes `open_blocks` and `n_d`: functions of the verified total `B` alone, which
   `ROOT(μ)` reads from the totals (item 1) and computes once a batch, carrying them in the state.
   `q = ⌊B/256⌋` and `r = B mod 256` are item 4's split at eight bits, `SPLIT(2^8·B)` at 16 with
   `q` held below `2^16` by a `RANGE`, `B` being at most `K·n_max` by its construction; the slice
   count is `o = q + [r ≥ 1]`, `w = B + [q ≥ 1]·(256 − B)`, and `n_D = 1 + Σ_t [w ≥ t]` over the
   widths `t ≤ 256` at which the table's rank steps up, constants of the table. A comparison
   `[x ≥ t]`, `x` and `t` below `2^16`, is the high part of `SPLIT(x + 2^16 − t)` at 16, held to
   `{0, 1}` by `o·(o − 1) = 0`: four rows, a data `t` one more. Every slice is viewed at the
   batch's `w` and `n_D`, the last included, as `Schedule::plan` applies one matrix to every
   slice: `OPENSLICE` `i` binds the blocks `[w·i, min(w·(i + 1), B))`, the last `B − w·(o − 1)`
   of them, fewer than `w` where `w` does not divide `B`, its count `min(w, B − w·i)` a data
   comparison. `ROOT`'s part is about 20 rows and four a step of the rank.
7. **The profiles.** `PROFILE` computes the `B` view's run profile (§6.4 item 3) once a root, at the
   longest view among the table's kinds, so one `PROFILE` serves every batch, and the `D` view's:
   `F_D(j)`, the sums of a block's partial runs at `j·c_D`, `c_D = d_op·δ/64` a block's elements,
   for `j` below the table's largest rank times `OPEN_SLICE`'s 256 blocks. The batch's view is `w`
   blocks wide, data (item 6), so row `r`'s block `k` is `F_D(r·w + k)`, a `READ` at a data index:
   one `F_D` serves every width. `PROFILE` seals both into the state; each `GROUP` reads `F` and
   each `OPENSLICE` reads `F_D`, held to the seal.
8. **The ends.** `ROOT_END(μ)` adds the terms no group or slice holds, the scalar row's and
   `κ̃(r₂)`, and makes the fused and setup sumchecks' last checks; it asserts that the running
   offsets are the totals, that `s = b` and that the claim chains are equal.
9. **Refusals.** A batch of more than `K` shards, or with a shard of a family or height its class
   does not support, has no program: `recursion::plan` refuses it, `Refusal::Unsupported`, before
   any VM runs — a refusal of the class, not of the batch, which may be valid. No frame list makes
   the node accept one either: no `SHARD` of an unsupported pair exists, and item 5 holds every
   group to its shard's kind.

## 6. The verifier compiler

`crates/recursion` writes the verifier once more, as programs over a **builder** with three back
ends. The programs are part of a node's identity: a wrong program is a soundness bug of the rank of
a missing gate.

### 6.1 The builder

`recursion::Builder` is RX's machine as a typed interface ([rx.md](rx.md) §2): `Fp2` values,
base values and lanes; `CONST`, `ADD`, `SUB`, `MUL`, `MULADD`, `INV`, `ASSERT_EQ`, `ASSERT_ZERO`,
`RANGE`, `SPLIT`, `READ`; a sponge with [transcript.md](transcript.md) §3's typed messages, its
lanes absorbed from the advice where they lie or from values, its challenges and digests as values;
a folding challenge's value `c(α)` from its stream ([rx.md](rx.md) §2.4), at a constant coordinate
(`chal_eval`) or at one the program computes, `RX_CHAL`'s data mode (`chal_eval_at`); loads at
`dp + c` and at an absolute address; the ledger's load, check and store (§3.2); the advice's hints.
The **conjugate** of a value `v = (c0, c1)`, `v^p` (`conj`), is `(c0, −c1)`, as 2 is a non-square
mod `p` ([primitives.md](primitives.md) §1); no builder op gives a value's coordinates, so `conj`'s
default computes `v^p` by squaring, 122 `MUL`s, which the native and RX back ends keep. The op list,
where a value is its coordinates' two wires, overrides it with one subtraction (§6.7).
Every program of §5 is a Rust function over a `Builder`, written against the native functions it
mirrors (`gkr_verify::verify`, `pcs_verify::verify`, `verifier_core::derive_global_phase`, …),
never copied from them.

### 6.2 The native back end

`recursion::Native` evaluates a program on values, reading the advice from a tape, and fails at
the first false assertion with the class of the native step it mirrors (`VerifyError`,
[proof.md](proof.md) §6). `recursion::native::run(node_input, class, items) -> Result<Run,
Refusal>` runs §4's steps over the items in their plan's order (§6.5), the ledger included, and
returns the journal, the lists and every call's data and record, or the refusal, which names the
class and, at a call, the program and op: it is the node's verifier without the VM, and the plan's
source. `class` is the node's, its supported pairs and batch bound (§6.4): a batch of more than
`K` shards, or with a shard of a pair it does not support, is refused before `START`,
`Refusal::Unsupported`. Its items: a base batch, its segment appended to `segs`, open (a leaf's
one item); a child node's proof and its lists, `BATCH(ctx0)`,
`OPEN(0, NODE)`, `CLOSE(0, NODE)` and the takeover, its link taken and each segment merged into
`ctx1` or appended to `segs`; a base block's closing, `OPEN(1, BASE)` and `CLOSE(1, BASE)` on
`ctx1`'s merged segment, from the block's closing inputs — its header and `z_n` — and its key
([orchestration.md](orchestration.md) §2); and a `PASS`. A base batch is its `BatchReady` and its
block's key, the cursor's values at its start among it, and nothing else of its block. The
items name their sinks, in the order §4.4 gives a node's items.

### 6.3 The RX back end

`recursion::Emit` records a program as `.apogee.rx` records ([rx.md](rx.md) §3.1): a value per
`RX_ARITH` op at its stamp, operand offsets, ports between the families, sponge states chained by
`prev`, a rate block per `RX_IO` op, a challenge per `RX_CHAL` sequence. It refuses, as a compiler
error, a program that breaks [rx.md](rx.md) §3.3 or §3's rules L3–L5: a store not last, a store at
a `dp`-relative address or outside the program's targets, a stored lane whose operands do not reach
op 0, more ops than one call holds or the class's heights take; a challenge whose `PICK`s read two
power blocks, whose sums would mix the powers of two bases, is §3.3's (rule 3), and a data `CHECK`
whose port no earlier `OUT1` of the program writes its rule 2. It also refuses what no advice could
make run and §3.3 does not read: a RAM word a program touches twice. A rate block is one op where
it can be: its squeezes, the absorbs over them and the permutation share an op, the lanes absorbed
from RAM where they lie, and an op keeps its state instead only where a value it squeezed or loaded
is used before the block ends, or a lane to absorb lies off the op's base.

### 6.4 Tables

A **table** is the list of programs `recursion::table` emits, in a fixed order, concatenated into
`.apogee.rx`; a program's `rpc_0` is its offset. It is a function of the **supported families**,
each at its **standard height** `h_f` ([orchestration.md](orchestration.md) §1.2), and of the
**batch bound** its `BATCH_BEGIN` holds alone — never of a profile or a guest's counts:

- **The leaf's** verifies one batch of at most `K` base shards ([proof.md](proof.md) §5.1), and
  closes no block: for each supported family, `SHARD(f, h_f)`, the `GROUP(κ)` of its kind and the
  `STATEMENT`s of its memory commitment's length at every position; one `PROFILE`, at the longest
  `B` view among the supported kinds; `OPENINGS` at its positions and `OPENSLICE`; for every
  successor size `μ` of its **class set** (below), `ROOT(μ, ·)` at its positions, `ROOT_END(μ)` and
  one tail (`FOLD`, `TERMINAL`), which every class of that `μ` shares (§5.1 item 2, R10), with the
  response's walk for each `w` the tails have; `WORDS` for both strings; and the fixed programs,
  `SHARD_END` at its four positions and `BATCH_END` into `segs` among them. It holds no `OPEN` or
  `CLOSE`.
- **The join's** verifies up to `F` node proofs and closes the base blocks they complete: the `NODE`
  path for the node statement — its `(f, h)` pairs' `SHARD`, `STATEMENT` and `GROUP`, its batch's
  successor sizes' roots and tails, `OPEN(0, NODE)`'s header for the node config, each node family's
  `IDENTITY(f, h)` at each position, which its walk takes as a base block's takes its own, and
  `CLOSE(0, NODE)` — the takeover, `TAKE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS` into each sink, `TAKE_END`
  and `PASS`; the closing of base blocks, for each supported family its `IDENTITY(f, h_f)` at each
  position its configs give it, `HEADER`, `ADMIT` and `GLOBAL` at each family count its configs
  have, `KEY`, `BOUNDARY` at each position, `OPEN_END` and `CLOSE(1, BASE)`; and the fixed programs.
  It holds no base shard's `SHARD` or `GROUP`. Its batch bound is the node statement's shard count.

A block whose config's families are supported, each at its standard height, has every program its
leaves and its closing call, whatever its counts: no program is chosen by a block's counts, and no
block is routed by its config. The circuits' digests `IDENTITY` absorbs are constants of the
table, from `verifier_core::circuit_digest` over the registry at emission.

Each RX family's part lies below the family's height ([rx.md](rx.md) §3.2). The node's `RX_ARITH`
table stays below its height by sharing program parts, each emitted once and run as calls of its
own, its state carried between them in the batch blob (§4.3) or the walk blob (§4.2), and by
reading the ledger's record where it lies:

1. `SHARD`'s GKR pass, with all `SHARD` does but O2's absorb, is one program a `(f, h)`,
   `SHARD(f, h)`, shared by its four positions; O2's absorb, at the batch sponge's position `at`, is
   `SHARD_END(at)`, a small program of each position. `SHARD` seals its digest and the seal of a
   public window's walk to come as the pending state of the stage `SHARD_END`; `SHARD_END`
   absorbs the digest and leaves the walk's seal pending.
2. `TERMINAL`'s response (R7) is checked by a walk of fixed programs that every tail of `w`-bit
   fields shares, as `WORDS` reads a window. The response's `N_z = 64·m` coefficients are `m`
   chunks of `d = 64`, and 64 lanes of `k = ⌊63/w⌋` fields hold `k` whole chunks:
   `RESPONSE(w, n)` reads `n` lanes, 64, 256 or 2048, from a chunk's start, `RESPONSE_END(w, r)`
   the last `⌈64r/k⌉`, `r = m mod k` chunks and the tail. `TERMINAL` absorbs the lanes into the
   batch transcript where they lie, reading no value, and hands the walk the transcript's state
   before them and after them; the walk absorbs its lanes from the first and holds its state at its
   end to the second, so its lanes are the transcript's. The walk's state is sealed with `w`, so a
   walk program of another `w` reads none of it.

   Each lane is taken apart into its `k` fields, low first (`LANE`). At `w ≥ 16`, `SPLIT` takes
   them: `k − 1` `SPLIT`s at `w`, each high part split again, the last, the top field, held below
   `2^w` by `RANGE`. Each low part is in `[0, 2^w)`, so every high part is below `2^{(k−1)·w} ≤
   2^{63−w}` and is the lane's high part ([rx.md](rx.md) §2.2): the lane is `Σ_i f_i·2^{w·i}` on
   the integers, below `2^{k·w} ≤ 2^63`, and the fields are its bits as `pack_lanes` lays them,
   a lane with a bit past them refused as `LANE` at its top field. Below 16 bits, which `SPLIT`
   cannot split at, the fields are hints after the lanes, each held below `2^32` and their
   recomposition held to the lane. Each field is then held to `[0, 2Z]` (`FIELD`), `2Z − f` below
   `2^32` (`2Z < 2^w`, so a field above `2Z` makes it `p − (f − 2Z)`), or to 0 past `N_z`
   (`TAIL`); lane by lane, so that only a lane `pack_lanes` makes passes. A piece sums `‖z‖²`,
   `z = f − Z`, as
   `live·Z² − Σ f·(2Z − f)`, each `(f − Z)² = Z² − f·(2Z − f)` a product over the value `FIELD`
   bounds; it is below `N_z·Z² < 2^62`, which `TERMINAL`'s emission holds of its terminal, so the
   field sums it exactly. A chunk at a time, the walk adds `f̃_x(α_T) = Σ_j f_{64x+j}·α_T^j`, by Horner, into
   three sums `Σ_x eq(ρ, x)·f̃_x(α_T)`: at `ρ_pos`, its conjugate and the scan's `ρ_T` coordinates
   of the columns, each `eq(ρ, x)` the product of two 64-entry tables of `ρ`'s six low and six high
   coordinates, `ρ` padded with zeros to twelve (`m ≤ 2^12`). (160) and the scan weigh the sums over
   `z`: `z̃_x(α_T) = f̃_x(α_T) − Z·Σ_{j<64} α_T^j`, and `Σ_{x<m} eq(ρ, x) = 1`, the padding's zeros
   fixing the bits past `log₂ m` and each of the others summing to `(1 − ρ_b) + ρ_b`; so each sum
   over `z` is its sum over `f` less `Z·Σ_j α_T^j`, which the end takes once,
   `Σ_{j<64} α^j = Π_{t<6} (1 + α^{2^t})`. The walk covers every chunk below `m` once: the
   transcript's state at its end fixes the lanes it absorbed, and with them its calls' chunks. The
   end holds the state's 16 lanes, not its position, and the overwrite duplex can leave one state
   after two absorbs of as many permutations, so a table's build asserts that no two
   `RESPONSE_END(w, r)` of one `w` can end a walk in one rate block, whatever bulk pieces precede
   each (`response::assert_ends_apart`).
   These are identities on the integers and in the field: the walk refuses what `verify::terminal`
   refuses, with its class, and draws nothing.

   `TERMINAL` computes every check `verify::terminal` makes after the response, and the proof's
   merge's, to a value, and seals them beside the walk's state; `RESPONSE_END` makes them in
   `verify`'s order once the walk is done: `‖z‖² ≤ S_max` (`BOUND`), (159), (160), (161), the
   scan, the merge. A coordinate that refuses the nonce is refused at `TERMINAL`, before the
   response, as `verify` refuses it.
3. The `B` view's run profile ([pcs.md](pcs.md) §4.1, §4.2), which every `GROUP` call of a root
   reads, is computed once a root, by `PROFILE` after `ROOT`: the runs' sums `F(j)` for `j` below
   the longest `n_B·W_g` among the table's kinds, so that group `g`'s row `i`, run `k`, is
   `F(i·W_g + k)`, `W_g` its view's runs a row. `PROFILE` seals `F` into the state of the stage
   `GROUPS`, its lanes beside it; each `GROUP` reads them and holds them to the seal. The `D`
   view's `F_D` likewise (§5.1 item 7), which each `OPENSLICE` reads.
4. `OPEN`'s walk (§4.2). Its one program whose sponge the statement's positions move,
   `BOUNDARY(g)`, is a program of the walk blob alone at each of eight positions; every other is a
   body at the one position its config's family count fixes, `IDENTITY(f, h)` at each its family's
   place in a config gives it. The walk names no context, so a table holds it once for both, and
   no family but through `IDENTITY(f, h)`'s constants: `KEY` makes the key root and the final
   cursor from the key chain's entries whatever the config. Each blob a walk program reads is
   absorbed into its seal where it lies, a lane an op where loading it and sealing the values took
   two.
5. Every phase program's entry, and `FINISH`'s, absorbs `R` into the ledger's seal where it lies
   (L2), as item 4's blobs are absorbed, where it loaded `R`'s 33 lanes and sealed the values: 33
   ops fewer a program. A `BATCH` program's entry reads the batch blob so too, held to `R.batch`,
   in every call of every batch a run makes. Each word is touched once ([rx.md](rx.md) §2.5): a
   lane two sponges absorb, such as a successor's, which the transcript absorbs and its chain
   seals, or a memory commitment's, which the global sponge and `d_M`'s absorb, is read once and
   moved to the second as a value.
6. The final fold's successor, the terminal's inner images (R6), is not chained. The fold
   absorbs its payloads into the batch transcript where they lie, reading no value, and passes on
   in `P` the transcript's states before them, just after its root challenge (two lanes squeezed,
   none absorbed, a position the fold asserts as it is emitted), and after them. `TERMINAL`
   restores the first, absorbs its images from it as the same messages, reading them as values,
   and holds its state to the second: images not the fold's successor are refused as `CARRY`, as
   their chain refused them. Both states are the transcript's, computed by the fold and sealed in
   `P`, so the prover chooses neither; two lists that take one state to one state are a collision
   of the permutation, as two lists with one chain are (§3.5), and the 16-lane state is wider than
   the chain's 8-lane digest. The same message, so the same transcript: the fold's later
   challenges are drawn after the images it absorbed. Where the chain took two ops a lane in the
   fold, a load and a move to the chain's sponge, and the chain's permutations, the states take
   about 70 ops a batch.
7. The root's parts (§5.1). `GROUP(κ)` is one program a kind, whatever the class and the kinds
   beside it in a batch; `OPENSLICE` and `PROFILE` are one a table; only `ROOT(μ, ·)`,
   `ROOT_END(μ)` and the tail are a successor size's, each shared by every class of that size
   (§5.1 item 2, R10). `ROOT`'s position moves its first message alone,
   `ζ`'s draw: a squeeze restarts the absorbs at lane 0 ([transcript.md](transcript.md) §2), so
   `ROOT` and each fold leave the batch sponge at one position.

What each sharing saves is measured from the programs' records
(`crates/recursion/tests/capacity.rs`) at the supported families and `K`.

**As emitted** (`recursion::table`). Each program is emitted once, under its spec and the class's
limits (§5), so a program beyond them is a compiler error, and named by its parameters
(`recursion::table::names`), the names the native run gives its calls. Its walk positions are those
the messages' two-lane frames give ([transcript.md](transcript.md) §3): the identity sponge holds
`2m + 9` lanes after `HEADER(m)`, and each `IDENTITY` adds its setup commitment's `2 + lanes`; the
global sponge `3m + 9` after G1–G3, `GLOBAL`'s 20 more, `g_0` at `3m + 29`, then each position's
`SHARD_POSITION`, 4 lanes, and memory commitment, `2 + ℓ`. So `HEADER`, `ADMIT` and `GLOBAL` are at
the one position their family count fixes, and `IDENTITY(f, h)` at each its family's place in a
config gives it, at most four; `STATEMENT` and `BOUNDARY` at all eight, the positions before them
moving them; `SHARD_END`, `OPENINGS` and `ROOT` at the positions the batch's messages leave its
sponge; and `FOLD` and `TERMINAL` at position 4 alone, where `ROOT` and each fold leave the batch
sponge. The response's walk is at the pieces its tail takes. `ADMIT`'s one position, `4m + 9` lanes past a
multiple of 8 (`open::admit_position`), holds because every registered circuit's setup commitment
is a multiple of 8 lanes (`open::setup_aligned`), so each `IDENTITY` moves the identity sponge by
2: the table holds `ADMIT(kind, m)` there alone, and at all eight positions over a circuit whose
setup commitment is not. It holds `IDENTITY` and `GLOBAL` at all eight, a superset of the
positions a walk reaches; a program resumes a sponge only at its own position, so one past them is
never called. Base configs close from `ctx1` and the node config from `ctx0`, with one walk (§4.2),
each config whole: `HEADER(m)`
counts its every family and the walk takes each one's `IDENTITY`, so a config names every family
it has, one of no shard at count 0. The table's rows against the heights are measured from the
programs' records (`crates/recursion/tests/capacity.rs`); a table at or above a height is one whose
image does not derive (`RxTableTooShort`).

**What a run takes** is the sum of its calls' programs, so a part a batch runs
counts once a batch, in every leaf and every child of a join, where the table counts it once. The
response's walk is one: a tail of `m = 512` chunks of fields of `w = 19` bits, three a lane, has
10,923 lanes, which item 2's walk takes apart by `SPLIT`, summing the norm over the value `FIELD`
bounds, 18 `RX_ARITH` ops a lane where hints took 25, in pieces of up to 2,048 lanes:
`RESPONSE(19, n)` 2,653, 6,260 and 39,943 ops at 64, 256 and 2,048 lanes and `RESPONSE_END(19, 2)`
2,360, 51,216 in the table; a batch's walk 10 calls and 219,901 ops, where pieces of at most 256
lanes of hinted fields took 44 calls and 346,313 (`crates/recursion/tests/capacity.rs`).

**The static check.** A table at or above a height has no image (`RxTableTooShort`, [rx.md](rx.md)
§3.2); `prove_final`'s setups derive both. `capacity.rs` holds the leaf's worst run within the
class's capacity — its `T − 2` prover slots, its advice windows and one shard of each RX family at
its heights ([orchestration.md](orchestration.md) §1, §1.4) — each resource a sum over a run's
calls: `K` shards, each of the supported family that costs most in that resource, under the
successor size of the class set whose root and tail cost most, at its largest `ρ`, at the largest
strings. The root classes are the class set's (below), which covers every order of a batch's shards,
not one: a root lays each group's response at a multiple of its plane after the group before it
([pcs.md](pcs.md) §4), so the same shards in another order may end at another length and reach
another class. The worst run bounds `K` ([orchestration.md](orchestration.md) §1.2): a leaf's
challenges, `258 + 12·n(κ)` `RX_CHAL` rows a shard beside the rows `t_c` its successor size's tail
draws, fill one shard of at most `2^20` ([rx.md](rx.md) §4.3), so

```text
K  ≤  ⌊(2^20 − t_c) / (258 + 12·n_max)⌋        n_max = max over the supported pairs of n(f, h_f)
```

`n(f, h)` a pair's root blocks (`root-geometry.txt`'s `blocks`, §5.1 item 1) and `t_c` the most
`RX_CHAL` rows the tail of any class of the class set draws. At the standard heights
([circuits.md](circuits.md) §1.1) `n_max` is 356, `JUMP_BRANCH_SLT`'s at `2^20`: 4,530 rows a
shard, so `K` is below 232 less the tail's share, where `POSEIDON2` at `2^22`, of 1,176 blocks,
held it to about 72. Both checks run without proving, never while a node runs: a batch of at most
`K` supported shards fits by construction, and nothing is priced or refused for its size at
runtime.

**The class set**, `recursion::classes`, is the root classes the leaf's table holds: a sound set,
every `(μ, ρ)` some legal batch reaches — any mix of the supported pairs, in any order, of any
length from 1 to `K` — or a conservative superset of it, never fewer. The superset: every `μ` from
the least a single supported shard reaches to `c_K`'s, the class of the layout bound, and for each
every `ρ` from the least one shard's rows give to the most `K` shards' can, each group's fold and
inner rows, each outer and opening slice's rows and each chain's at their largest. The tails are one
a `μ`. The layout bound's length is the lesser of each segment's most summed and `K` times the most
one kind's parts and plane come to, with every segment's alignment run and the batch-wide segments:
a shard's parts are all its own kind's. A `μ`'s programs read the batch's layout from its data and
are compiled from `μ` alone — the planner lays out all past the root from the successor's class, and
every root level shares the fields `ROOT` reads — so each is compiled from a **template**, any batch
that plans at `μ`, of any length: `recursion::classes::templates` repeats each kind, the largest
single class first, until its class passes the range or meets classes found, a copy moving the class
by at most one, and a `μ` of the range that a schedule plans with no template refuses the leaf
(`TableError::NoTemplate`). No template is sampled. No class is chosen by a block, and a batch whose
class the set lacked would have no program, so the set is checked against the planner on sampled
batches (`crates/recursion/tests/classes.rs`).

**The leaf's fit, measured** (`capacity.rs`, without proving): at `K` = 32 the leaf's table over
the standard pairs has 13 successor sizes and 330 programs, 64.1% of `N22`'s `2^22` `RX_ARITH`
rows, and the static check's worst run 64.2%; every other family's part is smaller.

### 6.5 The plan

`recursion::plan(table, node_input, items) -> Plan`, the table the leaf's or the join's (§6.4), runs
the native back end in the class's layout and lays out what each call reads: the frame list, slot
`j` the run's `j`-th call after `START` — its program's rpc and op count in the table, found by the
name the run gave it, and its data pointer — with `COUNT = 0` in every slot past the last call and a
`FLIP` after every phase call, whose `DATA` is 0, as it reads none; and the advice's payload (§2.4),
its length word the executor's: the frame list, `FINISH`'s data at the pointer the image fixes, then
each phase call's, in call order: its record and blobs, proof bytes and hints (the merges' rounds,
the walks' entries, the paths and the cursor). A batch's `GROUP`s are its shards' kinds', in order,
and its `ROOT` and `ROOT_END` its successor size's, and §6.4's shared parts run as calls of their
own. Before any VM runs, it refuses a batch of more than `K` shards or of an unsupported pair,
`Refusal::Unsupported` (§5.1), and items beyond the class's capacity
([orchestration.md](orchestration.md) §1.4), `PlanError::Capacity`: more calls than the `T − 2`
prover slots, a payload beyond the class's `k` windows, `4(k·h − 1)` bytes, or rows beyond one shard
of an RX family, every slot's frame row among `RX_IO`'s — a guard that no batch of at most `K`
supported shards meets (§6.4). The host pads that payload to the `k` windows and proves the node
over it ([orchestration.md](orchestration.md) §2.1, `recursion::prove_leaf`, `prove_join`); the
executor computes RX's own hints (`INV`, `SPLIT`, positions) itself ([rx.md](rx.md) §4.1).

### 6.6 What holds the programs to `verifier_core`

1. **Differential, native.** `recursion::native` against `verifier::verify_block` per block — its
   leaves, at cuts into batches of every size up to `K`, and its closing, in the join above a
   whole block's leaf or across joins — on honest blocks and on every tamper twin of
   [circuits.md](circuits.md) §3: the same acceptance and the same refusal class, but §7's
   exceptions. The closing is held to `verify_block` of the record it reconstructs, the header with
   the positions its segments walked, and that record to the block's own by the digest
   `close_segments` answers ([proof.md](proof.md) §10.3); and a proof short of its two roots,
   decoded and in memory, is `Malformed` at B3, never a panic. A class compares by its kind, a
   `Constraint`'s layer and a `Lookup`'s channel included; the node's `NonzeroExit` names no status
   (`u32::MAX`, a class being a program constant).
2. **Differential, RX.** Each program's RX form, run by the emulator over the plan's advice,
   against the native back end, value for value: every stored lane and the journal; and refusal
   for refusal: the advice altered at one call, as a prover lying in it would alter it (a watched
   native run shows each call's lanes before the call runs them), the RX run refuses at the call
   the native run refuses at, or both accept with the same values. A node's execution over the
   plan's advice also passes `host::check`, every shard held to its circuit: a leaf's and a join's
   over proved leaves, closing their block, over one harness, the crate's own
   (`crates/recursion/src/node/run/rx`, `#[cfg(test)]`).
3. **GKR against the artifact.** For each `(f, h)`, `SHARD`'s final check of every transition,
   evaluated by the native back end at random values, equals `gkr_verify::summand`.
4. **Static.** §6.3's refusals, and `program::rx_check` at derivation ([rx.md](rx.md) §3.3).
5. **The ledger.** Tamper the frame list — a program moved, a count cut short or run long, a `dp`
   moved into another call's data, a `FLIP` dropped — and the node's execution has no witness or
   its journal is an honest run's. The twins, each at a phase call: a prefix of its program, a
   fragment past its op 0, its count run into the next program; its `dp` moved into an earlier
   call's data, onto `LEDGER_IN` or onto the frames, so that it would read a state the ledger does
   not hold; its storing op run alone, and `START` or `FINISH` run in its slot, so that a store
   would write what the prover chose; the call run again after its `FLIP`; its slot run empty or
   dropped; its `FLIP` run empty or dropped; and two calls swapped. Each has no witness, the RX run
   refused at that call or at the next ledger check (§3.3). Run twice before its `FLIP`, a call
   stores the same `Σ′` twice, and the run is the honest one.
6. **The generic opening.** `OPENINGS` to `ROOT_END` against `pcs_verify::verify` on random lists
   of supported kinds, up to `K` shards at small heights, accepting alike; and refusing where a
   group's kind is swapped, where a batch holds `K + 1` shards, and where a coordinate or an offset
   is moved. At the edges the data offsets meet, recursive and native alike, value for value:
   digit carries — runs that cross a multiple of 64 and of `64^2`, a carry running through `H`'s
   digits, an `x` at `64^k − 1` — the rank's steps, `w` either side of each; and batches of 255, 256
   and 257 root blocks, one slice short of full, one exactly full and a last slice of one block.
7. **The closing across nodes.** The native closing of a block's segments, merged through leaves
   and joins, against `verify_block` of the reconstructed record ([proof.md](proof.md) §10.3), on
   honest blocks of many batches and on tampered ones: a
   segment dropped, repeated or out of order, a `g` or a `w` that does not link, a position's
   family, window or commitment changed, a cursor's values not its seal's. Each input from its
   own record alone: a batch past the first run from its handoff, the cursor's values its only
   record of the batches before it, and the closing from the closing inputs once every position
   is discarded.

### 6.7 The op list

`recursion::ops` is the third back end: a program recorded as ops over BN254's `Fr` (order `r`),
one R1CS pattern each, for the circuit that verifies W ([proof.md](proof.md) §10.5). `Ops` runs
the builder under P2BN254 ([transcript.md](transcript.md) §6), the one suite W's proof is under. It
decides every reduction and range check; the list's reader maps each op to its constraints and
decides nothing. It holds a node's `R` itself in place of the ledger, reads a block only at a
constant index, saves a sponge as transcript.md §6.2's 16 lanes (each `Fr`'s four base-`p` digits
from hinted quotients, each held canonical) and restores a saved one as it was, computes a key's
digests and `fam` (`Builder::key_digest`, W13) natively from their constant lanes, takes a
conjugate as `(c0, −c1)`, one subtraction, not by squaring (`Builder::conj`, §6.1), records an op
over constants as the constants it defines — a check they pass as nothing, one they fail as
itself, which refuses every witness — and any op once.

**Wires.** Op `i` defines its wires, numbered on from those the ops before it define; an operand
names an earlier wire. Op 0 is `CONST 0`, wire 0. A value is two wires, `c0` and `c1`; a wire holds
an integer, its `F_p` element's representative, below a bound the back end tracks. `A` below is
`a`'s canonical integer; arithmetic is `Fr`'s.

| code | op | operands | wires | value or check |
| --- | --- | --- | --- | --- |
| 0 | `CONST` | — | 1 | `k`, the 32 bytes after the code, below `r` |
| 1 | `INPUT` | `j` | 1 | the data tape's lane `j` |
| 2 | `RECORD` | `j` | 1 | W's record lane `j` (§4.8) |
| 3, 4, 5 | `ADD`, `SUB`, `MUL` | `a b` | 1 | `a + b`, `a − b`, `a·b` |
| 6 | `DIV` | `a b` | 1 | hint: `⌊A/d⌋`, `d` the constant at `b`, `0 < d < 2^64` |
| 7 | `INV` | `a` | 1 | hint: `(A mod p)⁻¹ mod p`, 0 for 0 |
| 8 | `RANGE` | `a k` | 0 | `A < 2^k`, `k` a number |
| 9 | `EQUAL` | `a b` | 0 | `a = b` |
| 10 | `PERM` | `a b c` | 3 | Poseidon2-BN254's permutation of `(a, b, c)` |
| 11 | `HALVES` | `a` | 2 | `lo = A mod 2^127`, `hi = ⌊A/2^127⌋`; checks `lo, hi < 2^127` and `lo + 2^127·hi = A < r` as integers |
| 12 | `LIN` | `n`, then `n` terms `a k` | 1 | `Σ k·a`, each `k` a `u64` constant |

A hint is a value no constraint of its own holds: the ops after it hold it. `HALVES` alone both
computes and checks; without its `< r` its decomposition would not be unique.

**The file.** The 16 bytes `apogee-ops/v1` and three zero bytes; the op count, a `u32`; then each
op: its code byte, its operands, a `u32` each, and `CONST`'s 32 bytes, but a `LIN`: its term count,
a `u32`, then each term's wire, a `u32`, and constant, a `u64`; little-endian throughout.
`ops::decode` refuses an unknown code, a constant at or above `r`, an operand that names no earlier
wire, a `DIV` by anything but a nonzero constant below `2^64`, and bytes left over.

**The witness** is the data tape's and the record's lanes, a `u64` each; every other wire is its
op's value. `ops::eval(list, data, record)` gives every wire or the first op that refuses, a check
that fails or a lane the witness lacks: the reference the circuit's solver follows.

**W's statement check** (`ops::statement`) is `verify_block` at 256 up to its opening, run as a
node runs a child's block: `BATCH_BEGIN`, each position's `STATEMENT`, `SHARD`, `SHARD_END` and a
public window's `WORDS`, `BATCH_END(ctx0)`, `OPEN(0, NODE)` and `CLOSE(0, NODE)`, C5 being B5; the
opening's place, the batch at `END` once `s = b` and no walk is pending. A call's blobs are the
wires the call before left; its data, in call order, is the data tape, but the lanes of the key
the list is built for, which are constants — those that `OPEN` digests, `BATCH_BEGIN`'s identity
and key root `kt`, and each `SHARD`'s setup commitment digest `d_S` and the siblings of its key
path — and the window words `WORDS` reads, which are the record lanes' low and high 32 bits.
Closing's comparison of the identity and `kt` with `OPEN`'s (C2), and each `SHARD`'s of its path's
root with `kt`, are therefore checks over constants, recorded only where they fail (above). It
hands Akita-G W's record, the batch transcript and each shard's claims.

**W's opening** (`ops::akita`) is `pcs_verify::verify_g` on the statement's claims and the
prefix group's at `ρ*` and `s*`, its sponge going on from O3: Akita-R's fold programs, each fold's
groups at once, `σ_S` a `LIN` of the setup's constants; then the exact terminal, (159) and (160) in
`R_d` with `A_term` the setup's. A coordinate's member (`Shell::coordinate`) is hinted on the data
tape, bit by bit, and checked: `y = q·|C_0| + index` with `q < K_r`, the index from its positions',
twos' and signs' ranks, the dense coefficients held to them. The response's fields `z + Z` stand on
the tape for its Rice code, each below `2^w`, held by `‖z‖² ≤ S_max` taken in `Fr`, and are not
absorbed: `pcs_verify::verify_g` absorbs the response's lanes (R7) after the terminal's root
challenge, its last, and draws nothing after them, so no check reads the transcript past them. Its
data follows the statement's: the prefix group's two values, then each fold's messages, laid as a
node's, and its blocks' members' hints (`q` as two lanes, then the positions', twos', signs',
twos-mask and dense bits), then the terminal's messages, the response's fields and its members.

**The bounds** (what the reader may rely on and need not check). A product's operands' bounds sum
to at most 250 bits, as do a `LIN`'s terms' (a wire's and its constant's bits) and its count's
bits, and a sum stays below `2^253`, so no `ADD`, `SUB`, `MUL` or `LIN` wraps `r`, but in the
checks that are `Fr`'s own: a member's unranking and the response's norm (above).
`a − b` is `a + p·2^s − b`, `p·2^s` above `b`'s bound. `a` below `2^n` is reduced as `q = DIV(a,
p)`, `RANGE q (n − 63)`, `a − q·p` held below `2^64`; it is canonical once `RANGE (a + 59) 64`
holds (`2^64 − p = 59`); `a ≡ 0 (mod p)` is `EQUAL a 0` for a canonical `a`, else `EQUAL a q·p`,
`q` a held quotient. Both take `n ≤ 252`: `q·p` plus the remainder (none for `EQUAL`) then stays
below `2^253`, under `r`, so the equation checked in `Fr` holds as integers, which at 253 bits a
hinted `q` could break. An `F_p` value's wire is below `2^251`; `Ops` asserts `n ≤ 252` at each.
An assertion `a = b` (`Builder::assert_eq`) records `a − b ≡ 0` a coordinate, but nothing
for a coordinate whose sides are the same wire, or where one is the other's reduction (`Ops::red`),
`b = a − q·p` say: with `q` and `b` held as above, `a = q·p + b` holds as integers, so `b ≡ a`
already. An inverse is `m = INV(n)`, `RANGE m 64`, `n·m − 1 ≡ 0`. A data lane is held below `2^64`,
then canonical; a record lane below `2^56`. The sponge is P2BN254's duplex over wires: three
canonical lanes `x₀ + 2^64·x₁ + 2^128·x₂` an absorbed element, a squeezed element's `HALVES` a
challenge's `c0` and `c1`, reduced where they are used, but for a fold's `α`. These values, which
many products take, are reduced once, where they are made, rather than at each product: a fold's
`α`, before any product takes it, and at a packing level `α^stride`; the powers of `α` at which the
blocks' `c_λ(α)` and `σ_S`'s setup elements are evaluated, and at a packing level those of
`α^stride` for `c_λ(α^stride)`; the factors `eq(r₂, y)·eq(r₂, u)` of the witness weights at `r₂`,
`y` a run and `u` a digit in it, by which `σ_S` reads the `B` and `D` views ([pcs.md](pcs.md) §4.1);
and the exact terminal's weights `a_x = eq(ρ_pos, x)` of [pcs.md](pcs.md) §7.2's (160).

**The record.** `Ops::record` holds `Record::read`'s checks over W's 2,456 record lanes: each below
`2^56`; the 504 fixed bytes as 63 words of eight, a lane cut where a word starts, words 0–61 below
`p` — `fam`, the identity, `ρ*` as `(c0, c1)` pairs, `s*` — and word 62 `n_in + 2^32·n_out`,
`n_in ≤ 308`, `n_out ≤ 16,380`; and past each string of `n` bytes in `m` lanes, with `t = ⌈n/7⌉`
from hinted bits `e_i = [i < t]` held non-increasing and summing to `t`, every lane `i ≥ t` zero
and lane `t − 1` below `2^(8(n − 7t + 7))`. A payload's length word, zero word and lane count are
W's class's, constants of the circuit, which hashes the lanes' bytes, seven a lane, into `d`.

**The whole check** (`ops::akita::wrap`), the statement check then the opening in one list, is
what the circuit is built from. It calls `Ops::whole`, so `Ops::finish` keeps of the full list,
every op recorded, only what its checks need: op 0, the constant 0; every data and record lane;
every `RANGE` and `EQUAL` but a reduction's own; and every op whose wires a kept op reads. A
reduction's own checks — its quotient's `RANGE q (n − 63)` and its remainder's `RANGE (a − q·p) 64`
(`Ops::red`) and, where the remainder is made canonical, `RANGE (a − q·p + 59) 64`
(`Ops::canonical`) — are kept only where a kept op reads `q`: a kept op that reads the remainder
keeps `SUB(a, q·p)` and so `MUL(q, p)`, which reads `q`, so a reduction whose remainder or `q·p` is
kept keeps all its checks. A check also recorded for another reason is kept as any other. It drops
every other op: values no kept op reads, such as a seal that carries a blob to the next call and
is read only where that call holds it to the same wires or to its own reduction, which records
nothing (above), the list holding `R` itself; and the checks of reductions whose `q` no kept op
reads. An op dropped defines only values no kept op reads, and a check dropped, a reduction's or a
`HALVES`'s, holds for any values of the kept wires that pass the kept checks, once its own wires
take their honest values; every check kept is the full list's. So the list it keeps accepts exactly
the data and record the full list accepts, with every equality and every lane kept and the data
tape unchanged; its wires are numbered anew.

## 7. What a node does not check

- **The memory argument before the shards.** A node multiplies the roots each shard's proof
  outputs into its segment's products (§4.3) and reconciles them at `CLOSE` (C5), over the same
  roots `verify_block`'s B5 reads from the same proofs, so the two accept the same blocks
  ([proof.md](proof.md) §10.3); only the order differs. A block whose roots do not reconcile, which
  `verify_block` refuses at B5 before any shard, the node refuses at the first shard check that
  fails, or else at `CLOSE` as `MemoryArgument` (C5). A tamper twin, its statement rebuilt from the
  tampered witness, reaches C5 as `MemoryArgument` unless a shard check refuses it first, where
  `verify_block` names B5.
- **The cut.** A leaf accepts any batch of 1 to `K` shards, where `verify_block` refuses any cut
  but the runs of `K` (B3, [proof.md](proof.md) §5.1); both are sound.
- **A batch of more than `K` shards, or with a shard of an unsupported pair**: no program of the
  class verifies it, and the plan refuses it as `Refusal::Unsupported` (§5.1), where `verify_block`
  refuses the first at B3 and may accept the second. It is a refusal of the class, not of the
  batch, so §6.6's first check runs on supported batches.
- **A setup claim.** A node holds no setup prefix; it merges every claim (§4.5), and the final
  verifier checks the last one ([proof.md](proof.md) §10.4).
- **Its own identity.** Whoever accepts its proof compares it with an admitted one (§1.4).
