# Recursion: the node program and the verifier compiler

A **node** is a guest whose execution verifies other proofs: base blocks, or a part of one, and
the proofs of lower nodes. It is an ordinary program, proved by the VM under the recursion profile
(§2), and its block is verified by `verify_block` like any other ([proof.md](proof.md) §6). Its
RV64 code only calls `RX_RUN` ([rx.md](rx.md)); the verification is RX programs, which a
**verifier compiler** writes from one description of the verifier, run natively or emitted as RX
(§6). This page is the node: what it proves (§1), its image (§2), how its calls keep state (§3)
and what they check (§4, §5), the batch shapes a class's programs are compiled for (§5.1), and the
compiler (§6). Segments and closing, the records nodes pass between them, are [proof.md](proof.md)
§10; classes, their menus of batch shapes, joins and the scheduler are
[orchestration.md](orchestration.md). The node's numbers are `constants::recursion` and tags 36 to
41 ([transcript.md](transcript.md) §4), and its formats and digests `verifier_core::node`; of
`crates/recursion` (§6), the builder, its back ends, the programs and the node's run, segments,
children, closings and the batch shapes' padding (§5.1) among them, are built, and so are the
classes and their menus (`recursion::class`), a class's table (§6.4), its image (§2), the plan
(§6.5) and a node's proof over it (`recursion::prove`, [orchestration.md](orchestration.md) §2.1).

A node of layer `ℓ` verifies only proofs of lower layers, its own proof is made at `ℓ`
([proof.md](proof.md) §2), and the pathway that ends at a top node is post-quantum: its final
verifier is [proof.md](proof.md) §10.4, and it assumes Module-SIS and a hash alone, though no
proof covers a quantum prover ([proof.md](proof.md) §11.3). The Groth16 pathway (a wrap at layer
256, `SETUP_EVAL`, a BN254 suite) is not specified here.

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

A node's journal is 572 bytes, `verifier_core::NodeJournal`, fixed whatever it verified:

```text
layer      u32               ℓ, as in its public input
fam        Fp[8]             the admitted digest of its public input
setup      ρ Fp2[22], s Fp2  the node's setup claim, S̃(ρ) = s (pcs.md §7.3)
nblocks    u32               the block claims' count
nsegs      u32               the open segments' count
blocks     Fp[8]             the block claims' chain
segs       Fp[8]             the open segments' chain
```

Behind the length word, `(572, layer)` and `(nblocks, nsegs)` are lanes and every other field's
lanes lie on lane boundaries, so `FINISH` stores the window's first 72 lanes, each canonical.

The lists travel beside the proof, never in it:

```text
claims     list<(identity Fp[8], io Fp[8])>    nblocks of them, in item order
segments   list<Segment>                        nsegs of them, in item order (proof.md §10.2)
```

`blocks` is `b_n` of `b_0 = 0`, `b_{j+1} = digest(BLOCK_CLAIM: [b_j, identity, io])`, and `segs`
is `g_n` of `g_0 = 0`, `g_{j+1} = digest(SEGMENT: [g_j, the segment's lanes])`, each a fresh
sponge and one message ([transcript.md](transcript.md) §3). A reader holds a list to its chain and
its count; two lists with one chain are a collision of the 512-bit digest.

### 1.3 What the journal claims

A node's proof, verified at its layer, with its setup claim and its own opening's claims true,
establishes:

1. every claim `(identity, io)` in `claims`: the program of that identity, on the public input and
   journal whose `io_digest` is `io`, exited 0 — by a base block verified in this node or in a node
   below it;
2. every segment in `segments`: the shards `[a, b)` of the block it names verified, under its
   `glob`, as [proof.md](proof.md) §10.2 states;
3. nothing more: no list is complete before closing ([proof.md](proof.md) §10.3), and the setup
   claim stands for every opening below, which is why it must be checked (§1.4).

### 1.4 Layers and admission

| item | its layer | its identity |
| --- | --- | --- |
| a base block, or one of its batches | 0 | recomputed (§4.2) and **not** in the admitted list: no recursion program is accepted at layer 0 |
| a node proof | the `layer` of its public input, below `ℓ` | recomputed and **in** the admitted list; its public input's `fam` is the node's own |

A node takes over a child's claims and segments only after verifying the child's block at the
child's layer and its journal's `fam` and `layer`. By induction over the tree every claim a top
node lists rests on base blocks verified at layer 0 and on nodes of admitted identities, and every
opening below it has merged its setup claim into the top journal's (§4.5): the final verifier
checks that one claim and the top proof's own ([proof.md](proof.md) §10.4).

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

A node's `VmConfig` ([program.md](program.md) §7) is the **R-profile** at a class's heights
([orchestration.md](orchestration.md) §1):

```text
ADD_SUB_LUI_AUIPC    2^16, its compact form (add-sub.md)        the driver
INIT_TEARDOWN, ZERO_WINDOWS, ADVICE_WINDOWS at the window height; PUBLIC_INPUT, PUBLIC_OUTPUT at 2^12
RX_IO, RX_ARITH, RX_CHAL, RX_ROUNDS                              the class's heights, RX_CHAL ≤ 2^20
```

No other family: the image holds no instruction of one and declares only `RX_RUN`. The node runs
no stack and no heap and touches no zero window, and its shard counts are its class's: one
statement shape a class ([orchestration.md](orchestration.md) §1.1).

### 2.2 Layout and driver

The image is not compiled from a guest crate: `recursion::image(table)`, of a class's table
(§6.4), emits the ELF bytes, which `loader::load_elf` reads as any image ([program.md](program.md)
§1), so the identity is a function of the compiler's output alone. With `K` the class's slot count:

```text
.text     at RAM_ORIGIN       the driver, 2K + 5 instructions
.data     FRAMES              on the page after .text: K frames of 4 words (rx.md §4.1), contiguous;
                              slot 0's and slot K − 1's words set (§2.3), every other word 0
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
         addi a0, a0, 16;       ecall                              slots 1 … K − 1, K − 1 times
         addi a7, x0, 93;       addi a0, x0, 0;   ecall            exit 0
```

`a0` and `a7` survive each call ([precompiles.md](precompiles.md) §1), so a slot costs two
instructions, two `ADD_SUB_LUI_AUIPC` rows and its frame row. There is no `crt0`.

### 2.3 Slots

| slot | frame | program |
| --- | --- | --- |
| 0 | in the image: `START`, its count, `DATA = ADVICE_ORIGIN + 4` | copies the frame list, opens the ledger (§4.6) |
| 1 … K − 2 | written by `START` from the advice | the prover's: any program, any count, any data pointer; an unused one has `COUNT = 0` and runs nothing |
| K − 1 | in the image: `FINISH`, its count, `DATA = ADVICE_ORIGIN + 4 + 16(K − 2)`, right after the frame list | writes the journal (§4.6) |

`START` writes the frames of slots 1 to `K − 2` and no other; no other program writes a frame.

### 2.4 Advice

```text
word 0              the payload's byte length, which the executor writes (public-values.md §3, §6)
frame list          the payload's first (K − 2) × 16 bytes, from ADVICE_ORIGIN + 4: each prover
                    slot's PROG, COUNT, DATA, 0; START's data
FINISH's data       R, the node blob and the running claim, at the pointer slot K − 1's frame fixes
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
| L3 | **Absolute stores only.** No op stores at a `dp`-relative address. A phase program stores one op, `Σ′ = seal(LEDGER, R′)` at `LEDGER_OUT`; `FLIP` copies `LEDGER_OUT` to `LEDGER_IN`; `START` stores the frames of slots 1 to `K − 2` and `Σ_0` at `LEDGER_IN`; `FINISH` stores the journal window |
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
   prefix of `FINISH` part of the journal, which the full `FINISH` of slot `K − 1` overwrites.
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
| `node` | 8 | `seal(NODE, N)`: `layer`, `fam`, `items`, `claim` (`seal(CLAIM, ρ, s)` of the running setup claim, 0 before the first), `nblocks`, `blocks`, `nsegs`, `segs`: 36 lanes |
| `ctx0`, `ctx1` | 8 + 8 | `seal(CONTEXT, C)` of an open block context (§4.1), 0 when none |
| `batch` | 8 | `seal(BATCH, B)` of the batch in progress (§4.3), or, while `OPEN` runs, `seal(CONTEXT, S)` of its walk blob (§4.2); 0 when neither |

| kind | sealed |
| --- | --- |
| 1 `LEDGER` | `R` |
| 2 `NODE` | the node blob `N` |
| 3 `CONTEXT` | a block context |
| 4 `BATCH` | the batch blob |
| 5 `CLAIM` | a setup claim `(ρ, s)`, 46 lanes |
| 6 `LINK` | a claim chain's link (§4.3) |
| 7 `KEY` | a key table's link (§4.2) |
| 8 `LIST` | a list walk's link (§3.5) |

A commitment's digest, `d_M`, `d_W` or `d_S`, is [proof.md](proof.md) §10.1's, not a seal.

### 3.5 Lists

A list one step makes and a later one reads is sealed as a **chain**: `χ_0 = 0`,
`χ_{i+1} = seal(k, χ_i ++ e_i)`. The producer extends its chain as it makes each entry; the
consumer reads the entries from the advice, in order, and extends a chain of its own; a step that
asserts the two equal has read exactly the producer's entries, in its order. The node's lists:

| list | producer | consumer | equal at |
| --- | --- | --- | --- |
| a batch's claims, one link a shard | `SHARD` (§4.3) | `GROUP` at a marked position (§4.3) | `ROOT_END` |
| a block's key table, one entry a family but `INIT_TEARDOWN` and `ZERO_WINDOWS` | `IDENTITY` (§4.2) | `FAMILY` (§4.2) | `STATEMENT_END` |
| a block's statement header: each family's `(f, h, count)`, then the windows | `HEADER`, `WINDOW` | `IDENTITY`, `POSITION` | `STATEMENT_END` |
| a block's circuit digests, one a family | `IDENTITY` | `ADMIT` | `ADMIT` |
| a child's claims, segments | the child's journal chains | `TAKE` (§4.4) | `TAKE` |

A message whose length the statement varies — a string, a count of families, of shards, of
windows — is absorbed by a walk of calls, each a fixed program, its sponge state carried in a
blob (§3.4): [rx.md](rx.md) §2.3's lane-at-a-time mode. A program's ops fix where its duplex
permutes, so a carried sponge is resumed at a fixed position: the blob holds the sponge's 16 lanes
and its `absorbed` count, and a walk program takes that count as a parameter and asserts it. Every
commitment and circuit digest message is `2 mod 8` lanes, so a walk's positions cycle, and the
plan picks each call's variant. A digest needs no position: it permutes the state as it lies
([transcript.md](transcript.md) §2), so a program that only takes one reads the count nowhere.

### 3.6 What it costs

A phase call loads `Σ`, seals `R` twice (33 lanes, about 5 permutations each), reads and re-seals
the blobs it touches, stores `Σ′` (one op) and is followed by a `FLIP` (a frame row and two ops).
At the class's estimates ([orchestration.md](orchestration.md) §1) that is 20 to 40 permutations
a call over 100 to 2,000 calls: 5 to 12% of a node's permutations. It is the price of a frame list
nothing rests on; a node whose frames were fixed would verify one shape.

## 4. Steps

Each step is a fixed sequence of phase programs, some repeated per family, per position or per
group; their names, parameters and counts are §5's.

### 4.1 Block contexts

A **block context** `C` holds one block whose shards are being accounted for: a base block or a
child node's block. Two may be open, `ctx0` and `ctx1` (§3.4): `ctx0` for a block verified whole
here — a base block or a child — and `ctx1` for a base block this node closes from segments its
children carry ([proof.md](proof.md) §10.3).

```text
kind       BASE or NODE           layer      0, or the child's
identity   Fp[8]                  io         Fp[8], io_digest(input, output)
glob       Fp2[6]                 n          the statement's shard count
h_star     Fp[8]                  the statement's chain h_n (proof.md §10.1)
next       u32, Fp[8]             the cursor: the next position and the chain there; (0, h_0) at open
products   Fp2, Fp2               P_read, P_write over the segments taken; 1, 1 at open
factors    Fp2, Fp2               boundary_factors(challenges, entry_pc, boundary) (proof.md §6, 10b)
d_in, d_out                       the strings' digests (proof.md §10.2); seen_in, seen_out
child      Fp[8]                  0; a NODE context's journal is read at TAKE, held to d_out (§4.4)
```

### 4.2 `OPEN`: a statement

`OPEN(k, kind)` opens `ctx_k` from a statement and its key in the advice, as `derive_global_phase`
does ([proof.md](proof.md) §6, steps 0–3, G1–G9) and with the identity recomputed:

1. `HEADER`, a program for each count `m` of config families: `exit_status = 0` (step 0); the
   config, its families ascending; one count per family; the window families found at an index
   the advice gives, at their heights (`window_height`), their counts and the advice windows' fit (step 2,
   `check_memory_windows`); `input` and `output` at most 16,380 bytes; the counts' total `n`,
   below `2^32`, and the statement's rows, `Σ count·h`, at most `2^32` ([proof.md](proof.md)
   §1.1), each `h` the one `IDENTITY(f, h)` takes from the header chain (item 3). It absorbs
   identity messages 1–3 and G1–G3 with G4's frame, and starts the header chain with each
   family's `(f, h, count)`. For `NODE`, only into `ctx0`: the child's layer from
   the advice, absorbed at G1 where a base block has 0, and the strings' lengths a `NodeInput`'s
   and a `NodeJournal`'s, 1,032 and 572 bytes; `STRING` parses the input (item 4).
2. `WINDOW`, the window walk: absorbs the window ids into G4, each strictly above the last and in
   `[1, 2^29/h − 1]`, exactly `count(ZERO_WINDOWS)` of them, extending the header chain.
3. `IDENTITY(f, h)`, one call a family in config order: consumes the family's header entry;
   absorbs its setup commitment into the identity sponge (message 4) and takes its digest `d_S`
   ([proof.md](proof.md) §10.1); keeps `d_S` in `ctx_k` for `INIT_TEARDOWN` and `ZERO_WINDOWS` and
   extends the key table chain with `(f, h, v, ℓ_M, d_S, count_f)` for every other family, `v = log h`
   and `ℓ_M` the lanes of the family's memory commitments, constants of the program, the two lists
   statement order reads; and extends the circuit chain with the family's circuit digest, a
   constant of the program. `ADMIT`, again one a count `m`, absorbs the circuit digests from the
   advice, held to that chain (message 5), takes `identity = digest()` ([program.md](program.md) §8), reads the
   admitted list, holds it to `fam`, and asserts `identity` outside it (`BASE`, each slot by a lane
   the advice names, an `INV`) or at an index the advice gives, below `count` (`NODE`).
4. `STRING`, the strings' walk: `input` and `output` absorbed into `io` and into their digests
   `d_in`, `d_out` ([proof.md](proof.md) §10.2), 7-byte lanes from the advice that closing's C4
   holds to the shards' strings. A `NODE`'s input is one call, `STRING(input, NODE)`, over the
   child's public input as its 258 words from the advice: packed into its lanes as `WORDS` packs a
   window's (§4.3), each word below `2^32`; its first word the header's layer, from 1 to `ℓ − 1`;
   and the `ADMITTED` digest of its count and identities, an identity's lane a pair of words, the
   node blob's `fam`. So the child admits the node's list at a lower layer (§1.4). Its output, the
   child's journal, is a string like any, which `TAKE` reads again (§4.4). A string is read in
   bulk pieces, which keep its sponges' positions, then a last piece below 8 lanes: the input's
   of `8·2^j` lanes up to 256, as `WORDS` reads a window (§4.3), and the output's, whose programs
   are at eight positions (§6.4), of 64 and 8 lanes alone. The output's last piece leaves `io`'s
   and `d_out`'s sponges where they end.
5. `GLOBAL`: `io` and `d_out`, those two sponges' digests; G5 and G6, the global sponge `HEADER`
   began and `WINDOW` continued (step 1; B1 and B2's statement part).
6. `FAMILY`, then `COMMITMENT` and `POSITION` for each of its shards, the statement walk in
   statement order ([proof.md](proof.md) §1.2): a `FAMILY` call reads the next key table entry,
   or the kept one of `INIT_TEARDOWN` or `ZERO_WINDOWS`, which must follow the last in statement
   order with the last family's count used up; a `COMMITMENT` call absorbs the next statement
   shard's memory commitment (G6a, step 3) and takes its digest `d_M`; the `POSITION` call after it
   holds that commitment to its family's `M` shape, takes one statement shard of the current
   family, its index the next, and extends `h_star` with its record ([proof.md](proof.md) §10.1):
   `d_M`, `d_S` of the entry, the roots of `memory_roots`, the window of `shard_window`, a
   `ZERO_WINDOWS` one consumed from the header chain. A family the key table holds reads its
   entry with one program, `FAMILY`, which takes the entry's `f` as its family and `f + 3` as its
   rank; `INIT_TEARDOWN` and `ZERO_WINDOWS` read theirs with `FAMILY(f)`. A **window family**'s
   shard (`INIT_TEARDOWN`, `ZERO_WINDOWS`, `PUBLIC_INPUT`, `PUBLIC_OUTPUT`, `ADVICE_WINDOWS`), whose
   window its family fixes, is taken by `POSITION(f, h)`, which holds `M`'s shape, `f` and `h` by
   its constants; any other family's by one program, `POSITION`, which holds `M`'s shape by the
   entry's `ℓ_M`, takes its record's family and `v` from the entry, its window 0, and refuses a
   window family.
7. `BOUNDARY`: G7, the boundary, then G8 and G9, whose challenges and digest are `glob`.
   `STATEMENT_END`: the walk covered `n` positions and every family, the chains equal; step 10b's
   range and `v_10 = 0` checks on the boundary `BOUNDARY` absorbed, and `factors`.

**The opening form.** While `OPEN(k)` runs, `R.batch` seals its **walk blob** `S`
(`recursion::programs::open::walk`, 51 lanes): a stage, which orders the walks; the seal of the
**work blob** `W` (`open::lanes`, 122 lanes: the counters, the chains and the fields already
known), whose lanes ride beside `S`; a hand-off, 8 lanes; and two slots for the three sponges
carried between calls, each its position then its 16 lanes. Slot `A` carries the identity's
sponge, then the input's and `io`'s; slot `G` the global sponge `G`, but `d_out`'s, `C`, while
the strings run, from `ADMIT` to `GLOBAL`. Then `G` is **parked** in `W`, its position and lanes
over the window walk's last id, `io` and `d_out`, which nothing reads then: `ADMIT` moves it there
as it begins `C`, and `GLOBAL` takes it back before it writes `io` and `d_out` over it. `ctx_k`
stays closed until `STATEMENT_END(k)` seals §4.1's context into it, the cursor at `(0, h_0)` and
the products 1, and clears `R.batch`. So the walk names no context: each of its programs asserts
the phase `OPEN_0` or `OPEN_1`, and only `HEADER(k)`, which enters `OPEN_k`, and
`STATEMENT_END(k)`, which holds it, are a context's.

A program that absorbs where the statement moves a sponge reads and writes `S` alone (§6.4): the
input's bulk pieces, the output's pieces, `COMMITMENT` and `BOUNDARY`. Every other is a **body**:
it reads `W` as well and reseals it into `S`. Each hand-off between the two is sealed in `S`:
`COMMITMENT` leaves `d_M` in the hand-off, its stage naming the commitment's lanes, which
`POSITION` holds to its family's `M` shape; `BOUNDARY` leaves the seal of the boundary and
`glob`, whose lanes ride beside `S` into `STATEMENT_END`; the output's last piece leaves `A` and
`C` where they end, and `GLOBAL` digests them.

### 4.3 `BATCH`: an opening batch

`BATCH(sink)` verifies one opening batch `[a, b)` of a base block or of a child's block, as
`verify_shard_local` on each of its shards then `verify_opening_batch` ([proof.md](proof.md) §6, B6),
and makes a segment of it ([proof.md](proof.md) §10.2):

1. `BATCH_BEGIN`: from the advice, the block's `identity`, `glob`, `a`, `b` with
   `0 < b − a ≤ MAX_BATCH_SHARDS`, the chain's start `h_a`; the batch transcript's O1. Nothing it
   reads is held here: `BATCH_END` holds the segment to its sink.
2. `SHARD(f, h)`, one call a position `s` from `a`, in order: the program of its family and
   height, which fixes the circuit, the shapes and S1's family. Steps 4–8 over the shard proof in
   the advice: step 4's window, step 5's digest against `glob`'s, S1–S3, the GKR pass (O1, L1–L4
   per transition), the layer-0 point `u` and values; S5's digest; step 9 per channel; the roots,
   which are the outputs. Then the
   shard's record ([proof.md](proof.md) §10.1), its index from the advice, its window as `POSITION`
   computes it (a `ZERO_WINDOWS` id from the advice), `d_M` and `d_S` from the advice, extending
   the chain from `h_s`; the roots into the products; and the claim chain's link
   `seal(LINK, [s, κ, d_M, d_W, d_S, u, values])`, `κ` the kind of `(f, h)` (§5.1), four lanes and
   a constant of the program, and `d_W` the witness commitment's digest. Step 10a is
   the record's: it carries the proof's roots, and closing holds the chain to `h_star` (C3), so
   the index, the window, `d_M` and `d_S` are held there too. A circuit naming a challenge slot no
   shard draws is refused at its GKR pass as `Malformed`, as `verify` refuses it.

   `SHARD` leaves its digest to `SHARD_END(at)`, the next call, which absorbs it as the batch's O2
   at the batch sponge's position `at` (§3.5): O1 is 6 lanes and each O2 10, so the positions
   cycle through 6, 8, 2 and 4, four variants of one small program, where `SHARD` is one program a
   `(f, h)` (§6.4). Between the two the batch blob is in the stage `SHARD_END`, its pending state
   the digest and the seal of the public window's walk to come, 0 when none: `SHARD_END` absorbs
   the one and leaves the other pending, so a public window's `WORDS` follow its `SHARD_END`.

   **A public window** leaves step 10c to a walk, the string's length varying: its `SHARD` keeps its
   value column's claim `(u, v)` (`M[2]` for `PUBLIC_INPUT`, `M[1]` for `PUBLIC_OUTPUT`) in a
   pending blob, begins the string's digest with the advice's `len`, and sets the sum to
   `len·eq(u, 0)`. `WORDS(string, n, last)` then reads the window's words for `n` 7-byte lanes in
   order, `n = 8·2^j` up to 256 while more remain and the last piece below 8: it holds each word
   below `2^32`, packs them into the lanes `append_bytes` absorbs (7 words a 4 lanes), absorbs them,
   and adds `w_i·eq(u, i)`, the weight `E_hi[i >> 6]·E_lo[i & 63]` read from the two 64-entry `eq`
   tables of `u`'s low and high six coordinates. A last piece holds the bytes past its last lane 0;
   it takes the digest, asserts the sum `v` (step 10c, `MemoryArgument`) and records the digest as
   the batch's `input` or `output`. Words past the string add nothing, being 0, and the digest
   binds the words to the string closing holds to `d_in` or `d_out` (C4): a cheating prover's
   words are chosen after `u` but not after the statement.

   While the shards run, `batch` seals the batch blob's **shard form**
   (`recursion::programs::shard::Batch`): a stage, `a`, `b`, `s`, `identity`, `glob`, the chain's
   start `h_a` and the chain `h_s`, the products, the claim chain, the strings' digests seen, the
   pending blob's seal (0 when no walk runs) and the batch sponge, its position then its 16 lanes.
   `ROOT` starts at `s = b`, in the stage `SHARDS`, with no walk pending.
3. `ROOT(𝔰)`, `PROFILE(𝔰)`, `GROUP(𝔰, g)`, `ROOT_END(𝔰)`, `FOLD(level)`, `TERMINAL` and the
   response's walk: step 11 over the batch's
   `Opening` under its batch shape `𝔰` (§5.1), as [pcs.md](pcs.md) §7 verifies it. `ROOT(𝔰)`
   absorbs O2a ([proof.md](proof.md) §5.2), `𝔰`'s length and kinds constants of the program and the
   mask's lanes from the advice, then runs the root fold's messages to the fused and setup
   sumchecks' ends. `PROFILE(𝔰)` computes, once a root, the `B` view's run profile at the root's
   `ρ` and `r₂` ([pcs.md](pcs.md) §4.1, §4.2), which every `GROUP` reads (§6.4). One
   `GROUP(𝔰, g)` call a position of `𝔰`, in order, takes its mask bit `m_g`
   from the advice, boolean; draws its blocks' challenges from the fold's root and nonce at the
   coordinates §5.1 fixes; and adds its terms to `m_local(r₂)` and `ω̃(ρ)` ([pcs.md](pcs.md) §4.2).
   At a marked position it reads its shard's commitments' payloads, point and values from the
   advice, digests the payloads and extends the consumer claim chain with the shard's link, `s`
   the next shard and `κ` the kind `𝔰` has at `g`; at a padding position it holds all three to
   zero, the padding shard's ([proof.md](proof.md) §5.3), and extends nothing. `ROOT_END(𝔰)` makes
   the fold's last checks; one `FOLD` a level of the tail, a fixed program of the successor's class
   (R10); `TERMINAL`, then the walk of its response, `RESPONSE(w, n)` and `RESPONSE_END(w, r)`
   (§6.4), which ends with the terminal's and [pcs.md](pcs.md) §7.3's merge's last checks: the
   merge of the proof's claims to one, which `MERGE` (§4.5) takes into the node's.

   The batch blob keeps its fields; its stage orders the programs, `s` counts within a stage, and
   the pending seal holds the state a stage carries between calls, whose lanes ride beside the blob
   (`recursion::node::batch`). A larger blob a stage writes once and reads unchanged, the `B`
   profile or the deferred checks (§6.4), rides beside it too, under a seal the state holds:

   | stage | programs | `s` | the pending state |
   | --- | --- | --- | --- |
   | 6 `SHARD_END`, from `SHARD` | `SHARD_END(at)`, back to 1 `SHARDS` | the next shard | the shard's digest; the seal of the walk to come, 0 for none |
   | 7 `PROFILE`, from `ROOT` | `PROFILE(𝔰)` | `a` | as in `GROUPS`, the profile's seal not yet among it |
   | 2 `GROUPS`, from `PROFILE` | `GROUP(𝔰, g)` for `g < G` in order, then `ROOT_END(𝔰)` | the next shard: `a` plus the marked positions before `g` | the shape; `g`; the mask's lanes `ROOT` absorbed, and the bits taken, packed alike; the root fold's state; the consumer claim chain; the seal of the `B` profile, beside it |
   | 3 `FOLDS`, from `ROOT_END` | `FOLD(h)`, then `TERMINAL` | `h` | the class; the last fold's claim and its successor, the chain of its payloads or, from the final fold, the transcript's states around them (§6.4 item 6); the folds' setup claims |
   | 8 `RESPONSE`, from `TERMINAL` | `RESPONSE(w, n)` while the bulk of the lanes remains, then `RESPONSE_END(w, r)` | — | the walk, sealed with `w`: the next chunk, the transcript's state as it absorbs the lanes, `α_T`, `Z`, three points and their sums over the fields, `‖z‖²` so far; the seal of the deferred checks, beside it |
   | 4 `MERGE`, from `RESPONSE_END` | `MERGE` | — | the opening's claim `(ρ*, s*)` |
   | 5 `END`, from `MERGE` | `BATCH_END` | — | none |

   A batch is grouped by shard, a group a position of its shape, so the groups' count is `G` and
   `GROUP(𝔰, g)` takes the shard at `s` where `g` is marked and a padding shard where it is not.
   The **shape**, the digest of `𝔰` (one `LIST` link over the grouping, `G` and each position's
   kind), and the **class**, the root's, of which the tail and the terminal are functions (R10),
   are no lanes of the advice: each program seals the state with its own as constants, so a program
   of another shape or class cannot read a state another sealed. The mask is data, held to O2a:
   `ROOT_END(𝔰)` asserts that every position ran, that the bits taken are the lanes `ROOT` absorbed
   and that `s = b`, so the mask marks `b − a` positions; and it holds the consumer chain to the
   producer's, which holds the shards `a … b − 1`, in order, to the marked positions, kind by kind
   (§5.1): each link carries the shard's kind, point, values and commitment digests. The batch
   transcript ends at `TERMINAL`.
4. `BATCH_END`: the segment, then its **sink**, the advice's choice, held by the sink's checks:
   into `ctx0` or `ctx1` ([proof.md](proof.md) §10.3's per-segment checks — C2 the context's
   `identity` and `glob`, C3 its cursor at `(a, h_a)`, moved to `(b, h_b)`, C4 each string carried
   at most once and its digest, C5 the products multiplied in), or appended to the node's `segs`
   as its 60 lanes ([proof.md](proof.md) §10.2), `nsegs` and `items` counting it.

A child's block is one batch under its class's shape, every position marked
([orchestration.md](orchestration.md) §1.1): its `BATCH` sinks into `ctx0`, opened for it as `NODE`.

### 4.4 `CLOSE` and the takeover

`CLOSE(k, kind)` closes `ctx_k` of its kind ([proof.md](proof.md) §10.3): the cursor at
`(n, h_star)`; both public strings seen; `reconciles(P_read, P_write, factors)` (step 10b). Then:

- `BASE`: `(identity, io)` is appended to `blocks`.
- `NODE`, `CLOSE(0, NODE)`: the **takeover**. `ctx0` becomes the **takeover form**
  (`recursion::node::take::Take`, 45 lanes): a stage, the child's layer and `d_out`, the journal's
  claim seal, counts and chains once `TAKE` has read them, and the running walk's count and
  consumer chain; the phase becomes `TAKE`. `TAKE` reads the child's journal from the advice as its
  143 words, packs them as `STRING(input, NODE)` packs the input and holds their digest to the
  child's `d_out`; its `fam` the node's and its `layer` the context's. `MERGE` takes its setup claim,
  held to the form's seal of it. `TAKE_CLAIMS(n, last)` walks its claims list, appending each to the
  node's `blocks`; `TAKE_SEGMENTS(n, sink, last)` walks its segments, each sunk as `BATCH_END` sinks
  one, into `ctx1` with the per-segment checks or appended to the node's `segs`. Each walk extends
  a consumer chain of the child's links (§1.2), and its last call holds the chain and its count to
  the journal's (`blocks` and `nblocks`, `segs` and `nsegs`); the last `TAKE_SEGMENTS` clears `ctx0`
  and returns to `IDLE`. Walks run in calls of 32, 16, 8, 4, 2 or 1 entries, largest first, then
  one empty last call that holds the chain and the count, an empty walk that call alone, so a
  table holds seven `TAKE_CLAIMS` programs and a sink's six `TAKE_SEGMENTS` (§6.4); a call's sink
  is its program's, so the plan cuts a walk where the sink changes, and the last call's is `segs`.

`items` counts each `CLOSE` and each `BATCH` sunk into `segs`. A `NODE` context is `ctx0`'s and a
`BASE` block closed from segments `ctx1`'s, so `OPEN(1, NODE)` and `CLOSE(1, NODE)` do not exist.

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
  `dp` into slots 1 to `K − 2`; stores `Σ_0 = seal(LEDGER, R_0)`, `R_0` the `IDLE` phase, the node
  blob `(layer, fam, 0, 0, 0, 0, 0, 0)` and no context or batch.
- `FINISH`, slot `K − 1`: the ledger check; the phase `IDLE`, no context or batch open; `items`
  nonzero; the running claim from the advice held to `claim`; stores the journal (§1.2) and its
  length word in the public output window.
- `FLIP`: loads `LEDGER_OUT`, stores it at `LEDGER_IN`. The plan runs one after every phase call.

### 4.7 Phases

| phase | `R.phase` | entered by | the next phase programs |
| --- | --- | --- | --- |
| `IDLE` | 0 | `START`, `STATEMENT_END`, `BATCH_END`, `CLOSE` of a `BASE`, the last `TAKE_SEGMENTS` | `HEADER`, `BATCH_BEGIN`, `CLOSE`, `FINISH` |
| `OPEN_k` | `1 + k` | `HEADER` | `WINDOW`, `IDENTITY`, `ADMIT`, `STRING`, `GLOBAL`, `FAMILY`, `COMMITMENT`, `POSITION`, `BOUNDARY`, `STATEMENT_END`, in §4.2's order, by a stage in the walk blob `R.batch` seals and counters in the work blob |
| `BATCH` | 3 | `BATCH_BEGIN` | `SHARD` while `s < b`, each followed by `SHARD_END` and a public window's then by its `WORDS`; `ROOT` at `s = b`; then `PROFILE`, `GROUP`, one a position of the batch's shape, `ROOT_END`, `FOLD`, `TERMINAL`, `RESPONSE` and `RESPONSE_END`, `MERGE`, `BATCH_END` by stages and counters in the batch blob |
| `TAKE` | 4 | `CLOSE` of a `NODE` | `TAKE`, `MERGE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS` |

`STATEMENT_END` returns to `IDLE` with `ctx_k` open. `HEADER(k)` needs `ctx_k` closed and
`R.batch` 0, `BATCH_BEGIN` no batch open, `CLOSE(k)` `ctx_k` open, `FINISH` nothing open. Each program asserts its phase and
its blob's counters, so between `START` and `FINISH` the whole programs run only in the orders this
table and §4.2–§4.5 allow. The numbers are `constants::recursion::phase`, as the seal kinds of §3.4
are `constants::recursion::seal`.

## 5. Programs

| program | parameters | calls | native counterpart |
| --- | --- | --- | --- |
| `START`, `FINISH`, `FLIP` | — | 1, 1, one a phase call | — |
| `HEADER` | `k`, `kind`, the family count | 1 a block | steps 0, 2; identity messages 1–3; G1–G3 |
| `WINDOW` | ids a call, position | 1 a piece of the window list | step 2's window rules; G4 |
| `IDENTITY` | `(f, h)`, position | 1 a config family | `identity_digest`, message 4 |
| `ADMIT` | `kind`, the family count, position | 1 | message 5; §1.4 |
| `STRING` | string, lanes a call, positions, last; `(input, NODE)` | 1 a piece of a string; 1 | `io_digest`, `string_digest`; §1.1 |
| `GLOBAL` | position | 1 | `io`, `d_out`; G5, G6 |
| `FAMILY`, `COMMITMENT`, `POSITION` | `f` for `INIT_TEARDOWN` and `ZERO_WINDOWS`, else none; lanes, position; `(f, h)` for a window family, else none | 1 a family; 1, 1 a shard | step 3, G6a; [proof.md](proof.md) §10.1 |
| `BOUNDARY`, `STATEMENT_END` | position; `k` | 1, 1 | G7–G9; 10b's ranges; `factors` |
| `BATCH_BEGIN`, `BATCH_END` | —; sink | 1, 1 a batch | O1; [proof.md](proof.md) §10.2 |
| `SHARD`, `SHARD_END` | `(f, h)`; position | 1, 1 a shard | steps 4–10a; S1–S5; O2 |
| `WORDS` | string, lanes a call, last | 1 a piece of a public window | 10c; `string_digest` |
| `ROOT`, `PROFILE`, `ROOT_END` | the batch shape `𝔰` (§5.1); `ROOT` also the position | 1, 1, 1 a batch | O2a; [pcs.md](pcs.md) §7.2's root fold; `B`'s run profile |
| `GROUP` | `(𝔰, g)` | 1 a position of `𝔰` | a group's terms (R8, R9) |
| `FOLD`, `TERMINAL` | level class; terminal class, position | 1 a level; 1 | the tail (R10); §7.2's terminal (R5, R6) |
| `RESPONSE`, `RESPONSE_END` | a field's bits `w`; lanes a call `n`, or chunks left `r` | 1 a piece of the response | the response (R7); (159)–(161), the terminal's scan, the proof's merge |
| `MERGE` | first | 1 a claim | [pcs.md](pcs.md) §7.3 |
| `CLOSE` | `k`, kind | 1 a context | 10b; [proof.md](proof.md) §10.3 |
| `TAKE`, `TAKE_CLAIMS`, `TAKE_SEGMENTS` | —; entries a call, last; entries a call, sink, last | 1; walks | §4.4 |

A parameter `(f, h)` ranges over the families and heights of the shapes on the class's menu, and
`𝔰` over those shapes (§5.1, [orchestration.md](orchestration.md) §1.2). Of `OPEN`'s programs only
`HEADER` and `STATEMENT_END` take the context `k` (§4.2), and `FAMILY` and `POSITION` take no
family but a window family's, or `INIT_TEARDOWN`'s and `ZERO_WINDOWS`' for `FAMILY`: every other
family's calls run one program, whose constants are its key table entry's. Every program's ops fit
one call: fewer than `2^20`, its `RX_ARITH` and `RX_CHAL` ops within the class's heights
([rx.md](rx.md) §7); a step too large for one is split into calls by its blob's counters.

**A reference leaf** (one base block of 43 shards in one batch under the reference shape, every
position marked, [orchestration.md](orchestration.md) §1.2's `N20`): `START`; `OPEN(0, BASE)`,
21 `IDENTITY`, 21 `FAMILY`, 43 `COMMITMENT` and 43 `POSITION` calls and a `BOUNDARY`;
`BATCH(ctx0)`, 43 `SHARD` and 43 `SHARD_END`, `ROOT`, `PROFILE`, 43 `GROUP`, about 6 tail and
terminal calls, the response's walk of 10 and a `MERGE`; `CLOSE(0)`; `FINISH`: about 290 phase
calls and as many `FLIP`s.

### 5.1 Batch shapes

`ROOT`, `PROFILE`, `GROUP` and `ROOT_END` are compiled for a **batch shape** `𝔰 = [κ_0, …, κ_{G−1}]`, a list
of kinds, each a shard's `(v, |M|, |W|, |S|)` ([proof.md](proof.md) §5.3). Shapes are fixed per
class, the node's size: a class's are those of its **menu** ([orchestration.md](orchestration.md)
§1.2), every class's node shape, then the shapes of the profiles whose leaf class it is. The menus
start from the reference block's mix alone, the reference deployment's one profile; the mixes of
the programs the Suite mints are profiles added later, each a change of its leaf class's table
(§6.4) and so of its identity.

Padding is accepted. A batch a node verifies is opened under a shape of its class's menu, its
`b − a` shards at the positions its mask marks and a **padding shard** at every other, which
commits to zeros, at point `0^v` with values 0 ([proof.md](proof.md) §5.3); the shape and the
mask of the real positions are O2a's message, under `BATCH_SHAPE` (tag 42, [proof.md](proof.md)
§5.2), which `ROOT` absorbs (§4.3). The shape, under `Grouping::Shard`, is the root's schedule
(`pcs_verify::Schedule::new` over its kinds' shapes, `programs::opening::Root::new(kinds, Shard)`);
the mask is data, and a padding position runs what a marked one runs, on zeros. So every constant
of the four programs is a function of `𝔰`, and of `g` for `GROUP(𝔰, g)`:

1. **Blocks.** A kind `κ` has `n(κ) = (|M| + |W| + |S|)·2^v / (2048·m)` root blocks, `m` its root
   level's block length (`root-geometry.txt`'s `blocks`), in any batch. Position `g`'s blocks are
   `[F_g, F_g + n(κ_g))`, `F_g = Σ_{i<g} n(κ_i)`, [pcs.md](pcs.md) §7.1's numbering, and the
   shape's are `B = F_G`.
2. **Coordinates.** `GROUP(𝔰, g)` evaluates block `λ`'s challenge at `α` and, the root being a
   packing level, at `α^stride` (the paper's (114)), each a `CHECK` of coordinate `λ`: every `i`
   it decodes ([rx.md](rx.md) §5.4) is a constant of `(𝔰, g)`, and is the coordinate
   `pcs_verify::verify` draws for that block. In the reference shape
   ([orchestration.md](orchestration.md) §1.2) position 7, `ADD_SUB_LUI_AUIPC` at `2^22`, 608
   blocks, draws coordinates 60 to 667, after `INIT_TEARDOWN`'s 12 blocks and six `ZERO_WINDOWS`
   shards' 8 each; position 42, `MPT_ROUNDS` at `2^16`, draws 5,484 to 5,586, a shard or a padding
   shard there alike. `ROOT`, `PROFILE` and `ROOT_END` draw none; `FOLD` and `TERMINAL` draw `[0, B_h)` of
   their level, constants of the root's class (R10).
3. **Offsets.** Every place of the root's layout a term reads — a response's planes, a block's
   partials and images, a row's quotients, a slice's chain, each segment's start — the rows' and the
   claims' numbering, `μ` and the root's class are functions of `𝔰` ([pcs.md](pcs.md) §4): constants
   of the programs.
4. **Kinds held.** `SHARD(f, h)` puts its kind in its claim link (§4.3) and `GROUP(𝔰, g)`
   `κ_g` in its own, so `ROOT_END`'s chain equality holds the shards `a … b − 1`, in order, to the
   marked positions, kind by kind, besides their digests, points and values. Without the kind, two
   kinds alike in variables, column total and every commitment's payload count could trade columns
   between commitments, and the opening would check a claim against another column. A kind comes
   from the circuit: its trace variables and its committed layout's `M`, `W` and `S` column counts
   by group (`verifier_core::committed_groups`), never counted off a shard's commitments in order.
   `INIT_TEARDOWN`'s counts are `[2, 0, 1]` ([memory.md](memory.md) §3.3), not `[2, 1, 0]`.
5. **A class's programs.** A class's table holds, for each shape on its menu, `ROOT(𝔰)` at the four
   positions `SHARD_END` leaves the batch sponge at (§4.3), `PROFILE(𝔰)`, `GROUP(𝔰, g)` for every
   `g < G` and `ROOT_END(𝔰)`; and the tail of each root class its shapes reach. A shape's `GROUP` calls hold
   `258·G + 12·B` `RX_CHAL` ops: two 128-entry power tables and the root's two entries a call, two
   challenges of six ops a block.
6. **Refusals.** A batch opened under no shape, or under one not on the class's menu, has no
   program: `recursion::plan` refuses it, `Refusal::Menu`, before any VM runs — a refusal of the
   class, not of the batch, which may be valid. No frame list makes the node accept a batch that no
   menu shape embeds either: the programs exist for the menu's shapes alone, and item 4 makes the
   shape a batch is verified under embed it.

## 6. The verifier compiler

`crates/recursion` writes the verifier once more, as programs over a **builder** with two back
ends. The programs are part of a node's identity: a wrong program is a soundness bug of the rank of
a missing gate.

### 6.1 The builder

`recursion::Builder` is RX's machine as a typed interface ([rx.md](rx.md) §2): `Fp2` values,
base values and lanes; `CONST`, `ADD`, `SUB`, `MUL`, `MULADD`, `INV`, `ASSERT_EQ`, `ASSERT_ZERO`,
`RANGE`, `SPLIT`, `READ`; a sponge with [transcript.md](transcript.md) §3's typed messages, its
lanes absorbed from the advice where they lie or from values, its challenges and digests as values;
a folding challenge's value `c(α)` from its stream ([rx.md](rx.md) §2.4); loads at `dp + c` and at
an absolute address; the ledger's load, check and store (§3.2); the advice's hints. Every program
of §5 is a Rust function over a `Builder`, written against the native functions it mirrors
(`gkr_verify::verify`, `pcs_verify::verify`, `verifier_core::derive_global_phase`, …), never
copied from them.

### 6.2 The native back end

`recursion::Native` evaluates a program on values, reading the advice from a tape, and fails at
the first false assertion with the class of the native step it mirrors (`VerifyError`,
[proof.md](proof.md) §6). `recursion::native::run(node_input, menu, items) -> Result<Run,
Refusal>` runs §4's steps over the items in their plan's order (§6.5), the ledger included, and
returns the journal, the lists and every call's data and record, or the refusal, which names the
class and, at a call, the program and op: it is the node's verifier without the VM, and the plan's
source. `menu` is the class's (§5.1): a batch under no shape or one off it is refused before
`START`, `Refusal::Menu`.
Its items: a base block verified whole (`OPEN(0, BASE)`, its batches into `ctx0`, `CLOSE(0)`); one
opening batch of a base block, its segment sunk into `ctx1` or `segs` (a leaf's); a child node's
proof and its lists (`OPEN(0, NODE)`, its batch into `ctx0`, `CLOSE(0, NODE)` and the takeover,
each segment sunk into `ctx1` or `segs`); and a closing's `OPEN(1, BASE)` from a statement and its
key, and its `CLOSE(1)`. Unless the item names its sinks, a segment sinks into `ctx1` when `ctx1`
is open for its `identity` and `glob`, and into `segs` otherwise.

### 6.3 The RX back end

`recursion::Emit` records a program as `.apogee.rx` records ([rx.md](rx.md) §3.1): a value per
`RX_ARITH` op at its stamp, operand offsets, ports between the families, sponge states chained by
`prev`, a rate block per `RX_IO` op, a challenge per `RX_CHAL` sequence. It refuses, as a compiler
error, a program that breaks [rx.md](rx.md) §3.3 or §3's rules L3–L5: a store not last, a store at
a `dp`-relative address or outside the program's targets, a stored lane whose operands do not reach
op 0, more ops than one call holds or the class's heights take; a challenge whose `PICK`s read two
power blocks, whose sums would mix the powers of two bases, is §3.3's (rule 3). It also refuses
what no advice could make run and §3.3 does not read: a RAM word a program touches twice. A rate
block is one op where it can be: its squeezes, the absorbs over them and the permutation share an
op, the lanes absorbed from RAM where they lie, and an op keeps its state instead only where a
value it squeezed or loaded is used before the block ends, or a lane to absorb lies off the op's
base.

### 6.4 Tables

A class's **table** is the list of programs `recursion::table(class, menu)` emits, in a fixed
order, concatenated into `.apogee.rx`; a program's `rpc_0` is its offset. It is a function of the
class's menu ([orchestration.md](orchestration.md) §1.2): `SHARD(f, h)`, and `IDENTITY` and
`POSITION` at their walk positions (§3.5), for every `(f, h)` of the menu's shapes, which hold the
R-profile's at every class's heights; §5.1's programs for each shape; one tail a root class; the
response's walk for each `w` its tails have; and the fixed programs, `SHARD_END` at its four
positions among them. The circuits' digests `IDENTITY` absorbs are constants
of the table, from `verifier_core::circuit_digest` over the registry at emission. There is no
universal table: a shape names its kinds, and a leaf verifies the configs of its class's profiles,
each table another identity in the admitted list.

Each RX family's part lies below the family's height ([rx.md](rx.md) §3.2). As the programs are
built, [orchestration.md](orchestration.md) §1.3 measures the reference deployment's tables:
`RX_CHAL`'s 160,444 ops at `N20` and 68,152 at `N22`, within `2^18` and `2^20`; `RX_IO`'s
106,255 and 50,050; and `RX_ARITH`'s 1,660,652 and 839,905, both within `2^22`, where they would
be about 3.4 and 1.5 million (E) were each program to hold its own parts. The node's
`RX_ARITH` table stays below its height by sharing four program parts, each emitted once and run as
calls of its own, its state carried between them in the batch blob (§4.3) or the walk blob (§4.2),
and by reading the ledger's record where it lies:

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
   the integers, below `2^{k·w} ≤ 2^63`, and the fields are its bits as `unpack_lanes` reads them,
   a lane with a bit past them refused as `LANE` at its top field. Below 16 bits, which `SPLIT`
   cannot split at, the fields are hints after the lanes, each held below `2^32` and their
   recomposition held to the lane. Each field is then held to `[0, 2Z]` (`FIELD`), `2Z − f` below
   `2^32` (`2Z < 2^w`, so a field above `2Z` makes it `p − (f − 2Z)`), or to 0 past `N_z`
   (`TAIL`); lane by lane, as `unpack_lanes` refuses them. A piece sums `‖z‖²`, `z = f − Z`, as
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
   transcript's state at its end fixes the lanes it absorbed, and with them its calls' chunks.
   These are identities on the integers and in the field: the walk refuses what `verify::terminal`
   refuses, with its class, and draws nothing.

   `TERMINAL` computes every check `verify::terminal` makes after the response, and the proof's
   merge's, to a value, and seals them beside the walk's state; `RESPONSE_END` makes them in
   `verify`'s order once the walk is done: `‖z‖² ≤ S_max` (`BOUND`), (159), (160), (161), the
   scan, the merge. A coordinate that refuses the nonce is refused at `TERMINAL`, before the
   response, as `verify` refuses it.
3. The `B` view's run profile ([pcs.md](pcs.md) §4.1, §4.2), which every `GROUP` call of a root
   reads, is computed once a root, by `PROFILE(𝔰)` after `ROOT`: the runs' sums `F(j)` for `j`
   below the longest group's `n_B·W_g`, so that group `g`'s row `i`, run `k`, is `F(i·W_g + k)`,
   `W_g` its view's runs a row. `PROFILE` seals `F` into the state of the stage `GROUPS`, its lanes
   beside it; each `GROUP` reads them and holds them to the seal.
4. `OPEN`'s walks (§4.2). A walk program whose sponge the statement moves — the global sponge,
   after the window list, and `io`'s, after the input — is a program at each of eight positions.
   Its absorb is a program of the walk blob alone, at each position, and the rest of it, which reads
   and writes the work blob, a body shared by the positions: the output's pieces absorb into `A` and
   `C` and leave both to `GLOBAL`, which digests them where they lie; `COMMITMENT(ℓ, g)` absorbs a
   memory commitment of `ℓ` lanes at `g` and leaves its `d_M` to `POSITION`; `BOUNDARY(g)` absorbs
   the boundary, draws `glob` and leaves both, sealed, to `STATEMENT_END`. Only `GLOBAL(g)`, a body,
   is at each position whole, and the output's bulk pieces are of two sizes, 64 and 8 lanes: a long
   output takes more calls, and its programs at the eight positions are fewer. The walk names no
   context, so a profile's, which a class opens into `ctx0` and `ctx1`, is in its table once. Nor
   do its bodies name a family the key table holds: `FAMILY` and `POSITION` are one program each
   for every such family, taking what a family's constants were — its id, `v` and `ℓ_M` — from its
   key table entry, which `IDENTITY(f, h)` makes of its own constants; `INIT_TEARDOWN` and
   `ZERO_WINDOWS` keep a `FAMILY(f)`, and the window families, whose windows differ, a
   `POSITION(f, h)`. Each blob a walk program reads is absorbed into its seal where it lies, a lane
   an op where loading it and sealing the values took two; and the walk blob has two sponge
   slots, not three, `G` parked in the work blob while the strings run (§4.2), so that every walk
   program reads and reseals 17 lanes fewer.
5. Every phase program's entry, and `FINISH`'s, absorbs `R` into the ledger's seal where it lies
   (L2), as item 4's blobs are absorbed, where it loaded `R`'s 33 lanes and sealed the values: 33
   ops fewer a program. A `BATCH` program's entry reads the batch blob `B` so too, held to
   `R.batch`: 87 ops fewer a call, in every call of every batch a run makes. Each word is touched
   once ([rx.md](rx.md) §2.5): a lane two sponges absorb, such as a successor's, which the
   transcript absorbs and its chain seals, is read once and moved to the second as a value.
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
   about 70 ops a batch: of `N20`'s, 9,216 lanes, 18,300 `RX_ARITH` ops and 18,400 `RX_ROUNDS`
   rows fewer a batch.

Item 1 saves about 1.2 million of `N20`'s `RX_ARITH` ops, items 2 and 3 about 0.6 million each:
shared, `N20`'s is about 1.0 million, 95% of `2^20`, and `N22`'s about 0.5 million (estimates,
±25%). As built, by the programs' ops: `SHARD_END` about 530 a position; `PROFILE` about 10,500
a shape, each `GROUP` about 100 for reading it where it held about 9,000; `TERMINAL` none a
response coefficient where it held about 8, and the walk about 22,500 a `k`, `RESPONSE` 3,200,
4,800 and 8,200 at 64, 128 and 256 lanes and `RESPONSE_END` 1,000 to 3,000 (as first built; the
walk is now 51,216 at `w = 19`, below): `N20`'s about 0.95
million, `N22`'s about 0.4 million.

Item 4 is about 0.5 million of `N20`'s. `OPEN`'s walk as first built, a program at each position
and in each context, each call loading, holding and resealing a 172-lane opening form, was about
700 `RX_ARITH` ops a program and 0.69 million in all, where the figures above allowed it and the
fixed programs about 0.1 million. Shared, by the programs' ops: a program of the walk blob about
330 besides its lanes (two ops a lane an output piece or `COMMITMENT` absorbs), a body about 600
besides its work, `BOUNDARY` about 560 and `STATEMENT_END` about 1,160; the profile's walk about
0.15 million, the node classes' configs about 0.025 million, `N20`'s `OPEN` about 0.18 million and
its table about 1.03 million, 98% of `2^20`, `N22`'s about 0.37 million. That margin was within
the estimates' error; item 4's shared `FAMILY` and `POSITION`, the output's two bulk sizes and the
two-slot walk blob, and item 5, widen it. By the programs' ops again, in that order, of `N20`'s
table: one `FAMILY` for the key table's families about 14,100, 22 programs fewer; one `POSITION`
for every family but the window families about 14,700, 23 programs fewer, net of the 400 the
entry's `v` and `ℓ_M` and the work blob's two lanes for them add; the output's two bulk sizes
about 19,700, 32 programs fewer; the record read where it lies about 15,000, 33 ops in each of
about 450 programs that enter the ledger; and the two-slot walk blob about 7,900, 34 ops in each
`OPEN` program but `HEADER` and `STATEMENT_END`, which touch the walk blob once, 17. Of `N22`'s,
which opens the node configs alone, about 4,500, 4,400, none, 6,100 and 1,600. A program of the
walk blob is now about 260 besides its lanes and a body about 530 besides its work; the profile's
walk about 0.1 million in about 200 programs, the node classes' configs about 0.015 million,
`N20`'s `OPEN` about 0.11 million and its table about 0.95 million, 91% of `2^20`, and `N22`'s
about 0.35 million (estimates, ±25%). Measured from the programs' records
(`crates/recursion/tests/capacity.rs`), `N20`'s `OPEN` is 0.11 million, but its table was 1.56
million and `N22`'s 0.70 million at those heights, the root folds and the tails' folds about 0.55
million above the counts: `N20`'s image did not derive at `2^20`. At
[orchestration.md](orchestration.md) §1's heights, raised for the tables and the runs to `2^22`,
the menu's next height, and `N20`'s advice windows at 6, they are 1.66 million, 40% of `2^22`,
and 0.84 million, 20%.

**As emitted** (`recursion::table`). Each program is emitted once, under its spec and the class's
limits (§5), so a program beyond them is a compiler error, and named by its parameters
(`recursion::table::names`), the names the native run gives its calls. Its walk positions are those
the messages' two-lane frames give ([transcript.md](transcript.md) §3): the identity sponge holds
`2m + 9` lanes after `HEADER(m)`, and each `IDENTITY` adds its setup commitment's `2 + lanes`; the
global sponge `3m + 11`, then the window ids, `GLOBAL`'s 20 and each `COMMITMENT`'s `2 + lanes`;
the input's sponge 2, its bulk pieces keeping it there, and `io`'s `4 +` the input's last piece's
lanes when the input ends, `2 + 148 + 2` after a child's. So `HEADER`, `WINDOW`, `IDENTITY` and
`ADMIT` are at the one position their config fixes, and a node class's `OPEN(0, NODE)`, whose
counts and strings the class fixes, at its one; a base block's `GLOBAL`, `COMMITMENT`, `BOUNDARY`
and output pieces are at all eight, its window count and its input's length moving them, and an
empty last piece of the output at none. A node class's config opens into `ctx0`, a profile's into
`ctx0` and `ctx1`, with one walk (§4.2), each config whole: `HEADER(m)` counts its every family and
the walk takes each one's `IDENTITY` and `FAMILY`, so a profile names every family of its config,
one of no shard at count 0 ([orchestration.md](orchestration.md) §1.2) — a family it left out would
move every position after it — and `SHARD` and `POSITION` are its counted families'. A class closes
from segments the blocks of its own profiles, and `HEADER(1)`, `STATEMENT_END(1)`, `BATCH_END(1)`,
`CLOSE(1)` and `TAKE_SEGMENTS` into `ctx1` are in the tables of classes with a profile. `FOLD` and
`TERMINAL` are at position 4 alone, where `ROOT` and each fold leave the batch sponge; the
response's walk is at the pieces its tail takes. For one profile the base walk is 14 input pieces,
at position 2; 73 output pieces, two bulk sizes and seven last ones at each position and the empty
one; eight `GLOBAL`s and `BOUNDARY`s; eight `COMMITMENT`s for each length its `(f, h)`'s memory
commitments have, seven in the reference profile; an `IDENTITY` a family; `FAMILY(f)` of
`INIT_TEARDOWN` and `ZERO_WINDOWS` and `FAMILY`; and `POSITION(f, h)` of each window family's
`(f, h)` and `POSITION`: about 200 programs in all, where one program at each position and in each
context made about 720. Every class's table holds `FAMILY` and `POSITION`, which the node configs'
families share. The table's rows against the heights are measured from the programs' records
(`crates/recursion/tests/capacity.rs`, [orchestration.md](orchestration.md) §1.3), at every menu
a deployment gives a class; a table at or above a height is a class whose image does not derive
(`RxTableTooShort`).

**What a run takes** is the sum of its calls' programs (`recursion::cost`), so a part a batch runs
counts once a batch, in every leaf and every child of a join, where the table counts it once. The
response's walk is one: every tail of every class has `m = 512` chunks of fields of `w = 19` bits,
three a lane, 10,923 lanes. Item 2's walk takes them apart by `SPLIT` and sums the norm over the
value `FIELD` bounds, 18 `RX_ARITH` ops a lane where hints took 25, in pieces of up to 2,048 lanes:
`RESPONSE(19, n)` 2,653, 6,260 and 39,943 ops at 64, 256 and 2,048 lanes and `RESPONSE_END(19, 2)`
2,360, 51,216 in the table; a batch's walk 10 calls and 219,901 ops, where pieces of at most 256
lanes of hinted fields took 44 calls and 346,313 (`crates/recursion/tests/capacity.rs`).

### 6.5 The plan

`recursion::plan(table, node_input, items) -> Plan`, the table a class's at its menu (§6.4), runs
the native back end in the class's layout and lays out what each call reads: the frame list, slot
`j` the run's `j`-th call after `START` — its program's rpc and op count in the table, found by the
name the run gave it, and its data pointer — with `COUNT = 0` in every slot past the last call and
a `FLIP` after every phase call, whose `DATA` is 0, as it reads none; and the advice's payload
(§2.4), its length word the executor's: the frame list, `FINISH`'s data at the pointer the image
fixes, then each phase call's, in call order: its record and blobs, proof bytes and hints (the
merges' rounds, the walks' entries, the masks). A batch's `ROOT`, `GROUP` and `ROOT_END` are those
of the shape its `OpeningBatch` names, and §6.4's shared parts run as calls of their own. Before any
VM runs, it refuses a batch under no shape or one off the menu, `Refusal::Menu` (§5.1), and items
beyond the class's capacity ([orchestration.md](orchestration.md) §1.1), `PlanError::Capacity`:
more calls than the `K − 2` prover slots, a payload beyond the class's `k` windows, `4(k·h − 1)`
bytes, or rows beyond one shard of an RX family, every slot's frame row among `RX_IO`'s. The host
pads that payload to the `k` windows and proves the node over it ([orchestration.md](orchestration.md)
§2.1, `recursion::prove_node`); the executor computes RX's own hints (`INV`, `SPLIT`, positions)
itself ([rx.md](rx.md) §4.1).

### 6.6 What holds the programs to `verifier_core`

1. **Differential, native.** `recursion::native` against `verifier::verify_block` per item, on
   honest blocks and on every tamper twin of [circuits.md](circuits.md) §3: the same acceptance and
   the same refusal class, but §7's exceptions. A class compares by its kind, a `Constraint`'s
   layer and a `Lookup`'s channel included; the node's `NonzeroExit` names no status (`u32::MAX`, a
   class being a program constant).
2. **Differential, RX.** Each program's RX form, run by the emulator over the plan's advice,
   against the native back end, value for value: every stored lane and the journal; and refusal
   for refusal: the advice altered at one call, as a prover lying in it would alter it
   (`recursion::native::run_watched` shows the native run each call's lanes before the call runs
   them), the RX run refuses at the call the native run refuses at, or both accept with the same
   values. A node's execution over the plan's advice also passes `host::check`, every shard held
   to its circuit (`crates/recursion/tests/rx_vs_native.rs`).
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

## 7. What a node does not check

- **B4**, the time windows' order ([proof.md](proof.md) §8), which adds nothing to soundness: no
  record carries a window, and a refusal at B4 alone is one place §6.6's first check expects
  `verify_block` and the node to differ.
- **B5's reconcile and step 10a in `verify_block`'s order.** The node holds the statement's roots
  only through `h_star`: it reconciles the products of the roots its shards output at `CLOSE` (C5),
  and holds those roots to the statement's through the record chain at the cursor, at `BATCH_END`
  and `CLOSE` (C3). So a statement whose roots do not reconcile, which `verify_block` refuses at B5
  as `MemoryArgument` before any shard, the node refuses at the first shard check that fails, or else
  at `CLOSE`: as `Statement` (C3) where the shards' roots are not the statement's, as
  `MemoryArgument` (C5) where they are. A shard whose roots are not the statement's, which
  `verify_block` refuses at its step 10a as `MemoryArgument`, the node refuses at C3 as `Statement`.
  Acceptance is the same. A tamper twin, its statement rebuilt from the tampered witness, reaches
  C5 as `MemoryArgument` unless a shard check refuses it first, where `verify_block` names B5.
- **A batch off its class's menu**, or under no shape: no program of the class verifies it, and
  the plan refuses it as `Refusal::Menu` (§5.1) where `verify_block` may accept. It is a refusal of
  the class, not of the batch, so §6.6's first check runs on the menu's batches.
- **A setup claim.** A node holds no setup prefix; it merges every claim (§4.5), and the final
  verifier checks the last one ([proof.md](proof.md) §10.4).
- **Its own identity.** Whoever accepts its proof compares it with an admitted one (§1.4).
