# RX, the recursion coprocessor

RX is a second instruction set, for the recursion profile: one ecall, `RX_RUN`, hands a frame to a
straight-line program over `Fp2` values with the duplex transcript built in, and four delegation
families prove it, `RX_IO`, `RX_ARITH`, `RX_CHAL` and `RX_ROUNDS`. It is to a verifier what
`MPT_ROOT`'s op program is to a trie ([precompiles.md](precompiles.md) §6) and uses that page's
mechanisms throughout: the request and the anchor (§2 there), a frame family accessing RAM at the
call's one timestamp (§1), address spaces whose tuples chain the rows (§3, §6.4), and
`constraints::poseidon2::rounds` keyed by an op (§6.5). What it adds is that **the program is
setup, not memory**: a row's op is a row of its family's program table, which the identity binds
(§3), so no circuit checks an op word and derivation checks the program once.

A node program's image declares `RX_RUN` and carries the programs ([recursion.md](recursion.md) §2);
no app guest is meant to, and nothing here assumes one, but three test guests do. Of this page the numbers and the program are built: `crates/constants` holds the
ecall, the family ids 29 to 32, the address spaces 11 and 12, the channels 5 and 6, `delegation::rx`
(§3.1, §4.1, and the masks' bits of §5) and the four families' rows of `delegation::TYPES`;
`loader::load_elf` reads the section (§3.1), and `program::rx` builds the program tables and the
binomial table (§3.2, §4.3) and lays out the masks and the carries (§5, §7). The executor runs a
call, `Machine::rx_run` (§2, §4.1), drawing each challenge's member as a native verifier does
(§2.4, §9), and records its entries (§7). All four families have their circuits and fills
(§5.2–§5.5), `RX_CHAL`'s at `2^16` to `2^20` alone (§4.3), its data mode (§5.4), a `CHECK`
whose coordinate a port carries, which the recursion's generic opening draws with
([recursion.md](recursion.md) §5.1), among them: `rx_check` pairs its port, the executor draws
at it, and `recursion::Builder::chal_eval_at` emits it. The guest SDK's `rx` module encodes
records at compile time, writes the section (§3.1) and makes the call (§4.1), for the test guests
`guests/rx-chain`, a hash chain of one `RX_IO` op and one permutation a link (§8),
`guests/rx-ops`, every `RX_ARITH` op, a challenge of each family and a duplex, whose blocks prove
and verify end to end, and `guests/rx-data`, challenges of each family in the data mode at
coordinates its program computes beside one at a constant coordinate, which `host::check` holds
to its circuits (its proof is the dev box's).

**Not here.** `SETUP_EVAL`, family 33, serves only the Groth16 wrap and waits for that pathway's
decision. The sampler `RX_CHAL` proves, the paper's own unranking of a uniform index into the whole
shell drawn from three lanes (§2.4), is specified with Akita-R in [pcs.md](pcs.md) §2 (R8), and
`pcs_verify::sample::Shell` draws it natively (§9).

## 1. The call and its families

| number | family | id | an entry | words | rows | channels |
| --- | --- | --- | --- | --- | --- | --- |
| `0x0518` | `RX_IO` | 29 | the call's frame, or an IO op | 16 | 1 | `RANGE16`, `DECODER` |
| `0x0518` | `RX_ARITH` | 30 | an arithmetic op | 0 | 1 | `RANGE16`, `DECODER`, `RX_VALUE` |
| `0x0518` | `RX_CHAL` | 31 | a challenge op | 0 | 1 | `RANGE16`, `DECODER`, `RX_VALUE`, `RX_BINOMIAL` |
| `0x0518` | `RX_ROUNDS` | 32 | a permutation | 0 | 16 | `RANGE16` |

`RX_RUN` is `0x0518`, the spaces `address_space::RX` 11 and `RX_CONTROL` 12,
`lookup_channel::RX_VALUE` 5 and `RX_BINOMIAL` 6 (4 is retired), and the programs are the ELF
section `.apogee.rx` (§3). `RX_IO` is the **frame family**: its frame row reads the anchor and the
frame's four words at `4·cycle + FRAME_DELTA`, and its op rows read and write the RAM lanes their
ops name at that timestamp; the other three read no RAM. A program's ops are `RX_IO`, `RX_ARITH`
and `RX_CHAL` rows, one row an op, in program order (§6.1); `RX_ROUNDS` expands a permuting op's
Poseidon2 permutation into sixteen rows, as `MPT_ROUNDS` a hash op's. The four are in a `VmConfig`
exactly when the image declares `0x0518` ([program.md](program.md) §7), each at a height of the
menu at or above `2^16`, the floor of `RANGE16`, and at or above its program table (§3.2), and
`RX_CHAL` at or below `2^20` (§4.3).

## 2. The machine

### 2.1 Values, stamps, ports

A call runs `n` ops, `0 ≤ n < 2^20`, op `i` at **stamp** `K·i`, `K = 512`. A **value** is an
element `(c0, c1)` of `Fp2 = Fp[x]/(x² − 2)` ([primitives.md](primitives.md) §1); a **base value**
has `c1 = 0`. Each `RX_ARITH` op defines the value at its own stamp, once: values are
**single-assignment**, and an operand is the value at a stamp the program fixes, always an earlier
op's (§3.3). An `RX_CHAL` `TABLE` op defines a value the same way in `RX_CHAL`'s own store, which
only `RX_CHAL` ops read. The two stores are the call's: a key is `(stamp, call)`.

A **lane** is a base value as the transcript absorbs it and RAM holds it, two little-endian words
below `p`. Lanes cross between the families only through **ports**, tuples `(RX, call, t, lane, 0)`
of §4.2 written once and read once: an `RX_IO` op's eight lane slots and eight squeeze slots, a
`TABLE` or `CHECK` op's two and a data `CHECK`'s third (§5.4) are ports, and `RX_ARITH`'s `IN`
and `OUT` ops address them. Everything a call takes from
outside it is RAM, which `RX_IO` reads at the call's one timestamp, so a call touches each word at
most once, its frame's included; that is why a verifier's values, read many times, live in the
stores and not in RAM.

### 2.2 `RX_ARITH`

Op `s` reads three operands, `a` at `s − da`, `b` at `s − db + K·idx` and `c` at `s − dc`, offsets
the program fixes, multiples of `K`; `idx` is 0 but for `READ`. Every op reads all three: one it
does not use is read at offset 0, its own value, which its rule does not name. It defines `o`:

| op | `o` | and holds | `k0`, `k1` |
| --- | --- | --- | --- |
| `CONST` | `(k0, k1)` | | the constant |
| `ADD`, `SUB` | `a + b`, `a − b` | | |
| `MUL`, `MULADD` | `a·b`, `a·b + c` | | |
| `INV` | advised | `a·o = 1`, so `a ≠ 0`: `b` is read at offset 0 and is `o` | |
| `ASSERT_EQ`, `ASSERT_ZERO` | `a` | `a = b`; `a = 0` | |
| `RANGE` | `a` | `a` a base value below `2^s`, `16 ≤ s ≤ 32` | `0`, `2^(32−s)` |
| `SPLIT` | advised, a base value | `a` a base value and `a − 2^s·o ∈ [0, 2^s)`, `16 ≤ s ≤ 32` | `2^s`, `2^(32−s)` |
| `READ` | `b` | `idx = a`, a base value below `len ≤ 2^16`: `b` is value `idx` of the `len` from `s − db` | `len` |
| `IN1`, `IN2` | `(q, 0)`, `(q, q′)` | `q` the lane at port `s − k0`, `q′` at `s − k0 + 1` | the offset |
| `OUT1`, `OUT2` | `a` | `a.c0` to port `s − k0`, and `a.c1` to `s − k0 + 1`; `OUT1`'s `a` a base value | the offset |

`SPLIT`'s value is the high part `⌊a/2^s⌋` only once a later op bounds it below `2^(63−s)`
(§6.5), and the low part is `MULADD(o, −2^s, a)`; bounds below `2^16` and above `2^32` are composed
(`RANGE` of `2^8·x` and of `x` bounds `x` below `2^8`). A product is one row: the arithmetic of a
sumcheck round, an `eq` factor or a Horner step is `MULADD` over values the store already holds,
constants included, which a call defines once each.

### 2.3 `RX_IO`

An op works on a **state** of 16 lanes and eight lane slots `V_0 … V_7`:

```text
X        the state it reads: the transcript's initial state (fresh, transcript.md §2), or the
         output state of the op at stamp s − prev (rd), or none
squeeze  X_j written to port s + 272 + j (sq), j < 8
V_j      one of: RAM, the lane at addr + 8j, its two words read and written back (acc, not st);
         port s + 8 + j (pin); X_j (xr); X_{8+j} (xc); the constant ka (ka_j) or kb (kb_j); or none
Y        X with lane j replaced by V_j where ar_j, and lane 8 + j where ac_j
         then V_j is stored into the lane at addr + 8j (acc and st), and written to port s + 8 + j (pout)
output   P(Y), sent to RX_ROUNDS (perm); Y (keep); or none
addr     base + dp, or base (abs)
```

A transcript's script is fixed by the proof's shape ([transcript.md](transcript.md) §2, §3), so a
program knows where its duplex permutes, and one op does a rate block: it squeezes what the last
permutation left (`sq`), absorbs up to eight lanes, over the squeezed ones as the duplex does, from
RAM where they lie, from ports and from `ka` and `kb` (a message's tag and length), and permutes or
keeps as the duplex does. A state crosses calls through RAM: saved by two ops (`xr` then `xc`, with
`st`), restored by two (`fresh` and `ar` from RAM, then `rd` and `ac` from RAM). A message whose
length the statement varies is absorbed by a sequence of calls, each a fixed program. A byte
message ([transcript.md](transcript.md) §3's 7-byte chunks) is not a lane message: its words reach
`RX_ARITH` through ports and are repacked there by `SPLIT`.

### 2.4 `RX_CHAL` and the sampler

A folding challenge ([pcs.md](pcs.md) §2) is a sparse ring element, and a verifier uses it only
through `c(α) = Σ_k ±m_k·α^{c_k}`, its value at a base `α` (`ring::Sparse::eval` over the powers of
`α`). `RX_CHAL` proves that value from the challenge's stream and positions the prover supplies.
Its ops:

```text
TABLE    v ← the lanes at ports s + 8, s + 9 (an OUT2), one entry of the call's challenge store
PICK     seven positions of one challenge, k = kb + q + 1 for each used slot q < 7
CHECK    ends a challenge: its stream's permutation, the index's division, c(α) to ports s + 8, s + 9;
         its coordinate the op's i or, in the data mode, the lane at port s + 10 (an OUT1)
```

A challenge is consecutive ops: five `PICK`s and a `CHECK` for `FAMILY_128`, six and a `CHECK` for
`FAMILY_64`. Its `PICK`s read `α^c` from a block of `TABLE` entries `α^0 … α^{dim−1}`, one block a
base, which every challenge evaluated there shares; its `CHECK` reads the fold's `root` and `nonce`,
two consecutive `TABLE` entries, and its **coordinate**: a constant of the op, or in the **data
mode** a lane the program computed, which an `OUT1` writes to the `CHECK`'s port (§5.4). The
member the `CHECK` holds the positions to is **the paper's unranking of a uniform index into the
whole shell** (Akita, p. 86), the index drawn from three lanes (R8):

```text
L0, L1, L2    lanes 0, 1 and 2 of block 0 of the coordinate's stream: the permutation of
              [root.c0, root.c1, nonce, i, 0, 2, 0, …], i the coordinate (pcs.md §2), as
              integers below p
N             L0 + p·L1 + p²·L2, uniform below p³;   s = 31 positions for FAMILY_128, 41 for FAMILY_64
|C_0|         2^s·B, the whole shell:  B = C(128, 31) = 2^98.6, |C_0| = 2^129.6       FAMILY_128
                                       B = C(64, 41)·C(41, 10) = 2^87.1, |C_0| = 2^128.1  FAMILY_64
accept        N < K·|C_0|, K = ⌊p³/|C_0|⌋ = 5995609810320491768 (2^62.4) or
              17353683722789471267 (2^63.9); a coordinate whose N is not refuses the nonce
index         N mod |C_0| = 2^s·rank + signs: bit k − 1 of signs position k's sign, 1 negative
FAMILY_128    c_1 < … < c_31 < 128 with Σ_k C(c_k, k) = rank
FAMILY_64     rank = C(41,10)·r_S + r_T, r_T < C(41,10):
              the support c_1 < … < c_41 < 64 with Σ_k C(c_k, k) = r_S,
              the twos e_1 < … < e_10 < 41 with Σ_j C(e_j, j) = r_T: position k has magnitude 2
              where k − 1 is an e_j, 1 elsewhere
member        Σ_k (−1)^{sign_k}·m_k·X^{c_k}
```

Both are the combinatorial number system, so each index below `|C_0|` names exactly one member and
each member of the shell exactly one index: no cut, every member of [pcs.md](pcs.md) §2's family.
The accepted `N` are `K` whole multiples of `|C_0|`, so an accepted index is uniform on the shell,
which is the paper's sampler under its Lemmas 10.1 and 10.2 with denominators `|C_0|`: no new
statement. A coordinate refuses its nonce with probability `2^−62.9` (`FAMILY_128`) or `2^−65.3`
(`FAMILY_64`), below `|C_0|/p³`, as a response out of its bounds does ([pcs.md](pcs.md) §7.2). The
rows check `N = k·|C_0| + 2^s·rank + signs` over the integers, the quotient `k` advised and held
below `K`, and `Σ C(c_k, k) = rank` on advised positions: 31 or 41 lookups of `RX_BINOMIAL` (§4.3),
the twos folded into the support's.

### 2.5 What a program cannot do

- **Branch or loop.** Ops run in order, op `i` at stamp `K·i`, fewer than `2^20` a call; what varies
  with a statement varies in which calls the driver makes.
- **Address by data**, but `READ`'s index into a block of values and `PICK`'s positions into a
  power block, each bounded. RAM addresses are `dp` plus a field, or a field.
- **Read what is not yet written.** Every operand, port and state an op reads was written by an
  earlier op of its program (§3.3), so a value is a function of the call's inputs.
- **Touch a RAM word twice in a call.** Every access is at the call's one timestamp
  ([precompiles.md](precompiles.md) §6.4): state a call keeps for a later one goes to fresh words.

## 3. The program

### 3.1 The section `.apogee.rx`

```text
.apogee.rx    u32 m, then m programs, each u32 n and n records, little-endian
record        7 × u64: the family (29, 30 or 31), then the op's fields in its table's order
              (§3.2), each a canonical Fp, the unused ones 0
```

An op's **rpc** is its record's index in the section, the programs concatenated. `loader::load_elf`
reads the section by its name, as it reads the declarations ([program.md](program.md) §3), into
`ProgramImage::rx`, the programs in order, each its records, and refuses one that is not `PROGBITS`
holding exactly whole programs of such records (`MalformedRx`): a record whose family is not one of
the three, a field at or above `p`, or a nonzero seventh `u64` in an `RX_CHAL` record, which its
table has no column for, is not one. It is not a loaded segment: no op word is in RAM. The guest SDK writes it from
`const` programs (`guest_sdk::rx_programs!`), and its linker script keeps it and makes it not
allocated (`INFO`), in no segment. An image
declaring `RX_RUN` without it has empty program tables; one with it that does not declare `RX_RUN`
is refused (`UndeclaredRx`), `m = 0` included. The image's wire form carries the programs, and its
reader re-checks every record and that an image holding a program declares `RX_RUN`
([program.md](program.md) §3).

### 3.2 The tables

Each of `RX_IO`, `RX_ARITH` and `RX_CHAL` has a **program table**, its ops' tuples ascending by rpc
at the family's height and `Fp::MINUS_ONE` in every column below them, as a decoded table
([program.md](program.md) §5):

```text
RX_IO      (rpc, mask_a, mask_b, base, prev, ka, kb)
RX_ARITH   (rpc, mask, da, db, dc, k0, k1)
RX_CHAL    (rpc, mask, d, kb, w, i)
```

The table is the family's first setup columns and the `DECODER` channel's table (§4.3); `RX_CHAL`'s
next four are the binomial table (§4.3); `RX_ROUNDS` has none. `program::lookup_tuple` names the
columns and `program::rx::program_table` builds them from the image's records, a record's fields
after its family being its row's after the rpc. Akita commits them under the family's
opening schedule and identity digests the commitments ([program.md](program.md) §8), so an identity
binds every op of every program, and the opening of each shard ties the table its rows read to it.
Derivation fails (`RxTableTooShort`) where a family has as many ops as its height or more: a table
keeps at least one `−1` row, the neutral tuple a padding row's and the frame row's `DECODER` lookups
need ([lookup.md](lookup.md) §4), as a decoded table does. Each rpc is one family's: a row of one
table and of no other.

### 3.3 What derivation refuses

`program::rx_check` refuses a program (`RxProgram`), each rule within the program's own records,
where:

1. a mask or a field is not one of its family's forms (§5.2–§5.4);
2. a read is not of something an earlier op of the program wrote: an `RX_ARITH` operand an op uses
   at an offset naming no earlier `RX_ARITH` op, an unused one at an offset other than 0, `INV`'s
   `b` at an offset other than 0, a `READ` block not `len` earlier `RX_ARITH` ops; a port read that
   exactly one earlier op does not write, a port written that exactly one later op does not read; an
   `rd` naming no earlier op with an output state, an output state that exactly one later op does
   not read, but a `CHECK`'s, which it reads itself; a `PICK`'s or `CHECK`'s store read naming no
   earlier `TABLE` block of its length (a `TABLE` op's reads, at offset 0, are unused);
3. a challenge is not §2.4's sequence: `kb = 7r` and `w = 2^kb` on its `r`-th `PICK`, the first
   marked `first`, `min(7, P − kb)` slots used of `P = 31` or `41` positions, one family and one
   power block throughout, and a `CHECK` of that family after the last.

They are what make each op mean what §2 says and a program's values functions of its inputs
(§6.2): a program breaking one is a wrong program, which a circuit cannot see, as an instruction
the decoder refuses is. A pairing rule 2 asks for, broken, leaves rows that do not balance instead.
Rule 3's one power block is defence in depth: `PICK`s over two blocks would sum powers of two
bases, which is no challenge's `c(α)`, and the circuit cannot see that, each `PICK` row reading the
block its own `d` names; the compiler emits no such program ([recursion.md](recursion.md) §6.3).

Within a program op `t` is at stamp `K·t`, and a distance `d` from op `t` names the op at `K·t − d`
in `Fp` where that is an earlier op's stamp, and none elsewhere. The ports are §4.2's: an `RX_IO`
op's lane slots and squeeze slots, a `TABLE`'s or `CHECK`'s lane slots 0 and 1, and a data
`CHECK`'s slot 2, which rule 2 asks exactly one earlier op to write. An `OUT` writes a lane slot
and an `IN` reads a lane or a squeeze slot, so one whose field reaches any other timestamp writes a
port no op reads, or reads one no op writes. The op an `rd` names is an `RX_IO`
op under `perm` or `keep`: a `CHECK`'s state is its own to read. A `PICK`'s block is its family's
powers, 128 or 64 entries, and a `CHECK`'s its root and nonce, two; a challenge's `PICK`s read one
power block where each names the stamp its first's starts at. Derivation runs `rx_check` on
an image declaring `RX_RUN`, before the program tables, and refuses with the first program's
lowest rule broken, at the lowest rpc breaking it: `RxProgram { rpc, rule, refusal }`, the clause a
`program::rx::RxRefusal`.

## 4. The call

### 4.1 The frame

`constants::delegation::rx`, four words, each read and written back:

```text
word 0   PROG    rpc_0, the rpc of op 0
word 1   COUNT   n, 0 ≤ n < 2^20
word 2   DATA    dp, the data pointer
word 3   ZERO    0
```

**The caller owes** `COUNT` below `2^20`, `ZERO` 0, and ops `rpc_0 … rpc_0 + n − 1` the circuits
can prove: each in a table; each read written by an earlier op of the call, and each port, sum and
output state written read once (§6.2, §6.3); `INV` of a nonzero value; `RANGE`, `SPLIT` and
`READ` within their bounds; every `ASSERT` true; each challenge's coordinate accepting its nonce,
its `PICK`s, of its `CHECK`'s family, taking the member that coordinate draws position by position
in increasing order, and its `CHECK` reading the sums they leave (§2.4, §5.4); every RAM lane an
op accesses word-aligned, and canonical where it loads one; no RAM word, the frame's included,
accessed twice.
`Machine::rx_run` refuses any other call as `EmuError::DelegationFrame` and a word no load could
read as `OutOfBounds`, and none has a witness. It reads a mask only as far as running its op
needs: a mask outside its family's packing or kinds, or an `RX_IO` op naming two states, two
outputs or two sources for one lane, it refuses as `DelegationFrame` too, and the rest of the
forms (§3.3) are derivation's. A challenge's `PICK`s run before its `CHECK`, so its first `PICK`
draws the member: the first op after that `PICK` which is not one of the challenge's later `PICK`s
is the `CHECK` ending it, and `pcs_verify::sample::Shell` draws from that `CHECK`'s root, nonce
and coordinate as a native verifier does (§9): its `i`, or in the data mode the lane at its slot 2,
which an `OUT1` wrote before the challenge's first `PICK`, its ops being consecutive (§2.4, §5.4).
Each `PICK` takes its slots' positions, signs and
twos from the member, and the `CHECK`, permuting for itself, draws it again from the lanes it reads
and holds its sums to it.
The frame lies below `ADVICE_ORIGIN` ([precompiles.md](precompiles.md) §1); the lanes an op names
may lie anywhere a load reaches, the advice included: a proof's lanes are absorbed where they lie.
`n = 0` runs nothing. A call writes nothing into its frame: what it computes, it stores.

### 4.2 The spaces `RX` and `RX_CONTROL`

A tuple is `(RX, call, ts, x, y)`, or `(RX_CONTROL, call, ts, x, y)` for a control, `call` the
request's cycle. Op `i` owns the timestamps `[K·i, K·(i + 1))` of both, boundaries of sixteen slots
from `K·i`:

| timestamp | tuple | written by | read by |
| --- | --- | --- | --- |
| `K·i`, in `RX_CONTROL` | the control entering op `i`: `(rpc, dp)` | op `i − 1`'s row, the frame row for `i = 0` | op `i`'s row, the frame row for `i = n` |
| `K·i + q`, `1 ≤ q ≤ 4` | a challenge's sums entering op `i` (§5.4) | the `PICK` op `i − 1` | the `PICK` op `i` but a first, the `CHECK` op `i` |
| `K·i + 8 + j`, `j < 8` | lane slot `j`: `(lane, 0)` | op `i` (`pout`, `CHECK`) or an `OUT` op | op `i` (`pin`, `TABLE`, a data `CHECK`'s slot 2) or an `IN` op |
| `K·i + 16 + m`, `m < 8` | boundary 1: the permutation input `u = M_E·Y`, pair `m` | op `i` (`perm`, `CHECK`) | `RX_ROUNDS` row 0 of op `i` |
| `K·i + 16b + m`, `2 ≤ b ≤ 15` | boundary `b`: a round state | `RX_ROUNDS` row `b − 2` | `RX_ROUNDS` row `b − 1` |
| `K·i + 256 + m` | op `i`'s output state, pair `m` | `RX_ROUNDS` row 14, or op `i` (`keep`) | the op whose `prev` names op `i`, or the `CHECK` op `i` (pairs 0 and 1) |
| `K·i + 272 + j`, `j < 8` | squeezed lane `j`: `(X_j, 0)` | op `i` (`sq`) | an `IN` op |

Every other tuple is in `RX`. No op row bounds its stamp, as `MPT_NODES` does
([precompiles.md](precompiles.md) §6.5): the controls are a space of their own instead, so a
control meets only controls whatever stamp a row claims, and §6.1 then pins every op row's stamp.
As in [precompiles.md](precompiles.md) §3 the call is the address and its place the timestamp, so
two calls' tuples differ wherever their cycles do. An op's stamp is below `K·2^20 = 2^29` and a
slot below `280 < K`, so a timestamp is one op and one slot (§6.1, §6.3).

### 4.3 The channels

| channel | id | kind | table | width | gating |
| --- | --- | --- | --- | --- | --- |
| `DECODER` | 3 | table, committed | an RX family's program table (§3.2) | 7; 6 in `RX_CHAL` | `MinusOne` |
| `RX_VALUE` | 5 | table, **witness** | the family's own `(stamp, call, v.c0, v.c1)`, one entry a row | 4 | `NoOffset` |
| `RX_BINOMIAL` | 6 | table, committed | `RX_CHAL`'s setup columns 7–10, `(key, b0, b1, b2)` | 4 | `NoOffset` |

`DECODER` is [lookup.md](lookup.md) §10's argument with an op's rpc for the pc: the key is the
control's rpc (§5.1), the rest the row's fields, the selector its liveness, and a padding row looks
up the `−1` row every table holds below its ops.

`RX_VALUE` is the one channel whose table a prover writes: entry `y` is row `y`'s defined value
under its key. A lookup's tuple is `(stamp − d + K·x, call, r.c0, r.c1)`. What makes it sound is
not the identity but §6.2: one live row a key, and a padding row's `call` 0, which no live key has.
A padding row's lookups and its entry are all zeros, so its reads find the neutral tuple
`(0, 0, 0, 0)` in its own entry.

`RX_BINOMIAL`'s table, `program::binomial_table`, row 0 all zero, the neutral entry no key is:

```text
key = tag + 4k + 2^8·c + 2^30·j      e′ = b0 + 2^32·b1 + 2^64·b2, b0 and b1 below 2^32
tag 1, FAMILY_128   k ∈ [1, 31], c ∈ [0, 128), j = 0:        e = C(c, k)                               e′ = e, below 2^98.3
tag 2, FAMILY_64    k ∈ [1, 41], c ∈ [0, 64), j ∈ [0, 10]:   e = C(41,10)·C(c, k) + [j ≥ 1]·C(k − 1, j)   e′ = 2^9·e, below 2^98.8
```

3,968 and 28,864 entries and the zero row, 32,833 rows, the entries from row 1 ascending by key, at
`RX_CHAL`'s height and zero past them.
`j` is the count of twos through position `k` where `k` is a two and 0 where it is not, so one
lookup gives a position's share of both levels of §2.4. `e′` is `e` at `2^(s+δ−32)`, `δ` 1 for
`FAMILY_128` and 0 for `FAMILY_64`, the scale at which the `CHECK` holds its identity (§5.4): there
`2^s·e`, doubled for `FAMILY_128`, is `2^32·e′`, so a rank's pieces enter at the identity's digits 1,
2 and 3 whole, and a challenge's sum of each, below `2^41`, never needs splitting.

`RX_VALUE`'s and `RX_BINOMIAL`'s tuples are wider than one column, as `DECODER`'s are, so each
adds to [lookup.md](lookup.md) §12.1's `β` term, which counts a table's distinct rows: `RX_CHAL`'s
is `8·2^n + 3·32,833` over `|Fp2|` at `2^n`, `2^−105.0` at `2^20` and `2^−103.0` at `2^22`, below
its `g` term at either. **`RX_CHAL` is capped at `2^20`** (`family::RX_CHAL_MAX_HEIGHT`):
`family_circuit` builds it at no greater height, so a key naming `RX_CHAL` above it fails to load
([proof.md](proof.md) §7). The cap was set while that term counted pairs, under which `RX_CHAL`'s
7 and 7 lookups a row made it `2^−78.4` a shard at `2^22`, past the `2^−79` a channel kept. No
soundness figure needs it now, and nothing else in the circuit depends on its height. It stays
because it costs nothing and keeps a margin:

- a call runs fewer than `2^20` ops (§2.1), so its `RX_CHAL` rows, which fill one shard (§7),
  always fit one at the cap, and a node's are far fewer, six or seven a challenge; a class whose
  batches' challenges need it is at it ([orchestration.md](orchestration.md) §1,
  [recursion.md](recursion.md) §6.4);
- under the pairs count, the fallback should [lookup.md](lookup.md) §12.1's argument not survive
  its review, it keeps `RX_CHAL` at `2^−82.4` a shard, within that count's `2^−79`.

## 5. The circuits

On `delegation::Builder`, with [precompiles.md](precompiles.md) §1's conventions: every column a
tuple names and every leaf's mask is an `M` column, every mask boolean ([memory.md](memory.md) §8);
every constant in a gate rides `live` or a mask, so the all-zero row satisfies every gate; every
range obligation is under `live`, a row that does not use one filling it with an in-range value.

### 5.1 What every op row shares

```text
control    read  (RX_CONTROL, call, stamp, rpc, dp)    write (RX_CONTROL, call, stamp + K, rpc + 1, dp)
program    DECODER (rpc, fields…)                  the fields the row's own columns
mask       mask − mask·live;  mask = Σ_b 2^b·bit_b, each bit boolean
```

The control and the lookup are under `live`, in `RX_IO` under `op`, its frame row being no op.
Off a live row a mask is 0 and so is every bit, every leaf's mask with them: the `−1` the
`DECODER` lookup answers there constrains nothing. On a live row the bits are the table's, a form
§3.3 admits, which is what makes a kind one-hot ([lookup.md](lookup.md) §10). A bit's position is
`constants::delegation::rx`'s (`io`, `arith`, `chal`), and `program::rx` packs and reads the masks
(`IoMask`, `ArithKind`, `ChalMask`). `RX_ARITH` and `RX_CHAL` add the store:

```text
dead       call − call·live                        a padding row's key is not a live one
entry      RX_VALUE table (stamp, call, v.c0, v.c1), multiplicity mult_rx_value
```

### 5.2 `RX_IO`

The frame row (`frame`) and the op rows (`op`) share one layout.

```text
M   live call stamp rpc dp frame op number addr last end state_at
    rts_w rv_w wv_w (w < 16)   V_j (j < 8)   X_k Y_k u_k (k < 16)
    acc_j pin_j pout_j sq_j (j < 8)   rd keep perm
W   mask_a mask_b base prev ka kb
    st_j xr_j xc_j ka_j kb_j ar_j ac_j (j < 8)   fresh abs   dpa
    g0_w g1_w h_w (w < 16)   inv_j top_j (j < 8)   cnt cnt_c0 room room_h16   mult_range16 mult_decoder
S   the program table (7)

mask_a = rd + 2·fresh + 4·perm + 8·keep + 16·abs + Σ_{j<4} 2^{5+11j}·L_j     mask_b = Σ_{j<4} 2^{11j}·L_{4+j}
L_j    = acc_j + 2·st_j + 4·pin_j + 8·xr_j + 16·xc_j + 32·ka_j + 64·kb_j + 128·ar_j + 256·ac_j
         + 512·pout_j + 1024·sq_j

kinds        frame − frame·live      op − live + frame, op boolean
frame_masks  frame·(mask_a − (2^5 + 2^16)),  frame·mask_b             the frame row: acc_0, acc_1
number       number − RX_RUN·frame
count        cnt − frame·rv_1, cnt < 2^20 (cnt_c0, its top scaled, the rest)
zero         frame·rv_3                                             the frame's ZERO is 0
last, end    last − K·rv_1        end − rv_0 − rv_1
room         room − (ADVICE_ORIGIN − 16)·frame + frame·addr, a word (room_h16)
addr_rule    op·(addr − base − dp + dpa)        dpa − abs·dp
state_rule   state_at − stamp + prev
word w       wv_w a word (h_w and the low halfword);  gap 4·call − live − rts_w ∈ [0, 2^38) (g0_w, g1_w)
             (acc_j − st_j)·(wv_w − rv_w), w ∈ {2j, 2j + 1}           a load writes back what it read
lane j       acc_j·(V_j − wv_{2j} − 2^32·wv_{2j+1})
             z_j = 3·0xFFFF·live − h_{2j} − (wv_{2j+1} − 2^16·h_{2j+1}) − h_{2j+1}
             z_j·top_j,  z_j·inv_j + top_j − live,  0xFFFF·live − 59·top_j − (wv_{2j} − 2^16·h_{2j}) ∈ [0, 2^16)
             xr_j·(V_j − X_j)   xc_j·(V_j − X_{8+j})   ka_j·(V_j − ka)   kb_j·(V_j − kb)
             Y_j − X_j − ar_j·(V_j − X_j)      Y_{8+j} − X_{8+j} − ac_j·(V_j − X_{8+j})
fresh        fresh·(X_k − IV_k), k < 16                  IV the transcript's initial state
u_rule       u_k − Σ_l M_E[k][l]·Y_l
read   anchor (DELEGATION, addr, call, number) under frame;   frame end (RX_CONTROL, call, last, end, rv_2) under frame
       control (RX_CONTROL, call, stamp, rpc, dp) under op;   state (RX, call, state_at + 256 + m, X_2m, X_2m+1) under rd
       port (RX, call, stamp + 8 + j, V_j, 0) under pin_j;   word w (RAM, addr + 4w, rts_w, rv_w) under acc_⌊w/2⌋
write  frame start (RX_CONTROL, call, 0, rv_0, rv_2) under frame;   control (RX_CONTROL, call, stamp + K, rpc + 1, dp) under op
       output (RX, call, stamp + 256 + m, Y_2m, Y_2m+1) under keep, (RX, call, stamp + 16 + m, u_2m, u_2m+1) under perm
       port (RX, call, stamp + 8 + j, V_j, 0) under pout_j;   squeeze (RX, call, stamp + 272 + j, X_j, 0) under sq_j
       word w (RAM, addr + 4w, 4·call, wv_w) under acc_⌊w/2⌋
lookup DECODER (rpc, mask_a, mask_b, base, prev, ka, kb) under op
```

**Forms**, an op row's: at most one of `fresh` and `rd`; at most one of `perm` and `keep`, either
only with `fresh` or `rd`; `prev` 0 without `rd`; `sq` only with `fresh` or `rd`; a lane's source
at most one of a load (`acc` without `st`), `pin`, `xr`, `xc`, `ka_j` and `kb_j`, with `xr` and
`xc` only with `fresh` or `rd`; `st` only with `acc` and a source other than a load; `ar`, `ac` and
`pout` only with a source, `pout` not with `pin`. The frame row's form is `frame_masks`'.

`prev` is the stamp distance to the op whose output state this one reads, so `state_at + 256` is
that op's boundary 16. The anchor pairs the frame row with its request ([precompiles.md](precompiles.md)
§2), its `addr` the request's `a0` and its `call` the request's cycle; the frame is its lanes 0 and 1,
`PROG` and `COUNT`, `DATA` and `ZERO`, read and written back, `ZERO` held to 0 (`zero`) so that a
frame `Machine::rx_run` refuses has no witness (§4.1). Every word an op accesses is held to
a word and every lane to a canonical lane, as `POSEIDON2` holds its output ([precompiles.md](precompiles.md)
§3.1), so the lane `V_j` is what its two words are to every reader, and a store writes a lane's own
words. A masked-off word still owes its gap, where the fill writes the chunks of `4·call − live`, the gap at `rts_w = 0`. 293
committed columns (151 `M`, 135 `W`, 7 `S`), 109 obligations (the `RANGE16` tree at 128 leaves, 18
free), 35 and 50 leaves: 85 tuples a row, the most of any family, which [memory.md](memory.md)
§4.2 counts for every row of a statement.

### 5.3 `RX_ARITH`

```text
M   live call stamp rpc dp o0 o1 a0 a1 port_at pin pout in2 out2
W   mask da db dc k0 k1
    const add sub mul muladd inv eq zero range split read in1 out1       the kind bits but in2, out2
    b0 b1 c0 c1 p0 p1   rl rh rt ko idx   mult_range16 mult_decoder mult_rx_value
S   the program table (7)

mask = const + 2·add + 4·sub + 8·mul + 16·muladd + 32·inv + 64·eq + 128·zero + 256·range
       + 512·split + 1024·read + 2048·in1 + 4096·in2 + 8192·out1 + 16384·out2

ports      pin − in1 − in2      pout − out1 − out2      port_at − stamp + k0       each mask boolean
product    p0 − a0·b0 − 2·a1·b1      p1 − a0·b1 − a1·b0                           p = a·b, every row
const      const·(o − k)                                k = (k0, k1)
add, sub   add·(o − a − b)      sub·(o − a + b)
mul        mul·(o − p)          muladd·(o − p − c)
inv        inv·(p − 1)                                  b is o: a·o = 1
assert     eq·(a − b), eq·(o − a)      zero·a, zero·o
range      range·(o − a), range·a1
split      split·o1, split·a1
read       read·(o − b), read·a1, idx − read·a0
bound      (range + split)·(rl + 2^16·rh − a0 + ko)     ko − k0·o0      rt − k1·rh
           read·(rl − k0 + 1 + a0),  read·(rh − a0)
in, out    in1·o1      out1·(o − a), out1·a1, out2·(o − a)
read   control;   port (RX, call, port_at, o0, 0) under pin, (RX, call, port_at + 1, o1, 0) under in2
write  control;   port (RX, call, port_at, a0, 0) under pout, (RX, call, port_at + 1, a1, 0) under out2
lookup DECODER (rpc, mask, da, db, dc, k0, k1);   RX_VALUE (stamp − da, call, a0, a1),
       (stamp − db + K·idx, call, b0, b1), (stamp − dc, call, c0, c1), all three under live;
       RANGE16 rl, rh, rt
```

**Forms**: one kind; `CONST` any `k`; `RANGE` `k0 = 0` and `SPLIT` `k0 = 2^s`, both
`k1 = 2^(32−s)` with `16 ≤ s ≤ 32`; `READ` `1 ≤ k0 ≤ 2^16` and `k1 = 0`; a port op `k0` its offset
and `k1 = 0`; every other op `k0 = k1 = 0`. Each `Fp2` rule is two gates, one a coordinate. The
bound is one gadget: `rl` and `rh` halfwords and `rt = k1·rh` one more, so `RANGE` and `SPLIT`
bound `rl + 2^16·rh`, `a0` or `a0 − 2^s·o0`, below `2^s` (`rh < 2^(s−16)` by `rt`, the direct bound
beside it as the copower rule asks, [lookup.md](lookup.md) §11), and `READ` puts `len − 1 − idx` and
`idx` in the two halfwords with `k1 = 0`. 54 committed columns (14 `M`, 33 `W`, 7 `S`), 3 obligations, 3 and 3 leaves.

### 5.4 `RX_CHAL`

```text
M   live call stamp rpc dp v0 v1
    ai.acc0 ai.acc1 ai.s0 ai.s1 ai.s2 ai.sb ai.last ai.j      ao.* the same eight
    u_k (k < 16)   l0 l1 l2 l3   ic   table pick check rdacc dyn
W   mask d kb w i   first fam64 k128 k64 bin_q (q < 7)
    c_q sg_q t_q tj_q P_q0 P_q1 m_q b0_q b1_q b2_q (q < 7)
    x_0 … x_28   inv_j top_j (j < 3)   inv_k
    mult_range16 mult_decoder mult_rx_value mult_rx_binomial
S   the program table (6), the binomial table (4)

mask = table + 2·pick + 4·k128 + 8·k64 + 16·first + 32·fam64 + Σ_q 2^{6+q}·bin_q + 2^13·dyn
kinds      check − k128 − k64      rdacc − pick + first − check                each boolean
store      entry (stamp, call, v0, v1);   reads (stamp − d + K·c_q, call, P_q0, P_q1), q < 7, under live
TABLE      read (RX, call, stamp + 8, v0, 0), (RX, call, stamp + 9, v1, 0) under table

PICK, slot q, position k = kb + q + 1:
  order      bin_q·(x_q − c_q + c_{q−1} + 1)           c_{−1} = ai.last; x_q ∈ [0, 2^16)
  unused     (pick − bin_q)·sg_q, (pick − bin_q)·t_q, (pick − bin_q)·b{r}_q, r < 3
  twos       tj_q − t_q·(ai.j + Σ_{r≤q} t_r)            sg_q, t_q boolean
  weight     m_q − t_q + 2·sg_q + 2·sg_q·t_q − bin_q    m_q = (1 − 2·sg_q)(1 + t_q) used, 0 not
  binomial   RX_BINOMIAL (1 + fam64 + 4·(kb + q + 1) + 2^8·c_q + 2^30·tj_q, b0_q, b1_q, b2_q) under bin_q
first      first·ai.acc0, first·ai.acc1, first·ai.s{r} (r < 3), first·ai.sb, first·(ai.last + 1), first·ai.j
sums       ao.acc − ai.acc − Σ_q m_q·P_q      ao.s{r} − ai.s{r} − Σ_q b{r}_q (r < 3)
           ao.sb − ai.sb − w·Σ_q 2^q·sg_q      ao.last − c_6      ao.j − ai.j − Σ_q t_q
read       (RX, call, stamp + 1, ai.acc0, ai.acc1), (+2, ai.s0, ai.s1), (+3, ai.s2, ai.sb), (+4, ai.last, ai.j) under rdacc
write      (RX, call, stamp + K + 1, ao.acc0, ao.acc1), … the same four under pick

CHECK:
  seed       check·c_0, check·(c_1 − 1)                 slot 0 reads root, slot 1 (nonce, 0)
             check·(u_k − M_E[k][0]·P_00 − M_E[k][1]·P_01 − M_E[k][2]·P_10 − M_E[k][3]·(i + ic) − 2·M_E[k][5])
  coordinate ic − ic·dyn;   read (RX, call, stamp + 10, ic, 0) under dyn          the data mode's, 0 else
  send       (RX, call, stamp + 16 + m, u_2m, u_2m+1), m < 8, under check
  receive    (RX, call, stamp + 256, l0, l1), (RX, call, stamp + 257, l2, l3) under check
  halves     check·(l_j − h_{2j} − 2^32·h_{2j+1}), j < 3:   h_{2j} = x_{4j} + 2^16·x_{4j+1},  h_{2j+1} = x_{4j+2} + 2^16·x_{4j+3}
  canonical  z_j = 3·0xFFFF·check − x_{4j+1} − x_{4j+2} − x_{4j+3}:  z_j·top_j,  z_j·inv_j + top_j − check,
             check·(x_{12+j} − 0xFFFF + 59·top_j + x_{4j}),  j < 3
  digits     ν_0 = h_0 − 59·h_2 + 3481·h_4 − ai.sb   ν_1 = h_1 − 59·h_3 + 3481·h_5   ν_2 = h_2 − 118·h_4
             ν_3 = h_3 − 118·h_5   ν_4 = h_4   ν_5 = h_5:   Σ_t 2^{32t}·ν_t = l0 + p·l1 + p²·l2 − ai.sb
  quotient   k = Σ_{i<4} 2^{16i}·κ_i, κ_i = x_{15+i}:   π_u = Σ_{i+j=2u} κ_i·g_j + 2^16·Σ_{i+j=2u+1} κ_i·g_j,  u < 5
             g_j = k128·G128_j + k64·G64_j, j < 7, the halfwords, low first, of G = 2^(s+δ−32)·B:
             G128 = 37760 14096 3849 41903 22637 10054 6      G64 = 0 17368 2524 61614 60991 4127 1
  carries    y_t = x_{19+2t} + 2^16·x_{20+2t} − 2^31, t < 5;   y_{−1} = y_5 = 0
  digit t    (check + k128)·ν_t − π_{t−1} − check·(ai.s_{t−1} − y_{t−1} + 2^32·y_t),  t < 6
             π_{−1} = 0, and ai.s_{t−1} only for 1 ≤ t ≤ 3
  below      (k − K128·k128 − K64·k64)·inv_k − check       K128, K64 §2.4's K
  twos       k128·ai.j,  k64·(ai.j − 10)
  out        (RX, call, stamp + 8, ai.acc0, 0), (RX, call, stamp + 9, ai.acc1, 0) under check
lookup     DECODER (rpc, mask, d, kb, w, i);   RANGE16 x_0 … x_28
```

**Forms**: one of `table`, `pick`, `k128` and `k64`; `first`, `fam64` and the `bin_q` only with
`pick`, the used slots `0 … u − 1`; `dyn` only with `k128` or `k64`; a `TABLE`'s `d`, `kb`, `w`
and `i` 0; a `PICK`'s `kb = 7r`, `w = 2^kb`, `d` its power block's distance and `i` 0; a `CHECK`'s
`d` its root's distance and `kb = w = 0`, and either `i` the coordinate, the **constant mode**, or
`dyn` and `i = 0`, the **data mode**.

The 29 obligations are shared: a `PICK` row's `x_q`, `q < 7`, are its positions' gaps, a `CHECK`
row's `x_0 … x_11` the halfwords of `l0`, `l1` and `l2`, `x_12 … x_14` their canonical bounds,
`x_15 … x_18` the quotient's halfwords and `x_19 … x_28` the five carries'. The `ν_t` are the
signed radix-`2^32` digits of `N − sb` through the lanes' words, `p = 2^64 − 59` and
`p² = 2^128 − 118·2^64 + 3481`, and the identity is held at `2^δ·N`, `δ` 1 for `FAMILY_128` and 0
for `FAMILY_64`, the factor `check + k128`: then `2^δ·|C_0|` is `2^32·G`, so the quotient's product
`Σ_u 2^{32u}·π_u = k·G` enters at digit 1, as the rank's pieces do (§4.3). `l3`, lane 3, is
received only to balance its pair. The store's reads are on every row, so no live row looks up the
neutral tuple: a `TABLE` row reads its own entry (`d = 0`, `c_q = 0`), an unused slot any entry,
and `m_q = 0` keeps it out of the sum.

**The data mode.** A `CHECK` under `dyn` takes its coordinate from its lane slot 2, the port
`stamp + 10`, which exactly one earlier op of its program writes (§3.3, rule 2): an `OUT1` of the
coordinate the program computed, before the challenge's first `PICK`, the challenge's ops being
consecutive (§2.4). The seed's lane 3 is `i + ic`. Under `dyn` the form makes `i` 0 and the read
makes `ic` the port's lane; in the constant mode the gate `ic − ic·dyn` makes `ic` 0 and the lane
is `i`, so a program that writes no port draws at its constants alone. `ic` is a lane in the
field, as `i` is, and the stream permutes it as it lies: it owes no bound. `dyn` masks a tuple and
`ic` is one's value, so both are `M` columns, `dyn` a leaf's mask with its own `m − m·m` gate as
`table`, `pick`, `check` and `rdacc` are ([memory.md](memory.md) §8). 185 committed columns (49
`M`, 126 `W`, 10 `S`), 29 obligations, 7 `RX_VALUE` and 7 `RX_BINOMIAL` lookups, 10 and 15
leaves: 25 tuples a row.

### 5.5 `RX_ROUNDS`

`constraints::poseidon2::rounds` keyed for RX ([precompiles.md](precompiles.md) §3.2, §6.5):
sixteen rows a permutation, row `k` reading boundary `k + 1` of the permuting op `i`, its stamp
`K·i + 16(k + 1)` with `i` bounded below `2^20`, and writing boundary `k + 2`; row 15 idle. Row
14 writes the output at `K·i + 256 + m`: pairs 0 and 1 always, pairs 2–7 under `keep`.

```text
M   live cycle stamp s0 … s15 o0 … o15 keep narrow      W   row0 … row14 ext int y y_sq y_cube op_c0 mult_range16
op          (stamp − Σ_k 16(k + 1)·row_k)/K ∈ [0, 2^20)
keep_rule   keep − live + narrow      narrow − narrow·row14,  narrow boolean
read        (RX, cycle, stamp + m, s_2m, s_2m+1), m < 8
write       (RX, cycle, stamp + 16 + m, o_2m, o_2m+1): m ≤ 1 under live, m ≥ 2 under keep
```

`narrow` is the prover's: an `RX_IO` op's next op reads all eight pairs and a `CHECK` pairs 0 and 1,
and only the choice that matches balances (§6.3). 104 committed columns, 3 obligations, 8 and 8
leaves; at `2^16`, 4,096 permutations a shard.

## 6. Why the rows are the program

Each space's reads and writes are equal multisets: nothing initializes either and no final reads
it. Once §6.1 has pinned the op rows, every timestamp is an integer below `2^29 + 280`, far below
`p`.

### 6.1 One row an op

Fix an address `A` and let `N_t` count the op rows, of all three families, of call `A` and stamp
`t`. `RX_CONTROL` holds the controls alone (§4.2), so at `(A, t)` its writes are the frame row's
start, at `t = 0`, and the `N_{t−K}` rows before, and its reads the frame row's end, at `t = K·n`,
and the `N_t` rows at `t`. So `N_t = N_{t−K} + [t = 0] − [t = K·n]` on the timestamps alone,
whatever stamp a row claims: no op row bounds its own. A frame row is its anchor's, one a
requesting cycle ([precompiles.md](precompiles.md) §2): at any other `A` the counts are constant
along `t, t + K, …`, an orbit of `p` points, and fewer than `p` rows exist, so they are 0. At a
call's cycle, with `n < 2^20`, `N_t = 1` on `K·i`, `i < n`, and 0 elsewhere. On the values, the row
at `K·i` reads what the one at `K·(i − 1)` wrote: its `rpc` is `rpc_0 + i` and its `dp` the frame's,
and the frame row's end reads `rpc_0 + n`. So there is exactly one row an op `i < n`, at stamp
`K·i`, its `call` the requesting cycle. Its `DECODER` lookup puts `(rpc_0 + i, fields)` in its own
family's table, which holds no rpc another table holds (§3.2): the row's family is the op's, and
its fields the op's fields. So every `RX` tuple an op row names lies at its op's slots, a timestamp
below `2^29 + 280` (§4.2), as a round row's does by its bound (§5.5). Were the controls in `RX`, a
row claiming another op's slot as its stamp could read its control from a port, a sum or a round
state of equal value, and this count would not hold.

### 6.2 Each key written once and read as often as the program says

*Written once.* An `RX_ARITH` or `RX_CHAL` live row's key `(stamp, call)` is its op's (§6.1): one
live row a key across every shard. A padding row's `call` is 0 (`dead`) and a live key's `call` is a
cycle, at least 1, so no padding entry answers a live read. A key's one entry is therefore its op's
value, and an `RX_VALUE` lookup, which proves its tuple a row of its shard's table
([lookup.md](lookup.md) §12), returns that value or has no row at all: a call whose rows of one
family sat in two shards could read nothing across them, which is why the executor keeps them in one
(§7).

*Read as often as the program says.* Every live row makes the reads its layout fixes, three in
`RX_ARITH` and seven in `RX_CHAL`, always, at the indices its fields give: an offset, `READ`'s `idx`
or a `PICK`'s `c_q`, each bounded by its row (§5.3, §5.4). The multiplicity column only balances
them and needs no check ([lookup.md](lookup.md) §7). An operand a rule names is therefore the value
the program's op at that stamp defined, and an unused one, read at offset 0, is named by no rule.

*Functions of the inputs.* Derivation puts every read after its write (§3.3), so by induction on
stamps each value is the program's function of what the call reads: its RAM lanes, its states,
and the advised values, which their rows fix: `INV`'s by `a·o = 1`, `SPLIT`'s by its bound and the
later one the program owes, a `PICK`'s positions by §6.5.

*Ports.* A port's timestamp is its op's slot, given by a field or the op's own stamp, so every port
tuple is the one write and the one read the program pairs (§3.3, rule 2); a port nobody reads, or
two writes of one, leaves the space unbalanced.

### 6.3 The sponge rows are one permutation

*The rounds.* As in [precompiles.md](precompiles.md) §3.3: boundary 1 of op `i` is written only by
op `i`'s row under `perm` or `check`, and read only by row-0 rows of `RX_ROUNDS`, a round row's
boundary pinned by its one-hot kind, which also chooses its constants, and its op by its bound, so a
round row's slots `[16, 264)` meet no sum or port. Row-0 rows read one of each pair of one
boundary, so there is exactly one, reading `u`; by induction on the boundary, one row `k` for each
`k ≤ 14`, reading what row `k − 1` wrote. Row 14 writes the output at `K·i + 256`: all eight pairs
for an `RX_IO` op, whose next op reads them, pairs 0 and 1 for a `CHECK`, which reads them; `narrow` set
the other way leaves pairs unread or reads unwritten. There is no chain without its op: one would
start at a boundary-1 read no row wrote.

*The duplex.* An op's `X` under `rd` is the eight pairs at boundary 16 of the op `prev` names, which
exactly one row wrote: that op's row 14 under `perm`, or that op itself under `keep`. So the call's
`RX_IO` ops compute the program's sponge: `X` the previous output or the initial state, `Y` its
overwrite, the output `P(Y)` or `Y`, `u = M_E·Y` being the permutation's first layer
([transcript.md](transcript.md) §1.2).

### 6.4 No row without its call

An op row reads a control tuple, and §6.1 counts none at an address without a frame row; a round row
reads a boundary, and §6.3 starts every chain at an op row; a frame row is its anchor's, and an
anchor its request's. So every row of the four families is a call's, and every tuple of the two
spaces a row's: the least control any of them reads was written by none.

### 6.5 What a call computes

*RAM.* An op row's RAM accesses are at `4·call`, `call` its frame row's cycle by §6.1, an integer
below `2^38`: each word is read at its last write and written at the call's timestamp, as any
delegation's ([memory.md](memory.md) §4.2). Each word is a word and each lane canonical (§5.2), so a
lane is its two words' value for every reader, and a store leaves words.

*The arithmetic.* Each `RX_ARITH` rule is a polynomial identity over `Fp2` at degree 2, the
product a column every row computes. The bounds hold over the integers: `rl + 2^16·rh < 2^32`, and
`a0 − 2^s·o0` lies in `[0, 2^s)` for one `o0` below `2^(63−s)`, where `2^s·o0` stays below `p`.
Below `2^(64−s)` an `a0 < 59` would split a second way, as `a0 + p`: a lane's high part needs the
lane's canonical bound, not a `RANGE` alone.

*The challenges.* A `PICK` row's used slot has `c_q` below `2^16` above its predecessor, the first
above `−1`, so `c_1 < c_2 < …`, all below `2^22`; with `tj ≤ 42` and `kb + q + 1 ≤ 42` its key is
below `2^36` and names one `(tag, k, c, j)`, and the table bounds `c` below 128 or 64 and `j` by 10.
`ai.j` counts the twos, so `tj` is the count through position `k` where `k` is a two, and the `j`-th
two's index `e_j = k − 1` is below 41 and increases with `k`. So `rank`, the entries' sum, is
`Σ_k C(c_k, k)` for `FAMILY_128` and `C(41,10)·Σ_k C(c_k, k) + Σ_j C(e_j, j)` with exactly ten twos
for `FAMILY_64`, below `B` by the combinatorial number system's `Σ_{k≤s} C(c_k, k) < C(c_s + 1, s)`
and `Σ_j C(e_j, j) < C(41, 10)`; and `sb = Σ_k sign_k·2^{k−1}` is below `2^s`, each `sign_k` a
boolean at its own power of two. The stream is the one the seed gate keys: the `CHECK`'s root and
nonce from its store, and its coordinate `i + ic`, the op's `i` in the constant mode, `ic` held to
0 there, and in the data mode `i` 0 by its form and `ic` the lane its port holds, the one write its
program's `OUT1` made (§6.2's ports). So the circuit proves the challenge at the coordinate the
program computed, whatever it is; that the program computes the right one is its compiler's, which
[recursion.md](recursion.md) §6.6's differential tests hold. The `CHECK` receives the stream's
lanes 0, 1 and 2 (§6.3) and splits each into canonical halfwords, so no lane `v < 59` reads as
`v + p`: the `ν_t` are the digits of `N − sb`, `N = l0 + p·l1 + p²·l2 < p³`. Each digit gate holds over the integers: its terms
but `2^32·y_t` are below `2^51` and that one below `2^63`. The six telescope to
`2^δ·(N − sb) = 2^32·(k·G + Σ_r 2^{32r}·s_r) = 2^δ·(k·|C_0| + 2^s·rank)`, so
`N = k·|C_0| + 2^s·rank + sb` with `2^s·rank + sb < |C_0|`: `k = ⌊N/|C_0|⌋`, at most `K` as
`N < p³`, and `below` refuses `K` itself, so `N` is accepted (§2.4) and `2^s·rank + sb` is its
index. The positions and twos are therefore §2.4's unranking of the index and the signs its low `s`
bits, none the prover's. The sum carried to `ai.acc` is `Σ_k (−1)^{sign_k}·m_k·α^{c_k}` with `α^c`
the store's entry `c` of the block, which the `CHECK` writes to its ports: `c(α)` of the member the
stream names.

## 7. The trace

A call is one `RX_IO` entry, its frame's four words, and one entry an op of the family its rpc
names, and one `RX_ROUNDS` entry a permuting op, `RX_IO` under `perm` or a `CHECK`. An `RX_IO` op's
entry is its lanes' sixteen words at `addr + 4w`, accessed at the call's timestamp after the
frame's, written back or stored, `Query::ABSENT` where not accessed, its base `addr`, as the
frame's is at the frame's address; the other entries hold no words, their base 0. Each entry
carries what its row starts from that none of its words gives, as an `MPT_NODES` op does
([precompiles.md](precompiles.md) §6.7), each value a canonical `Fp`, in this order
(`program::rx`'s `IoCarry`, `ArithCarry`, `ChalCarry` and `RoundsCarry`;
`program::delegation_carry` values an entry):

```text
RX_IO      28   i rpc dp op   X_0 … X_15   p_0 … p_7
RX_ARITH   11   i rpc dp   a0 a1 b0 b1 c0 c1   o0 o1
RX_CHAL    52   i rpc dp   ai.acc0 ai.acc1 ai.s0 ai.s1 ai.s2 ai.sb ai.last ai.j
                P_q0 P_q1 (q < 7)   c_q sg_q t_q (q < 7)   l0 l1 l2 l3   k   ic
RX_ROUNDS  18   i narrow   u_0 … u_15
```

An op's entry starts with its control: `i` its index in its call, so its stamp is `K·i`, and the
`rpc` and `dp` its row reads. An `RX_IO` entry's `op` is 1 for an op's and 0 for the frame's, which
carries nothing else; an op's `X` is the state it reads, zeros where it reads none, and `p_j` the
lane it reads at port `s + 8 + j` under `pin_j`, 0 elsewhere. An `RX_ARITH` op's port lanes are its
value (`IN`) or its `a` (`OUT`), so it carries its operands and its value alone. An `RX_CHAL` op
carries its sums in as its row holds them (a first `PICK`'s the start, `ai.last` −1, a `TABLE`'s
zeros), its reads (a `TABLE`'s each its own value), its slots' positions, signs and twos (a
`CHECK`'s slots 0 and 1 at positions 0 and 1, and all 0 in a slot a `PICK` leaves unused and in a
`CHECK`'s slots 2 to 6, each of which reads its block's entry 0), its lanes and quotient, a
`CHECK`'s and zeros elsewhere, and `ic`, the lane a data `CHECK` reads at its port and 0 elsewhere,
which the port's write gives the executor and none of the entry's words does. An `RX_ROUNDS` entry
carries its permuting
op's index, `narrow` (1 for a `CHECK`'s permutation, whose output the `CHECK` reads, pairs 0 and 1
only) and the permutation's input `u`.

**A call's `RX_ARITH` and `RX_CHAL` entries fill one shard of each.** Their reads are their store's,
one channel a shard, so the executor pushes a call's entries of either whole, flushing a buffer
first where they would not fit, and refuses a call with more than `h` of either: a call is the unit
of a store, as an entry is of a frame ([streaming.md](streaming.md) §4). Under a tracer
`Machine::rx_run` refuses it as `EmuError::DelegationCallTooLong`, naming the family, the call's
rows and the height, before the call's cycle is recorded. No derived config reaches it, an op
running once a call and a program table holding fewer ops than its height (§3.2), but the executor
does not lean on that. Those two families' shard counts are therefore the flushes, which the plan
replays over each call's entry counts, not `⌈rows/h⌉`: `CycleProfile::whole_calls` keeps them, a
call with none of the family's left out, `trace::whole_call_shards` is the replay, and an archived
buffer is cut by it over its calls, an entry's cycle naming its call (`trace::FrameSlice::shard`).
`program::whole_calls` names the two families. `RX_IO` and `RX_ROUNDS` entries may straddle shards,
their rows reading only tuples. `trace::TraceArchive` checks an `RX_IO` entry's words against the
log as a frame's, and refuses a whole-call buffer whose calls are out of cycle order or one above a
shard; `RX_ARITH`, `RX_CHAL` and `RX_ROUNDS` read no RAM (`program::reads_ram`).

## 8. Cells

Cells a row, a cell one committed or row-wise inner column entry, estimated from §5's columns,
obligations and leaves with the model that gives `MPT`, `MPT_NODES`, `MPT_ROUNDS` and `POSEIDON2`
their measured counts within 1%:

| | committed | channel trees | memory trees | cells a row | the design's |
| --- | --- | --- | --- | --- | --- |
| `RX_IO` | 293 | 516 | 254 | about 1,070 | 900 |
| `RX_ARITH` | 54 | 34 | 14 | about 110 | 120 |
| `RX_CHAL` | 185 | 192 | 62 | about 447 | 150 |
| `RX_ROUNDS` | 104 | 14 | 30 | about 155 | 132 |

| unit of verifier work | rows | cells | the design's |
| --- | --- | --- | --- |
| a permutation | 16 `RX_ROUNDS` and at most one `RX_IO` | about 3,570 | 3,000 |
| an `Fp2` operation, or a value through a port | one `RX_ARITH` | about 110 | 120 |
| a `FAMILY_128` challenge | six `RX_CHAL` and 16 `RX_ROUNDS` | about 5,160 | 3,300 |
| a `FAMILY_64` challenge | seven `RX_CHAL` and 16 `RX_ROUNDS` | about 5,610 | |

`RX_IO` is its 109 obligations' tree of 128 leaves and 85 tuples padded to 64 a side; `RX_CHAL`
pays seven slots and a `CHECK`'s 192-bit division on every row, its 29 obligations a tree of 32
leaves, in six rows a challenge where the recursion design had eight of four positions, and its
10 and 15 tuples padded to 16 a side, the data mode's read among them. A data-mode challenge adds
the `RX_ARITH` ops that compute its coordinate and its `OUT1`. At the recursion
design's estimates for the retired reference leaf, one batch of the old calibration workload's
block (about 33,400 permutations, 360,000 arithmetic rows and 6,000 challenges), these moved that
leaf by about 27 million cells, `+8%` of its 0.35 billion; a leaf of `K` supported shards is
measured with its frozen deployment instead ([orchestration.md](orchestration.md) §7.1,
[recursion.md](recursion.md) §6.4). The check of the stage that builds RX is a
hash-chain guest, one `RX_IO` op and one permutation a link: about 3,570 cells against 3,000.

## 9. Dependencies

- **R8.** `RX_CHAL`'s `PICK` and `CHECK` rows prove §2.4's sampler, which [pcs.md](pcs.md) §2
  holds with Akita-R and `pcs_verify::sample::Shell` draws natively, so they prove the challenge a
  native verifier draws, bit for bit (`crates/pcs-verify/tests/shell.rs` holds its constants to
  §2.4's and §5.4's, and a rank to its positions' `RX_BINOMIAL` entries, §4.3). The sampler is the
  paper's own (p. 86, under Lemmas 10.1 and 10.2), so it needs no statement of its own: C6 is
  withdrawn. A coordinate's member is the unranking of `N mod |C_0|`, `N` from lanes 0–2 of
  block 0, natively a 192-bit division by a constant, one permutation a coordinate where v2.0.0's
  partial Fisher–Yates shuffle took 8 or 11; and [pcs.md](pcs.md) §7.2's nonce search passes over
  a nonce at which any coordinate's `N` reaches `K·|C_0|`. These rows could not have checked that
  shuffle: its positions are read from an array every earlier draw swapped, and RX's stores are
  written once.
- **`SETUP_EVAL`**, family 33, waits for the Groth16 decision, and with it the building of the
  virtual table with challenge parameters and the sum over halving lists, `EqChallenges` and
  `TreeSum`, which [gkr.md](gkr.md) §2.1 and §3 specify for it.
