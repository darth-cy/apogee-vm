# Lookups

How a circuit's lookup obligations are proved: per shard, by one LogUp channel per table, each
summed by a fraction tree inside the circuit's own GKR pass and checked at its root.

## 1. What a channel claims

A **lookup** is `LookupExpr { name, channel, selector, tuple }`: a channel of
`constants::lookup_channel`, a committed `M`, `W` or `S` column as **selector**, and a tuple of
`Linear` expressions with literal coefficients over committed columns and the circuit's virtual
tables. It holds on a row where the selector is 0, or

- on a **range channel**, where its one expression's canonical integer is below `2^BITS[channel]`;
- on a **table channel**, where its tuple is a row of the channel's one table: 1 to
  `MAX_TUPLE = 7` expressions, the same number for every lookup of the channel. The table is
  committed columns of the circuit: setup columns, which identity binds, but `RX_VALUE`'s, four
  of the family's own `M` columns, a **witness table** the prover writes (§3).

[memory.md](memory.md) §7 is the convention range obligations follow. A **channel** discharges all
of a shard's lookups on it as one identity over the shard's rows `y`:

```text
Σ_y Σ_l 1/(E_l(y) + g)  −  Σ_y mult(y)/(T(y) + g)  =  0
```

`E_l(y)` is lookup `l`'s gated tuple (§4) and `T(y)` the table's row `y`, both compressed by `β`
(§5); `mult` is the channel's multiplicity column (§7). A range table is the one column
`[0, 2^BITS)`.

## 2. The challenges

| slot | `challenge_slot` | value |
| --- | --- | --- |
| 6 | `LOOKUP_G` | `g`, drawn |
| 7 | `LOOKUP_BETA` | `β`, drawn |
| 8–12 | `LOOKUP_BETA_2` … `LOOKUP_BETA_6` | `β^2` … `β^6`, derived |
| 13 | `LOOKUP_DECODER_NEUTRAL` | `g − Σ_{j<W} β^j`, derived; `W` the decoder tuple's width |

`g` and `β` are **shard-local**: the shard's transcript draws them, in that order under the tag
`LOOKUP_CHALLENGE` (20), right after the shard's seed and its witness commitment ([proof.md](proof.md) §4).
Every column a channel reads is fixed before either challenge exists: the shard's witness
commitment, multiplicities included, absorbed just before them, the `M` columns committed in the
global transcript the shard is seeded from, and the `S` columns bound by identity through the key
([proof.md](proof.md) §3). Without that order a prover could choose a column after `g` and `β`, and
`checker`'s `tests/logup.rs` rebalances a channel outright that way.

`β^0` is the literal 1, so a one-column tuple names no slot. A gate coefficient is one literal or
one slot ([gkr.md](gkr.md) §3), so each higher power is a slot of its own, computed by the verifier
and never read from a proof (`gkr_verify::insert_lookup_challenges`, which reads `W` off the
artifact's decoder lookup).

**Selectors are boolean**: `CircuitArtifact::validate` refuses a lookup whose selector no enforcing
gate of gate list 0 holds to `s − s·s = 0`. The selector multiplies the tuple inside the denominator
(§5), so a channel proves the gated tuple `s·(e + o) + n` is a table row, which is the obligation
only at `s ∈ {0, 1}`. At any other `s` a scaled tuple is looked up instead: on a range channel,
`s = t·e⁻¹` lands any nonzero `e` on any table value `t`.

## 3. Tables

| channel | id | kind | table, at row `y` | width | `table_vars` |
| --- | --- | --- | --- | --- | --- |
| `TIMESTAMP` | 0 | range | `V[range19]`: `y mod 2^19` | 1 | 19 |
| `RANGE16` | 1 | range | `V[range16]`: `y mod 2^16` | 1 | 16 |
| `GENERIC` | 2 | table, committed | the packed table (§9) | 4 | 0 |
| `DECODER` | 3 | table, committed | the family's decoded table (§10) | 7 or 6 | 0 |
| `RX_VALUE` | 5 | table, witness | the family's own `(stamp, call, value)` columns ([rx.md](rx.md) §4.3) | 4 | 0 |
| `RX_BINOMIAL` | 6 | table, committed | `RX_CHAL`'s binomial table ([rx.md](rx.md) §4.3) | 4 | 0 |

Channel 4 is retired, never to be reassigned. Channels 5 and 6 are RX's; `RX_VALUE`'s table is the
one a prover writes, sound by [rx.md](rx.md) §6.2 and not by identity.

A virtual table is a closed form of the row index, never committed: the verifier evaluates its
multilinear extension where the GKR pass ends (`gkr_verify::virtual_at_point`, [gkr.md](gkr.md) §2).
Each is a weighted sum of the row's bits.

`constraints::lookup::table_vars` is the fewest variables at which a table is complete: `BITS` for a
range channel, 0 for a table channel, whose columns are at the circuit's own height.
Below it a virtual table holds only part of its range, which costs completeness, not soundness.
`family_circuit` returns `None` below the largest `table_vars` of a family's channels, so a key
naming such a height fails to load ([proof.md](proof.md) §7). On the height menu
([program.md](program.md) §7) a family carrying `TIMESTAMP` is at `2^20` or more, and one carrying
`RANGE16` at `2^16` or more. The packed table needs `2^18` rows (§9), and every family that reads
it carries `TIMESTAMP`. `ADD_SUB_LUI_AUIPC` carries `TIMESTAMP` and reads the packed table at
`2^20` and above, and does neither at `2^16`, its compact form ([add-sub.md](add-sub.md) §6),
whose channels are `RANGE16` and `DECODER`. Above `table_vars` a table repeats, which §7 makes
harmless.

## 4. Gated keys

A lookup expression is evaluated on every row, so the selector sends a row whose key means nothing
to a **neutral** tuple, which is a real table row:

| gating | channels | gated position `j` | neutral tuple |
| --- | --- | --- | --- |
| `NoOffset` | `TIMESTAMP`, `RANGE16`, `RX_VALUE`, `RX_BINOMIAL` | `s·e_j` | all zero |
| `ZeroEntry` | `GENERIC` | `s·(e_0 + 1)`, then `s·e_j` | the all-zero `ZeroEntry` row |
| `MinusOne` | `DECODER` | `s·(e_j + 1) − 1` | −1 in every column, a padding row |

The `+ 1` keeps every real key of the packed table at 1 or above, so no real entry is the all-zero
tuple a switched-off row looks up. A range table needs no offset, 0 being in range, and one would
push `2^BITS − 1` out of it. Nor do RX's two: the binomial table's row 0 is all zero and no key
is 0, and a padding row's `RX_VALUE` entry is all zero, its own lookups' neutral tuple, and no
live key's `call` is 0 ([rx.md](rx.md) §4.3, §6.2). A decoded table has no all-zero
row, pc 0 being a valid pc, and its `MINUS_ONE` padding rows ([program.md](program.md) §5) are the
neutral entry.

**A channel proves membership and nothing more**, so what selects a sub-table must be fixed by
the family. A selected row whose tag expression is −1 gates to the `ZeroEntry`, which would answer
any lookup with zeros. Every generic lookup's tag is a literal or a linear form over kind bits under
a selector that is their sum, so on a live row, whose kind bits the decoder makes one-hot (§10), it
is one of §9's tags; the tag then bounds the key, each sub-table holding only its own range. The
decoder's key is §10's.

## 5. The denominator

With `s` the selector, `e_j = Σ_i c_{j,i}·x_{j,i} + k_j`, and §4's offset `o_j` (1 or 0) and
neutral value `n_j` (−1 or 0):

```text
E + g  =  Σ_j β^j·(s·(e_j + o_j) + n_j)  +  g
       =  Σ_j β^j·s·e_j  +  Σ_j β^j·o_j·s  +  (g + Σ_j β^j·n_j)
T + g  =  Σ_j β^j·t_j  +  g
```

`E + g` is one `Quadratic` (`constraints::lookup::row_denominator`): each term of `e_j` the product
`(β^j·c)·s·x`, each offset the linear term `β^j·o_j·s`, and the bracket the slot `LOOKUP_G` or, for
the decoder, `LOOKUP_DECODER_NEUTRAL`. `β^j·c` is one coefficient only where `β^0 = 1` makes it a
literal or `c = 1` makes it the slot, so position 0 takes any literal coefficients and constant and
every later position weights its columns by 1 with no constant. `T + g` is one `Linear` over the
table's columns (`table_denominator`).

## 6. The fraction tree

A channel's leaf level is `(num, den)` pairs of gate-list-0 columns,
`P = (L + 1).next_power_of_two()` of them for `L` lookups:

| leaf | `num` | `den` |
| --- | --- | --- |
| the table, first | `−mult` | `T + g` |
| each lookup, in artifact order | 1 | `E_l + g` |
| padding, up to `P` | 0 | 1 |

Row-wise gate lists add sibling pairs, `(n_a·d_b + n_b·d_a, d_a·d_b)`, until each row holds one
pair; a tree shallower than the circuit's deepest copies itself up. Then `trace_vars` halving lists
add the rows' pairs, `TreeCross` writing the numerator and `TreeProduct` the denominator
([gkr.md](gkr.md) §3). The circuit's outputs are the memory argument's read and write roots, then
each channel's `(num, den)` in the order of its channel specs (`crates/constraints/src/build.rs`).

A channel costs `4P − 2` inner columns to reduce a row, 2 more per copy-up layer and 2 per halving
list, and one committed column. `P` doubles each time `L` reaches a power of two.

The padding clause ([gkr.md](gkr.md) §4) asks a padding row to feed 1 into every product tree. A
fraction tree is exempt: its identity is `(0, 1)`, and a padding row is not idle in a channel but
looks up the neutral tuple, which the multiplicity counts. `checker::check_padding_identity` exempts
every column a `TreeCross` reads.

## 7. Multiplicities

Each channel has one multiplicity column, a committed `W` column; a circuit's are its last `W`
columns, in channel order. Row `t` counts the (row, lookup) pairs of the shard whose gated tuple is
table row `t`'s, switched-off rows included. A tuple at several table rows is credited to the
lowest; every other copy holds 0 and contributes `0/(T + g)`. The count is over raw gated tuples,
the column committed before `g` and `β` exist (§2; `trace::build_multiplicities`, which refuses a
tuple no table row holds: the honest prover cannot balance it).

No gate or range check constrains the column, and soundness needs none. If a gated tuple `v` is in
no table row, the left side of §1's identity, as a rational function of `g`, has a pole at `−v`
whose residue is the number of lookups producing `v`: a positive integer below `p`, whatever the
column holds.

## 8. The root check

```text
accept  iff  num = 0  and  den ≠ 0
```

on each channel's root pair, at step 9 of [proof.md](proof.md) §6 (`gkr_verify::channel_holds`); a
failure is `VerifyError::Lookup { channel }`. The GKR pass absorbs the pair before its first
challenge and proves it ([gkr.md](gkr.md) §5). `den` is the product of every leaf denominator, and
`num = 0` means the sum vanishes only where `den ≠ 0`: one leaf `(0, 0)` — a table row whose
`T + g` vanishes, counted 0 — makes the root `(0, 0)` whatever the other leaves hold. With `g`
drawn after the columns (§2) that has probability at most fractions/`|Fp2|`, and `den ≠ 0` makes it
a refusal.

## 9. The generic table

One committed table of `constants::generic_table::WIDTH = 4` columns — a tag, a key and two values —
packing four sub-tables, each under its own tag (`program::lookup_tables::generic_table`):

```text
row 0                        ZeroEntry  (0,          0, 0,                0)
rows 1 ..= 2^16              AND        (AND + 1,    a, b,                a & b)      a, b < 2^8
rows 2^16+1 ..= 2^17         SIGN       (SIGN + 1,   h, h >> 15,          0)          h < 2^16
rows 2^17+1 ..= 2^17+64      POW        (POW + 1,    s, 2^s mod 2^32,     2^s >> 32)  s < 64
rows 2^17+65 ..= 2^17+96     POW_W      (POW_W + 1,  s, 2^s,              0)          s < 32
rows above                   zero
```

`AND = 0`, `SIGN = 1`, `POW = 2`, `POW_W = 3`; a lookup's tag expression is a linear form over its
kind bits, and the gating adds the 1. A tuple of one sub-table is never one of another, so naming a
tag bounds the key by that sub-table's rows: a byte, a halfword, a shift amount below 64 or below 32.
No family bounds a key of this table with an obligation of its own. `SIGN` serves every sign an
execution family reads — with a whole word in one column a sign is not a column that already
exists — AND the bitwise operations of `BITWISE` and `ATOMICS`, and the two power tables a shift's
multiplier as a register's two words ([mul-div.md](mul-div.md)). 131,169 rows in all
(`GENERIC_ROWS`).

The table is zero past its entries, so over `2^n` rows it is the same four columns for every
`n ≥ 18` (`GENERIC_LOG_HEIGHT`). A circuit that reads `GENERIC` names the table as its four setup
columns after the family's own (`FamilyCircuit::reads_generic_table`), and the family's setup
commitment commits them with the rest, so program identity digests the table once for every
family that reads it ([program.md](program.md) §8). Each shard's opening batch checks its four
columns against that commitment — `checker`'s `a_poisoned_generic_table_row_is_refused` is the twin.

## 10. The decoder channel

The `DECODER` table is the family's decoded table, `program::lookup_tuple(family)`'s columns, as its
first setup columns at its height, row `i` holding pc `2i` ([program.md](program.md) §5), which
program identity commits ([program.md](program.md) §8); an RX family's is its program table, keyed
by an op's rpc ([rx.md](rx.md) §3.2). Each
execution family makes one lookup on it,
`imm` absent for `MUL_DIV` and `ATOMICS`:

```text
decode_row    selector m_pc    tuple (pc read value, next_pc, rs1, rs2, rd, [imm], extra_mask)
```

The key is the frame's own pc read ([memory.md](memory.md) §2), so the cycle itself is bound to the
program; the rest are the row's decoded columns, which the family's other gates read. The selector
is the row's liveness, so a padding row looks up the `MINUS_ONE` tuple, which every decoded table
holds, being taller than its last instruction.

The family's `decoded_mask_bits` gate ties the packed mask to boolean kind bits. That the bits are
one-hot, and that a live row is an instruction at all, is the table's domain: its live rows hold
one-hot masks and its padding rows −1, which no sum of kind bits reaches. Boolean columns looked up
one by one would lose this: booleanity admits any subset of bits, the empty one included, and an
all-zero mask makes every gate a kind selects vacuous.

## 11. Construction rules

`CircuitArtifact::validate` enforces §1's form and widths, §2's selector rule and §5's coefficients
wherever an artifact is built or loaded ([gkr.md](gkr.md) §4). When a circuit is assembled,
`constraints::lookup` asserts that a channel has a lookup, that its multiplicity is a `W` column,
that every lookup has its table's width, that a range channel's table is the one its bound names
(`range_table`) with `BITS ≤ trace_vars`, that a table channel's table is `S` columns, but
`RX_VALUE`'s, which is `M` columns, and that the channels, whose order is the outputs' (§6),
ascend strictly by id. A table the prover writes answers a lookup only as its family's own
argument lets it, which `RX_VALUE`'s does ([rx.md](rx.md) §6.2) and no other channel's would.
`constraints::memory::frame_with_channels_artifact` refuses an empty channel list, which would
leave a frame's gap obligations discharged by nothing.

**The discharge rule**, `constraints::lookup::check_discharge`, at assembly and at every key load
(`VerifyingKey::check`): every lookup is the denominator of exactly one gate-list-0 column, its
numerator 1 directly before it; no column is two lookups'; each channel's `(−mult, T + g)` appears
once. It matches by normalized expansion inside the cone below the channel's own root pair, so an
obligation or table fraction in another channel's tree is refused, and the two range channels,
which gate alike, are not confused. Which output pair is whose root, which columns are a table and
which counts it is not in the artifact but in its `ChannelSpec`s, which a key carries in
`FamilyCircuit::channels` and must hold as the registry's ([circuits.md](circuits.md) §1). `checker`
enforces this rule and the lookup rules a second time, with code of its own
([circuits.md](circuits.md) §3).

**The copower rule**, `constraints::lookup::check_copowers`, run by every constructor that bounds a
column through a copower. A bound `x < p` written as `x·p′ < 2^32`, `p·p′ = 2^32`, bounds nothing
alone: `p′` is a unit of `Fp`, so `x = s·p′⁻¹` ranges over a coset of `2^32` values. Each such `x`
therefore also carries a direct `RANGE16` bound, as a halfword or as a high chunk and a remainder,
under the same selector.

## 12. What it rests on

- **Every gated tuple is a table row**: §1's identity over challenges drawn after every column it
  reads (§2), boolean selectors (§2), numerators of 1 (§11), both root conditions (§8) and the
  GKR pass. The error is §12.1's, `((w − 1)·D + F′ − 1)/|Fp2|` a channel: at most `2^−98.09` a
  shard at every height to `2^22`, for 239 lookups a row, and its `β` part, which only the
  decoder, generic and RX channels have, at most `2^−102.8` ([proof.md](proof.md) §11.1).
- **A lookup answers from its own sub-table**: one width per channel (§11), disjoint key ranges and
  the `+ 1` (§9), and its family's bound on the key (§4).
- **A switched-off row costs nothing**: its neutral tuple is a table row the multiplicity counts
  (§4).
- **The table is the intended one**: the verifier's own closed form (§3), or a table bound by
  identity through the key, as trustworthy as the channel the verifier took that from
  ([program.md](program.md) §8). `RX_VALUE`'s witness table is neither, and is sound instead by
  its family's one live entry a key ([rx.md](rx.md) §6.2).
- **Every declared obligation is discharged**: the discharge rule over the registry's specs (§11).

The channel does not check the multiplicity column (§7), a key's bound (§4), or that a committed
table holds its neutral row, a property of its values that no artifact states: a table without one
stops the honest prover at `trace::build_multiplicities`.

### 12.1 The error

**New in this revision.** The bound below replaces a count of pairs (the remark at the end) and
awaits a second reader's check; [proof.md](proof.md) §11 rests on it, and gives its totals under
the pairs count too.

Fix a shard and a table channel of width `w` with `L` lookups a row at `2^n`, its table holding `D`
distinct rows `T ⊂ Fp^w`, at most `2^n`, and let `F′ = (L + 1)·2^n`, its leaves but the padding
(§6), which bounds the distinct compressed values among their denominators at any `β`. Assume:

- (a) every column the channel reads, its lookups' tuples and selectors, its table and its
  multiplicity column, is fixed before `g` and `β` are drawn (§2);
- (b) `g` and `β` are uniform and independent on `Fp2`: two challenges of the shard's transcript,
  in the ideal-permutation model every other term takes ([transcript.md](transcript.md) §3);
- (c) the channel's lookups number below `p`: `L·2^n` is below `2^30`, 239 a row at `2^22` at the
  most;
- (d) each lookup's leaf is `(1, E_l + g)` and its selector `s ∈ {0, 1}`: the discharge rule holds
  the numerator to the literal 1 (§11, `check_discharge`) and `CircuitArtifact::validate` the
  selector to `s − s·s = 0` (§2), both at assembly and at every key load (`VerifyingKey::check`).

If some gated tuple is in no row of `T`, §8's check on the channel's true root pair passes with
probability at most

```text
ε_c = ((w − 1)·D + F′ − 1) / |Fp2|
```

1. Let `v*` be the least gated tuple, in a fixed order, that is in no row of `T`. A gated tuple is
   `s·(e + o) + n` over the columns (§5), so by (a) `v*` is fixed before `β`.
2. For each row `t ∈ T`, `Σ_j β^j·(v*_j − t_j)` is a nonzero polynomial in `β` of degree at most
   `w − 1`. So the set `A` of `β` at which `v*` compresses to some row's value has at most
   `(w − 1)·D` elements.
3. Fix `β ∉ A` and write the channel's sum as `R(X) = Σ_z r_z/(X + z)` over its distinct
   compressed values `z`, at most `F′` of them: by (d), `r_z` is the number of lookups whose gated
   tuple compresses to `z`, less the multiplicities of the table rows that do.
4. No table row compresses to `z* = Σ_j β^j·v*_j`, so `r_{z*}` is a count of lookups, at least 1
   and by (c) below `p`: `R ≢ 0`.
5. Over the common denominator, `R`'s numerator is a nonzero polynomial of degree at most
   `F′ − 1`. Where `den ≠ 0` the root's `num` is `den·R(g)` (§6), so by (b) at most `F′ − 1`
   values of `g` pass. ∎

**What enters.** The lookups count only through `F′`, the `g` part, so more wrong tuples make a
pass harder, each having to collide; nothing needs the compression to be injective. A range
channel, `w = 1`, has no `β` part. A table's `D` is counted at its committed height, the bound a
verifier states without knowing the program, but where the table is fixed: 131,169 for `GENERIC`
(§9), 32,833 for `RX_BINOMIAL` ([rx.md](rx.md) §4.3). The bound is tight within the factor
`w − 1`, at most 6: a prover reaches it only with a `v*` whose differences from many rows split
completely over `Fp2`.

**Without (d)** the argument fails: a lookup's numerator of any other value could cancel
`r_{z*}`, and a selector off `{0, 1}` looks up a scaled tuple in place of its own (§2). Neither is
in a key that loads.

**Round by round.** `v*` is a function of the transcript before `(g, β)` is drawn, so the same count
bounds the chance that the draw takes a shard from "some channel's lookups are false" to "every
channel's root holds": at most the largest `ε_c` of its channels. That is the per-round soundness
that Fiat–Shamir bounds for the duplex sponge start from, a prover's calls times a round's error
([transcript.md](transcript.md) §5.3, [proof.md](proof.md) §11), so the bound holds under hashing
as it does against a live verifier. [proof.md](proof.md) §11 sums a shard's channels, a union
bound.

**The pairs count**, the previous revision's, bounds instead the event that compression is
injective on every pair of a looked-up tuple and a table row: `L·2^n·D·(w − 1)/|Fp2|` a channel,
`D` at the committed height, so `(6 + 3·GENERIC)·4^n/|Fp2|` for an execution family at `2^n`. It
rests on the same assumptions and is loose by the looked-up tuples, `L·2^n`, 22 to 26 bits:
`2^−78.6` for `ATOMICS` at `2^22`, where the bound's `β` part is `2^−103.7`. It is the fallback
should the argument above not survive its review.
