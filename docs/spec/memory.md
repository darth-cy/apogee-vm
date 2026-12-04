# The memory argument

Offline memory checking over a whole statement. Each shard's circuit outputs the product of its
read tuples and of its write tuples; the verifier checks, once per statement, that all reads
times the register and pc finals equal all writes times their initial values. RAM is initialized
by window families over fixed address windows; registers and the pc have no rows. The section
numbers are the ones the code cites.

## 1. The tuple

```text
T(AS, ADDR, TS, VAL, HI) = γ_M + AS + α_addr·ADDR + α_ts·TS + α_val·VAL + α_hi·HI
```

The parts are in the order of
`constants::memory::{PART_AS, PART_ADDR, PART_TS, PART_VAL, PART_VAL_HI}`. `AS`, an address-space
tag ([execution-trace.md](execution-trace.md) §2), is unweighted; a RAM address is a 4-aligned
word's byte address. A register holds 64 bits as two words, `VAL` the low and `HI` the high; a RAM
word and the pc have no `HI`, which is 0 in their tuples. `γ_M, α_addr, α_ts, α_val` are
`constants::challenge_slot` slots 1–4, `MEM_GAMMA` to `MEM_ALPHA_VAL`, and `α_hi` slot 14,
`MEM_ALPHA_HI`, all drawn once per statement after everything §6.1 lists; slot 5,
`MEM_WINDOW_CONSTANT`, is derived per window shard by the verifier and never read from a proof
(§3.3). A gate coefficient is one literal or one slot
([gkr.md](gkr.md) §3), so `α_ts·4·cycle` is the term `(α_ts, cycle)` four times.

Every memory artifact outputs its read product at `outputs[READ_ROOT = 0]` and its write product
at `outputs[WRITE_ROOT = 1]` (`constants::memory`), before any channel's roots
([lookup.md](lookup.md) §6). All tuples of a statement form one multiset, over `REG`, `RAM` and
`PC`, and the precompiles' spaces, which no init or final reaches: their writes pair with their
reads ([execution-trace.md](execution-trace.md) §2, [precompiles.md](precompiles.md) §2).

The argument below is sound only because every tuple is fixed before the challenges (§6.1).

## 2. An execution family's memory subtree

### 2.1 The frame columns

A row of an execution family is one cycle; its accesses are **queries**, each a read and a write
at one address, the write at `4·cycle + Δ` ([execution-trace.md](execution-trace.md) §1). The
query table is `constraints::memory::{FRAME_NAMES, FRAME_SPACE, FRAME_DELTA}`:

| id | query | space | `Δ` | |
| --- | --- | --- | --- | --- |
| 0 | `pc` | `PC` | 0 | address 0; reads `pc`, writes `next_pc` |
| 1 | `rs1` | `REG` | 1 | read-only; an ecall's `a7` |
| 2 | `rs2` | `REG` | 2 | read-only; an ecall's `a0` |
| 3 | `load` | `RAM` | 2 | a load's word; a word or doubleword store's low word; a `.d` atomic's high word |
| 4 | `ram` | `RAM` | 3 | a sub-word store's word; a doubleword's high word; an atomic's word |
| 5 | `rd` | `REG` | 3 | the x0 rule (§2.4) |

A family's **frame** is exactly the queries its instructions make
([execution-trace.md](execution-trace.md) §4), in table order: `constraints::memory::frame_queries`,
which `crates/trace/tests/memory.rs` holds to the union over all 87 instructions. A missing query
would leave an instruction's written value unconstrained. No instruction routed to the first four
families touches RAM. Window families have no frame (§3.3).

| family | queries, in slot order | `w` | leaves a side |
| --- | --- | --- | --- |
| `ADD_SUB_LUI_AUIPC`, `JUMP_BRANCH_SLT`, `BITWISE`, `MUL_DIV` | `pc rs1 rs2 rd` | 4 | 4 |
| `MEM_WORD`, `MEM_SUBWORD`, `ATOMICS` | `pc rs1 rs2 load ram rd` | 6 | 8 |

Columns are addressed by **slot** `s`, a query's position in its family's list, and a register
query's high words by its position `r` among the frame's register queries:

```text
M[0]                  cycle
M[1 + 5s + f]         slot s's <q>_mask, <q>_addr, <q>_read_ts, <q>_read_value, <q>_write_value
M[1 + 5w + 2r + h]    register query r's <q>_read_hi, <q>_write_hi
W[s]                  <q>_gap_hi, for s < w
W[w .. w+4]           rd_inv, rd_is_zero, rd_selected, rd_selected_hi
```

That is `1 + 5w + 2·regs` `M` columns and `w + 4` `W` columns (`2w + 4` in the compact frame,
§2.4), the family's own following
([circuits.md](circuits.md) §2). The honest fill (`trace::build_memory_columns`,
`trace::build_frame_witness`, over a shard's `trace::RowSlice`) sets a mask to 1 where the row is
live and has the query, and every column of an absent query or a padding row to 0.

**A frame holds a mask only to booleanity**, so on the frame alone a padding row's `rd` query
could rewrite `x10`, the exit status, after the exit row, and a live row could drop a query or
carry one its instruction lacks. Every execution family makes `m_pc` the row's liveness and its
decoder lookup's selector ([lookup.md](lookup.md) §10), and holds each other mask to
`m_q = m_pc·uses_q` (its `<q>_mask_rule` gates), `uses_q` the sum of the row's kind and ecall
selectors that make the query.

### 2.2 The leaves

For the query at slot `s` with mask `m`, space `AS` and in-cycle slot `Δ`:

```text
read_<q>    m·T(AS, addr, read_ts, read_value, read_hi) + 1 − m
write_<q>   m·T(AS, addr, 4·cycle + Δ, write_value, write_hi) + 1 − m
```

`read_hi` and `write_hi` are a register query's high-word columns; a `pc` or RAM query's tuple has
no `α_hi` term.

Each is one flat `Quadratic` of gate list 0, built from the unmasked tuple, a `Linear` whose `AS`
and `Δ` terms sit on `m` (`constraints::memory::read_tuple` is the read one): constant 1;
linear terms `(γ_M, m)`, `(−1, m)`, `(AS, m)` and, on the write side, `(α_ts, m)` `Δ` times;
every other term multiplied by `m`. At `m = 0` a leaf is 1 whatever its columns hold, at `m = 1` the tuple, and it is one or the other
only at a boolean `m` (§2.4).

### 2.3 The product

Each side is padded to `w` rounded up to a power of two with `read_pad_<i>` and `write_pad_<i>`,
the literal 1, reading no column. Row-wise `Product` lists reduce each side to one value a row,
and `trace_vars` halving lists of `TreeProduct` multiply the rows ([gkr.md](gkr.md) §1), so the
two roots are the products of the shard's read and write tuples. A padding row has every mask 0
and so every leaf 1, the padding contract's product-tree clause ([gkr.md](gkr.md) §4). The
family's channel trees share the layers ([circuits.md](circuits.md) §2).

### 2.4 The gadgets every execution family carries

Gate list 0's first enforcing gates, in this order, and the circuit's first `2w` obligations:

```text
<q>_mask_boolean       m − m·m = 0                       every query
pc_step                m·(4·cycle − 4 − read_ts) = 0     the pc
<q>_writes_back        write_value − read_value = 0      rs1 and rs2, where held
<q>_writes_back_hi     write_hi − read_hi = 0            the same, on the high words
rd_is_zero_inverse     addr·rd_inv + z − m = 0           on rd; z = rd_is_zero
rd_is_zero_at_nonzero  addr·z = 0
rd_is_zero_boolean     z − z·z = 0
rd_write_masked        write_value − sel + z·sel = 0     sel = rd_selected
rd_write_masked_hi     write_hi − sel_hi + z·sel_hi = 0  sel_hi = rd_selected_hi

gap_hi_<q>   TIMESTAMP, selector m:   hi                                   hi = <q>_gap_hi
gap_lo_<q>   TIMESTAMP, selector m:   4·cycle + δ_q − read_ts − 2^19·hi        δ_q = Δ − 1; δ_pc = −4
```

- **Booleanity.** At `m = −1` a `pc` query's leaves are each `−T(REG, …)`: one sign flip a
  side, so the products balance and the pc access reads as a register access.
- **Step.** A live row reads the pc write exactly one cycle back, so the pc's timestamps are
  `4, 8, 12, …` and every `cycle` an integer (§4.2).
- **Write-back.** Without it a read of `x0` could write 5 there. A `load` query is not
  read-only in every family: a store writes through it, so a load's write-back is the memory
  families' own gate ([memory-ops.md](memory-ops.md)).
- **x0.** The first two `rd` gates (`constraints::gadgets::is_zero`) make `z = m·[addr = 0]`
  and the last two `write_value = (1 − z)·sel`, `write_hi = (1 − z)·sel_hi`: every write to
  `x0` writes 0, whatever the family computed into `sel` and `sel_hi`, and with write-backs and `x0`'s init 0 every read of it returns 0. The
  boundary's final `x0 = 0` (§4.1) pins only its last write: a write of 5, a read of 5 and a
  write of 0 would otherwise balance.
- **Gap.** Both chunks below `2^19` put `gap = 4·cycle + δ_q − read_ts` in `[0, 2^38)`, so
  `read_ts < 4·cycle + Δ` as integers, every timestamp being an integer below `2^38` (§4.2). The pc query's `δ = −4` puts a row's pc write at least 4 after the one it reads, so
  consecutive rows' timestamps never interleave (§9). The frame's construction asserts two
  obligations per query, four in the compact frame.

**The compact frame**, `ADD_SUB_LUI_AUIPC`'s at `ADD_SUB_COMPACT_HEIGHT = 2^16` and no other
circuit's ([add-sub.md](add-sub.md) §6), bounds the gaps where `TIMESTAMP`'s table, `2^19` rows,
does not fit: on `RANGE16`, as a delegation frame does ([precompiles.md](precompiles.md) §1). A
query has two chunks, `c0 = <q>_gap_c0` at `W[2s]` and `c1 = <q>_gap_c1` at `W[2s + 1]`, the x0
gadget's four following at `W[2w .. 2w + 4]`, and four obligations in place of `gap_hi_<q>` and
`gap_lo_<q>`, the circuit's first `4w`, query by query in slot order:

```text
gap_c0_<q>    RANGE16, selector m:   c0
gap_c1_<q>    RANGE16, selector m:   c1
gap_top_<q>   RANGE16, selector m:   2^10·c1                            c1 < 2^6, given gap_c1_<q>
gap_lo_<q>    RANGE16, selector m:   4·cycle + δ_q − read_ts − 2^16·c0 − 2^32·c1
```

With `c0` and the remainder below `2^16` and `c1` below `2^6` the gap is in `[0, 2^38)`, as with
the two 19-bit chunks, so nothing else on this page depends on the form. `gap_top_<q>` bounds
nothing alone, and the assembly runs `lookup::check_copowers` over each `c1` under its query's `m`
([lookup.md](lookup.md) §11). The fill writes `c0 = ⌊gap/2^16⌋ mod 2^16` and `c1 = ⌊gap/2^32⌋`
for `<q>_gap_hi = ⌊gap/2^19⌋`, 0 where the query is absent; `trace::build_frame_witness` and
`checker::frame_witness_from_log` take the frame's form beside its queries.

## 3. RAM windows

### 3.1 Geometry

Window `w` at height `h = 2^n` covers the bytes `[4h·w, 4h·(w + 1))`, its row `y` being the word
at `4h·w + 4y`; the windows tile `[0, 2^32)` from 0. Ordinary RAM is
`[RAM_ORIGIN, ADVICE_ORIGIN) = [2^16, 2^31)` (`trace::in_ram`), ending where window
`N = 2^29/h` begins (`verifier_core::advice_first_window`). Window 0's rows `y < 2^14`
(`constants::memory::RAM_LIVE_BIT`) lie below `RAM_ORIGIN` at every height, and `INIT_TEARDOWN`
masks them (§3.3).

### 3.2 The window families

A window family's shard initializes and tears down one window; its rows are addresses.

| region | family | id | windows | init value |
| --- | --- | --- | --- | --- |
| `[0, 0x8000)` | none: a hole | | | |
| `[0x8000, 0x10000)` | `PUBLIC_INPUT`, `PUBLIC_OUTPUT` | 9, 10 | 2 and 3 at their pinned `2^12` | the statement's input; 0 ([public-values.md](public-values.md) §4) |
| `[RAM_ORIGIN, 4h)` | `INIT_TEARDOWN` | 7 | 0, one shard | `S[0]`, the image column |
| `[4h, 2^31)` | `ZERO_WINDOWS` | 8 | the listed `w_1 < … < w_k` in `[1, N − 1]` | 0 |
| `[2^31, 2^32)` | `ADVICE_WINDOWS` | 11 | `N … N + k_a − 1` | `M[2]`, bound to nothing ([public-values.md](public-values.md) §6) |

`INIT_TEARDOWN`, `ZERO_WINDOWS` and `ADVICE_WINDOWS` share the window height `h`, `2^22` by
default (§3.5). An unlisted RAM window is initialized by nothing. Every statement proves window 0
and, in practice, the stack's window `N − 1`, the initial `sp` being `ADVICE_ORIGIN`: two `h`-row
shards however small the program, besides the public pair.

### 3.3 The artifacts

```text
INIT_TEARDOWN   image_window_artifact   M[0] teardown_ts, M[1] teardown_value, S[0] init_value
  read    live·(WC + α_addr·4·row + α_ts·M[0] + α_val·M[1]) + 1 − live     live = V[ram_live]
  write   live·(WC + α_addr·4·row + α_val·S[0]) + 1 − live
ZERO_WINDOWS, PUBLIC_OUTPUT    zero_window_artifact     M[0], M[1]
  read    WC + α_addr·4·row + α_ts·M[0] + α_val·M[1]        write   WC + α_addr·4·row
PUBLIC_INPUT, ADVICE_WINDOWS   value_window_artifact    M[0], M[1], M[2] init_value
  read    as above                                          write   WC + α_addr·4·row + α_val·M[2]
```

All are `constraints::memory` constructors: one leaf a side, then `n` halving lists; no witness
column, enforcing gate or lookup; every init timestamp the literal 0; `row` is `V[row]`.
`V[ram_live]` is `[y ≥ 2^14]`, boolean on the cube by construction ([gkr.md](gkr.md) §2). The
window enters only through `WC`, so one artifact serves every window:

```text
WC = γ_M + RAM + α_addr·4h·w        gkr_verify::window_challenges
```

`w` is `verifier_core::shard_window`'s: 0 for `INIT_TEARDOWN`, the list's `i`-th id for
`ZERO_WINDOWS` shard `i`, 2 and 3 for the public pair, `N + i` for advice shard `i`. An init column
is `S` where program identity binds it and `M` where it is one execution's, committed before the
challenges (§6.1). A window shard has no inactive rows.

### 3.4 The columns a prover fills

`trace::init_windows(state, h)` is `ZERO_WINDOWS`' list: the distinct `⌊a/4h⌋` over touched
words `a` of ordinary RAM, ascending, without 0. A public or advice word is a `RAM` tuple too,
and a zero window over it would be its second init row. `trace::build_init_teardown_columns`
fills `INIT_TEARDOWN` and `ZERO_WINDOWS`, and `trace::build_value_window_columns` the value
windows with their `M[2]`, from the last-access tables (`trace::MemoryState`):

| row `y`, `a = 4h·w + 4y` | `teardown_ts` | `teardown_value` |
| --- | --- | --- |
| `w = 0`, `y < 2^14` (masked) | 0 | 0 |
| `a` touched | its last write's timestamp | its last write's value |
| `a` untouched | 0 | its init value |

An untouched row's two tuples are equal and cancel. The image column,
`program::image_init_column(image, h)`, has row `y` = `ProgramImage::initial_word(4y)`: the word
assembled byte by byte from file-backed bytes, 0 elsewhere, which is the trace's initial RAM value
too. `decode_program` refuses an image with a file-backed byte at or above `4h`
(`ProgramError::ImageOutsideWindow`): it would sit in a zero window, read as 0, bound by nothing.

### 3.5 The verifier's window rules

`verifier_core::check_memory_windows`, step 2 of `derive_global_phase`, before the global
transcript (`program::check_memory_windows` wraps it):

| rule | why |
| --- | --- |
| `INIT_TEARDOWN`, `ZERO_WINDOWS`, `ADVICE_WINDOWS` at one height `h` | a lower zero-window height would re-initialize image words; an advice height of its own is a grid `advice_first_window(h)` does not describe |
| `PUBLIC_INPUT`, `PUBLIC_OUTPUT` at `PUBLIC_WINDOW_HEIGHT = 2^12` | the height places their windows ([public-values.md](public-values.md) §2) |
| `4h ≥ PUBLIC_OUTPUT_ORIGIN + PUBLIC_WINDOW_BYTES = 0x10000`: `h ≥ 2^16` on the menu | the public windows lie in window 0's masked rows, out of every zero window's reach |
| one shard each of `INIT_TEARDOWN`, `PUBLIC_INPUT`, `PUBLIC_OUTPUT` | ([public-values.md](public-values.md) §4 for the pair) |
| one id per `ZERO_WINDOWS` shard, strictly increasing, in `[1, N − 1]` | disjoint windows; id 0 is unmasked over `[0, RAM_ORIGIN)`; `N` up is advice |
| `N + k_a ≤ 2^30/h`, `k_a` the advice shard count | advice ends by `2^32`; it needs no list, starting where the zero ids stop |

The first three are `verifier_core::window_height`, which `VmConfig::from_bytes` runs too: a
config breaking them does not decode.

## 4. The register and pc boundary

Registers and the pc have no rows: the verifier multiplies in their initial and final tuples,
once per statement. Rows for them would repeat the init tuples in every shard holding them, and a
stale read would balance against the copy.

### 4.1 The boundary scalars

The statement carries 95 scalars, `gkr_verify::BoundaryFinals`, absorbed as one `MEMORY_BOUNDARY`
message in this order (`verifier_core::boundary_scalars`):

| positions | | |
| --- | --- | --- |
| 0–31 | `t_0 … t_31` | `x_r`'s final timestamp: its last query's write, 0 if never queried |
| 32 | `t_pc` | the pc's: the exit row's pc write |
| 33–63 | `v_1 … v_31` | `x_r`'s final value's low word, 0 if never queried |
| 64–94 | `u_1 … u_31` | its high word |

`BoundaryFinals::reg_values` holds each `v_r + 2^32·u_r` as one `u64`. The final values of `x0`,
0, and of the pc, `HALT_PC`, are constants, not carried. `PublicInputs::from_bytes` refuses
`t ≥ 2^38` or a word `≥ 2^32`, and `verify_global_memory` re-checks the timestamps and holds
`v_10`, `a0`'s low word, to the exit status ([ecall-abi.md](ecall-abi.md)); no other register
carries a public value. `t_pc` is four times the cycle count (§2.4).
`trace::build_boundary_finals(state)` is the fill.

### 4.2 The factors and the reconciliation

```text
W_b = ∏_{r=0}^{31} T(REG, r, 0, 0, 0) · T(PC, 0, 0, entry_pc, 0)
R_b = T(REG, 0, t_0, 0, 0) · ∏_{r=1}^{31} T(REG, r, t_r, v_r, u_r) · T(PC, 0, t_pc, HALT_PC, 0)

∏ read roots · R_b  =  ∏ write roots · W_b  ≠  0       over every shard of the statement
```

`entry_pc` is the verifying key's (§6.2). `gkr_verify::boundary_factors` evaluates each tuple
through `gkr_verify::eval_gate` on the circuits' own tuple gate, `read_tuple` of `pc` or `rs1`,
so the boundary and the circuits cannot disagree on the parts; `gkr_verify::reconciles` is the
equation, which `verifier_core::verify_global_memory` runs once per statement
([proof.md](proof.md) §6). A shard's roots are its GKR outputs, which its own verification binds
and the reconciliation reads from its proof; the statement does not list them.

**The count.** Read each query as an edge from its read tuple to its write tuple. Inits are only
written and finals only read, so a balanced multiset is paths from inits to finals plus loops. A
statement has at most `2^32` rows, `Σ_f count_f·h_f`, every shard at its family's height with its
padding rows ([proof.md](proof.md) §1.1), which the verifier holds at step 3 ([proof.md](proof.md)
§6). It has at most `N = 85·2^32 + 66 < 2^38.5` tuples: a row reads and writes at most its family's
tuples, 2 in a window family, 8 or 12 in an execution family and up to 85 in `RX_IO`
([rx.md](rx.md) §5.2), and there are 66 boundary tuples. Without the cap, `u32` counts over 27
families with RX's four, each at `2^22` rows at most, would admit fewer than `2^65`.

- **The pc.** A live row is one pc edge, and `pc_step` advances it by exactly 4 (§2.4). A loop of
  `k` edges needs `4k ≡ 0 mod p`, so `k ≥ p` rows, more than a statement has. The live rows are
  therefore one path from `T(PC, 0, 0, entry_pc)`, the `j`-th at cycle `j`, to the final at `t_pc`,
  four times the path's length and below `2^38` (§4.1): every live row's `cycle` is an integer
  below `2^36`.
- **Every other write** is a live row's query at `4·cycle + Δ` (§2.1's mask rule), or a precompile's
  word at `4·cycle + FRAME_DELTA` of the ecall row that requested it, whose cycle a frame row
  reads through the anchor and any other row through its call's state: an `MPT_NODES` row, a
  `FALCON_SPLIT` row, a `FALCON_DECODE` row past the first ([precompiles.md](precompiles.md) §2,
  §6, §7, §8), an `RX_IO` op row ([rx.md](rx.md) §6.1). Every write timestamp, init or not, is
  therefore an integer below `2^38`, and so is every read one, which equals a write's. Each gap
  holds over the integers (§2.4), every edge strictly advances, and nothing loops: every path
  starts at an init at timestamp 0 and ends at a final.

## 5. Halting

`constants::memory::HALT_PC = 1`. The exit row, `ecall` with `a7 = 93`, writes
`next_pc = HALT_PC` instead of its fall-through ([execution-trace.md](execution-trace.md) §6),
and `R_b` fixes the pc's final value to it. Nothing else writes it: `HALT_PC` is odd, every other
`next_pc` even, and "odd" is a constraint only where a family makes it one.

- A family copying the decoded fall-through, which is even, holds `next_pc − decoded_next_pc = 0`
  and needs no bound.
- `JUMP_BRANCH_SLT`, the one family computing a pc, range-checks every `next_pc` it writes even;
  otherwise a `jalr` whose `rs1 + imm` is 1 could write `HALT_PC`
  ([jump-branch-slt.md](jump-branch-slt.md)).
- `ADD_SUB_LUI_AUIPC` writes `HALT_PC` on its exit row alone ([add-sub.md](add-sub.md)).

`HALT_PC` is below `RAM_ORIGIN`, so no decoded-table row claims it and no live row reads it
([lookup.md](lookup.md) §10). The pc's path therefore ends with the exit row's write, consumed by
the final read. With a free final pc every prefix of an execution would balance.

## 6. Binding

### 6.1 What precedes the memory challenges

The five challenges are squeezed once per statement, at the end of the global transcript
([proof.md](proof.md) §2 is the schedule), after everything a tuple or the reconciliation reads is
fixed, because what is chosen after them can be solved for:

- every shard's `M` commitment, fixing every column a leaf may read but `S` and `V` (§8);
- program identity, fixing `entry_pc` and every setup column, the image column (§6.2) and the
  generic table's among them;
- the shard counts (G3) and the zero-window ids, each with its position's family in G6a's
  `SHARD_POSITION`, fixing every window shard's addresses through `WC`: a list chosen afterwards
  is a union over up to `2^(N − 1)` lists, `2^127` at `h = 2^22` and no bound at all at `2^20`;
- `io_digest`, fixing the public windows' contents ([public-values.md](public-values.md) §5);
- last, the 95 boundary scalars: a final value chosen afterwards reconciles any trace,
  `v_r = (target − γ_M − REG − α_addr·r − α_ts·t_r − α_hi·u_r)/α_val`.

The roots are no part of the statement and are not absorbed: each shard's GKR proof outputs and
binds its own.

### 6.2 The image column and the entry pc

Program identity ([program.md](program.md) §8 is the recipe) binds `entry_pc`, under
`PROGRAM_ENTRY`, and `INIT_TEARDOWN`'s one setup commitment, the image column's, under
`SETUP_COMMITMENT`; the opening of the `INIT_TEARDOWN` shard's batch takes `S[0]`'s commitment
from the verifying key, so the column a proof reads is the image's ([proof.md](proof.md) §5, §7). A
statement over another image, with a trace consistent with that image, is refused by that opening
— `checker`'s `the_image_column_moved_with_its_teardown_is_refused` is the twin. Without `entry_pc`
in identity, a key carrying the registered identity beside another entry pc would verify an
execution starting elsewhere. Identity binds nothing an execution chooses: no shard count, window
list, public or advice word.

## 7. Range obligations

A range obligation holds where its selector is 0 or its one expression is below its channel's
bound ([lookup.md](lookup.md) §1, §3). Every circuit bounds a value one way:

- a **32-bit value** `v`, a word: a witnessed high halfword `h` and `RANGE16` obligations on `h`
  and on `v − 2^16·h`, under the row's selector, and no gate (`Family::word`); a word whose sign
  is read takes `h`'s bound from its `SIGN` lookup instead ([lookup.md](lookup.md) §9);
- a **result** `r = e mod 2^32` of an exact `0 ≤ e < 2^33`: a witnessed `wrap`, the gates
  `wrap − wrap·wrap = 0` and `e − r − 2^32·wrap = 0`, and `r` bounded as above; a wider carry is
  a family's own construction;
- a **timestamp gap**: two 19-bit `TIMESTAMP` chunks, or, in the compact frame and every
  delegation frame, two `RANGE16` chunks, the top one also scaled by `2^10`, and the remainder;
  no wrap (§2.4, [precompiles.md](precompiles.md) §1).

## 8. Construction-time rules

`constraints::memory::check_memory` refuses, naming the gate, a memory artifact with:

1. **provenance**: a gate or output whose cone both names a memory slot (1–5, 14) and reads a `W`
   column, computed forward with two flags a column, so a tuple times a copy of a `W` column two
   layers up is refused too;
2. **a root over `W`**: `outputs[READ_ROOT]` or `outputs[WRITE_ROOT]` whose cone reads a `W`
   column at all, slot or not, which rule 1 does not see;
3. **a memory slot over anything but `M`, `S` and `V`**: a gate carrying one reads no `W`, inner
   or cached column;
4. **an unconstrained mask**: a leaf — a producing `Quadratic` of gate list 0 with constant 1 and
   a slot-weighted linear term — whose mask, that term's operand, is an `M`, `W` or `S` column
   with no `m − m·m` enforcing gate in gate list 0, or a virtual column but `V[ram_live]`.

It runs beside `CircuitArtifact::validate`, whose laws it assumes, wherever a memory artifact is
built (`constraints::memory`'s assembly panics on a refusal) and in `VerifyingKey::check`. A `W`
column is committed in a shard's own transcript, after the memory challenges, so a tuple or root
over one would be chosen after them and balance any trace. `M` columns precede the challenges and
`V` columns are closed forms; `S` columns are admitted because they precede them too, bound by
identity (§6.1).

## 9. What the argument rests on

Both sides of §4.2 are products of linear forms in `(γ_M, α_addr, α_ts, α_val, α_hi)`, one per distinct
tuple, every tuple fixed before those are drawn (§6.1, §8). By Schwartz–Zippel they agree on
unequal multisets with probability at most `N/|Fp2| = N/p^2`: below `2^−89.5` at §4.2's
`N ≤ 85·2^32 + 66`, the statement cap's ([proof.md](proof.md) §11.1). On equal ones §4.2's paths
give:

- **One init per address** of `REG`, `PC` and `RAM`: the 33 boundary inits once per statement,
  and §3.5's windows, disjoint and of one height. A second init would let a stale read balance.
- **Coverage.** Every query lies on a path from an init, so nothing reaches an address no family
  initializes: the hole `[0, 0x8000)`, where a null dereference does not balance, an unlisted
  window, a register above `x31`, a pc address but 0. A query reading its own write would balance
  with no init; the gap forbids it.
- **Consistency per address**: on its one path every read returns the write before it, and the
  final tuple holds the last.
- **Initial values**: the image's, by §3.4's refusal and §6.2's opening of `S[0]`; 0 in every
  zero window and the journal; the statement's input in its window
  ([public-values.md](public-values.md) §5). Advice is bound to nothing by design
  ([public-values.md](public-values.md) §6).
- **Order across rows, shards and families.** The pc's path runs from `T(PC, 0, 0, entry_pc)`
  through every live row of every execution family, each `m_pc = 1` row one edge, to the exit
  row (§5). That is pc continuity; it orders the rows by their pc writes `4·cycle`, which are
  therefore distinct, so no cycle is proved twice. Nothing else carries it: there is no per-shard
  pc chaining, and a shard's time window ties to no row ([proof.md](proof.md) §8).

Per address, the order is timestamp order, and it is program order: `pc_step` puts consecutive pc
writes exactly 4 apart (§2.4), so each cycle's four timestamps precede the next cycle's, and a row
never reads an address before its predecessor's write there.
