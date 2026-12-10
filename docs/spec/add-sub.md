# The `ADD_SUB_LUI_AUIPC` family

`add`, `sub`, `addi`, `lui`, `auipc`, their 32-bit forms `addw`, `subw`, `addiw`, and `ecall`,
`ebreak` and `fence`, compressed forms included, are family 0, one executed instruction a row;
`constraints::add_sub::artifact` is its circuit, on `crates/constraints/src/family.rs`'s builder.
Every `ecall` is a row of it, so the circuit also proves the exit and a delegation's request. This
page specifies what it adds beside the memory frame ([memory.md](memory.md) §2); its shape is
[circuits.md](circuits.md) §1's. §1–§5 are the circuit at `2^20` and above; at `2^16` it is §6's
compact form.

## 1. Columns

The decoded tuple is `pc next_pc rs1 rs2 rd imm extra_mask` ([program.md](program.md) §5). The kinds,
in bit order (`constants::extra_mask::add_sub_lui_auipc`), are `system addi auipc add sub lui addiw
addw subw`. `ecall`, `ebreak` and `fence` share the system kind, with `imm` 0, 1 and 2
(`constants::extra_mask::system_code`); elsewhere `imm` is the low word of what the instruction adds
— the sign-extended immediate, `lui`'s and `auipc`'s shifted left by 12, 0 for a register form — and
`extra_mask`'s bit 31 its sign `neg`, the immediate's high word being `(2^32 − 1)·neg`.

The frame is `pc rs1 rs2 rd`. Below, `v1`, `v2`, `v_rd` and `vh1`, `vh2`, `vh_rd` are the register
queries' read low and high words, `pc` and `next_pc` the pc query's read and write, `seq` the decoded
fall-through, and `sel`, `sel_hi` the frame's `rd_selected` and `rd_selected_hi`, which the x0 rule
writes to a nonzero `rd`. The family adds the builder's decoded row, kind bits `b_k` and
`imm_negative`, and:

```text
is_exit is_fence         the system kind, split by its code, with delegates
delegates (M)            a delegation request: the mask of its anchor tuple
c0 c1                    the low word's carry or borrow, and the high word's
rd_lo_h16 rd_lo_sign     sel's high halfword and its bit 15, sel's bit 31
rd_hi_h16                sel_hi's high halfword
pc_wrap next_pc_h16      next_pc's wrap and high halfword
```

The fill (`prover::family_fill`, `crates/prover/src/fill.rs`) writes `sel` as the computed value
even where `rd = x0`.

## 2. Gates

The frame's gates, the builder's (`decoded_mask_bits`, booleanity of every bit, each query's mask,
address and value-mask rules), and, each held to 0, with `adds = b_add + b_addi + b_auipc + b_addw +
b_addiw`, `adds64 = b_add + b_addi + b_auipc`, `W = b_addw + b_addiw + b_subw` and 93 `EXIT`:

```text
delegates_live     delegates − delegates·m_pc
system_split       is_ecall + is_fence − b_system          is_ecall = is_exit + delegates
ecall_code         is_ecall·imm
fence_code         is_fence·(imm − 2)
ecall_is_exit      is_exit·(v1 − 93)
ecall_is_exit_hi   is_exit·vh1
delegation_number_hi   delegates·vh1                      delegation_base_hi   delegates·vh2
rs1_mask_rule      m_rs1 − m_pc·(adds − b_auipc + b_sub + b_subw + is_ecall)
rs2_mask_rule      m_rs2 − m_pc·(b_add + b_sub + b_addw + b_subw + is_ecall)
rd_mask_rule       m_rd − m_pc·(adds + b_sub + b_lui + b_subw + is_exit)
<q>_addr_rule      m_q·(a_q − decoded_q − c_q)    c_rs1 = 17·is_ecall, c_rs2 = 10·is_ecall, c_rd = 10·is_exit
add_lo             adds·(v1 + v2 + imm − sel − 2^32·c0) + b_auipc·pc
sub_lo             (b_sub + b_subw)·(v1 − v2 − sel + 2^32·c0)
lui_lo             b_lui·(imm − sel)
add_hi             adds64·(vh1 + vh2 + c0 + (2^32 − 1)·neg − sel_hi − 2^32·c1)
sub_hi             b_sub·(vh1 − vh2 − c0 − sel_hi + 2^32·c1)
lui_hi             b_lui·((2^32 − 1)·neg − sel_hi)
w_extend           W·(sel_hi − (2^32 − 1)·rd_lo_sign)
exit_status        is_exit·(v_rd − sel)
exit_status_hi     is_exit·(vh_rd − sel_hi)
next_pc_rule       next_pc + 2^32·pc_wrap − (1 − is_exit)·seq − is_exit·HALT_PC
```

and `delegates` held boolean. A request's anchor `T(DELEGATION, v2, cycle, v1)` under `delegates`
is folded into `rd`'s write leaf, `rd` being absent on that row
([precompiles.md](precompiles.md) §2):

```text
write_rd           1 + m_rd·(T(REG, a_rd, 4·cycle + 3, w_rd, w_rd_hi) − 1)
                     + delegates·(T(DELEGATION, v2, cycle, v1) − 1)
```

## 3. Lookups

The frame's `TIMESTAMP` gaps, two a query under its mask, and under `m_pc`: `rd_lo_lo_range`,
`rd_hi_hi_range`, `rd_hi_lo_range`, `next_pc_hi_range` and `next_pc_lo_range` on `RANGE16`;
`rd_lo_get_sign`, `(SIGN, rd_lo_h16, rd_lo_sign)` on `GENERIC`; and `decode_row` on `DECODER`.

## 4. Why it is sound

On a live row `decode_row` makes the claimed row the table's at `pc`, so exactly one `b_k` is 1
([lookup.md](lookup.md) §10). The mask rules make each query present exactly where the row's kind
makes it ([execution-trace.md](execution-trace.md) §4, §6); the address rules make a register query
the decoded register or, on an `ecall` row, whose decoded registers are 0, `a7` and `a0`. The value
masks make an absent operand read 0 in both words, which lets one gate serve five sums: `auipc`'s
operands are `pc` and `imm`, an immediate form's `v2` is 0, a register form's `imm` the table's 0.

Read words are words ([memory-ops.md](memory-ops.md)); `sel` is a word by its low range and its
`SIGN` lookup, which bounds `rd_lo_h16` below `2^16` and makes `rd_lo_sign` its bit 15, `sel`'s bit
31; `sel_hi` is a word by its range pair; `c0`, `c1` are boolean. Every arithmetic gate's terms are
below `2^35`, so each is an identity over ℤ with one solution: the low word of the sum or difference
mod `2^32` and its carry or borrow, then the high word with the carry in and the immediate's sign
extension, and its own carry, discarded — the 64-bit result. A W kind takes the low word and
`w_extend` sets the high word to its sign extension; its `c1` is free and nothing reads it. `lui`
writes the shifted immediate sign-extended. Without the range checks a sum at or above `2^32` would
satisfy a gate with a carry of 0 and reach a register.

`next_pc` is a word by its range pair and is `seq` — the table's fall-through, so a compressed
instruction advances by 2 ([program.md](program.md) §5) — or `HALT_PC` on the exit row, less
`2^32·pc_wrap`. Both are below `2^32`, so `pc_wrap = 0` on every live row.

On a system row `system_split` sets exactly one of `is_exit`, `delegates` and `is_fence`, and the
code gates make an ecall or a fence the one `imm` names; `ebreak`'s code 1 satisfies neither, so an
`ebreak` row is unprovable. A `fence` row makes no query but the pc's and falls through. An exit's
`a7` is 93 in both words. The exit row writes back the `a0` it read, both words, so `x10`'s final
low word is the status the statement carries ([proof.md](proof.md) §6, step 10b), and writes
`HALT_PC`, after which no row runs ([memory.md](memory.md) §5).

A request reads `a7` and `a0`, each a word, writes no register and falls through. Its anchor names
its number, base and cycle, and balances only against the frame row of the family that number
registers ([precompiles.md](precompiles.md) §2), so a request of an unregistered number, or of 93,
has no proof; `delegates_live` keeps a padding row from writing one. The fold costs no leaf:
`m_rd` and `delegates` are exclusive, `rd_mask_rule` writing no `rd` where `is_exit` is 0.

A row with `m_pc = 0` is bound to no table row and its kind bits are free; the arithmetic gates are
gated by those bits alone. That is harmless: the mask rules zero the row's other masks and every
lookup is off, so it adds no memory tuple. `crates/checker/tests/families.rs` holds the fill to the
circuit over `addsub`'s traces, every kind among them: every written word one off
is refused by the row alone, and every gate and lookup refuses some single-cell edit.

## 5. Limits

- An `ecall` whose `a7` is neither 93 nor a registered delegation has no proof. The emulator answers
  any other number `-ENOSYS` and continues ([ecall-abi.md](ecall-abi.md) §4); the fill refuses that
  trace, naming the cycle.
- An `ebreak` has no proof; it is fatal in the emulator
  ([execution-trace.md](execution-trace.md) §10).
- No row touches RAM: an `ecall` row reads `a7` and `a0`, and an exit writes `a0`; a delegation's
  frame is its family's row's.

## 6. The compact form

At `constants::family::ADD_SUB_COMPACT_HEIGHT = 2^16` the family's circuit is its **compact form**,
`constraints::add_sub::compact_artifact` with `compact_channels()`, the registry's at that height
and at no other ([circuits.md](circuits.md) §1); §1–§5's circuit, at `2^20` and above, does not
move. `TIMESTAMP`'s table needs `2^19` rows and the generic table `2^18` ([lookup.md](lookup.md)
§3, §9), so the compact form has neither channel: its channels are `RANGE16` and `DECODER`. It
serves a guest of `lui`, `addi` and `ecall`, a recursion node's driver, in a sixteenth of the rows
`2^20` takes; its table reaches 64 KiB of code ([program.md](program.md) §5). It is recursion's
alone: `host::setup` sets an app program up at the standard heights, which a compile-time assertion
holds off `2^16`. It is §1–§3's but
for three things:

1. **The gaps.** The frame is the compact frame ([memory.md](memory.md) §2.4): each query's gap is
   two `RANGE16` chunks, `<q>_gap_c0` and `<q>_gap_c1`, and four obligations under its mask, in
   place of one `TIMESTAMP` chunk and two obligations.
2. **The sign.** `rd_lo_hi_range`, `rd_lo_h16` on `RANGE16` under `m_pc`, takes the place of
   `rd_lo_get_sign`, and the gate `rd_lo_sign_zero`, `rd_lo_sign` itself, directly before
   `w_extend`, holds the sign 0.
3. **The `W` forms.** Derivation refuses `addiw`, `addw` and `subw` at this height
   (`CompactWordForm`, [program.md](program.md) §5), so no row of its table is one.

To the column:

```text
M[0 .. 27)     the frame (memory.md §2.1): cycle; pc rs1 rs2 rd, each mask addr read_ts read_value
               write_value; rs1 rs2 rd, each read_hi write_hi
M[27]          delegates
W[0 .. 8)      pc_gap_c0 pc_gap_c1 rs1_gap_c0 rs1_gap_c1 rs2_gap_c0 rs2_gap_c1 rd_gap_c0 rd_gap_c1
W[8 .. 12)     rd_inv rd_is_zero rd_selected rd_selected_hi
W[12 .. 18)    decoded_next_pc decoded_rs1 decoded_rs2 decoded_rd decoded_imm decoded_extra_mask
W[18 .. 27)    kind_system kind_addi kind_auipc kind_add kind_sub kind_lui kind_addiw kind_addw
               kind_subw
W[27 .. 37)    imm_negative is_exit is_fence c0 c1 rd_lo_h16 rd_lo_sign rd_hi_h16 pc_wrap
               next_pc_h16
W[37 .. 39)    mult_range16 mult_decoder
S[0 .. 7)      table_pc table_next_pc table_rs1 table_rs2 table_rd table_imm table_extra_mask
V              range16

gates          the 59 of the circuit at 2^20, the frame's 14 first, in that circuit's order, and
               rd_lo_sign_zero directly before w_extend: 60
obligations    the frame's 16, four a query in slot order (memory.md §2.4); then, under m_pc,
               rd_lo_hi_range rd_lo_lo_range rd_hi_hi_range rd_hi_lo_range next_pc_hi_range
               next_pc_lo_range on RANGE16; last, decode_row on DECODER
channels       RANGE16, table V[range16], counted by W[37];  DECODER, table S[0 .. 7), by W[38]
outputs        read_root, write_root, RANGE16's (num, den), DECODER's
```

74 committed columns, 22 `RANGE16` obligations (the tree at 32 leaves, 9 free) and `decode_row`,
4 and 4 leaves. `rd_lo_h16` and its two obligations are `Family::word`'s over `sel`, `rd_lo_sign`
the column after it. The fill (`prover::family_fill`'s `add_sub`) is §1's but for the frame's
chunks, which [memory.md](memory.md) §2.4 gives, and `rd_lo_sign`, which it writes 0.

**Why it is sound.** §4 holds with three substitutions. A gap's chunks put it in `[0, 2^38)` as
two 19-bit chunks do ([memory.md](memory.md) §2.4), so the memory argument is unchanged. `sel` is
a word by its two halfword bounds, as `sel_hi` is. On a live row `decode_row` makes the kind the
table's, which here holds no `W` form, so `w_extend` vanishes on every live row and nothing a live
row computes reads `rd_lo_sign`. The refusal is load-bearing, as the table's domain is for a
kind's one-hotness ([lookup.md](lookup.md) §10): a `W` form in the table would prove its high word
0 whatever its sign.

**What holds it.** `crates/checker/tests/compact.rs` holds the fill to the circuit over a guest of
every kind the compact table may hold: every gate and lookup refuses some single-cell edit, and each
twin below breaks exactly the constraint it names. `crates/prover/tests/compact.rs` proves and
verifies a node's driver ([recursion.md](recursion.md) §2.2) with `POSEIDON2` in `RX_RUN`'s place,
every shard of its statement `2^16` rows or fewer. Over that statement,
`crates/checker/tests/tamper.rs` refuses the twins: a gap chunk moved by `gap_lo_<q>` and
`rd_lo_h16` out of range by `rd_lo_hi_range`, each `Lookup { RANGE16 }`, and `rd_lo_sign = 1` by
`rd_lo_sign_zero`, `Constraint`.
