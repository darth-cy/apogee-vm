# The program: from ELF to identity

How a guest binary becomes the static, verifier-known description of a program. `crates/loader`
reads an ELF into a `ProgramImage`, `crates/isa` decodes its instructions, and `crates/program`
routes them into per-family decoded tables, derives the `VmConfig`, commits the setup columns and
digests it all as the **program identity** (§8). Every step is a pure function of its input.

## 1. Loading

`loader::load_elf` accepts a static executable — `ELFCLASS64`, little-endian, `ET_EXEC`,
`EM_RISCV` — whose entry point and `PT_LOAD` segments lie inside guest RAM
(`constants::guest_memory`, below `2^32`) at even addresses, pairwise disjoint, with `p_filesz ≤ p_memsz`, at least one of them executable.
Anything else is a named `LoaderError`: `DynamicElf` for `ET_DYN`, `PT_DYNAMIC` or `PT_INTERP`,
`EntryNotAnInstruction` for an `e_entry` that is not the first halfword of an instruction, and the
sweep's refusals (§2).

Of a program header it reads `p_type`, `p_offset`, `p_vaddr`, `p_filesz`, `p_memsz` and the `PF_X`
bit, and nothing else: the VM has no pages, and all of RAM is addressable whatever the segments
declare. Of the section headers it reads one section, the delegation declarations, by its name
(§3), and a second, the RX programs `.apogee.rx` ([rx.md](rx.md) §3.1). The
address map, and the segment layout a guest ELF keeps for host loaders, are
[ecall-abi.md](ecall-abi.md) §5.

## 2. RVC expansion and slots

`slots` holds one `Slot` per halfword from `slot_base`, the lowest loaded address, to the end of
the highest executable segment: the slot of `pc` is `slots[(pc − slot_base)/2]`. `load_elf` sweeps
each executable segment's file bytes from its start, by the halfword at `pc`:

```text
low bits 11   pc += 4   Instruction { word: the four bytes, compressed: false }, MidInstruction
0x0000        pc += 2   NonInstruction
otherwise     pc += 2   Instruction { word: rvc::expand(halfword), compressed: true }
```

Every other halfword is `NonInstruction`. An encoding longer than 32 bits (`InstructionTooLong`),
one cut off by the end of the file bytes (`TextTruncated`) or a halfword `rvc::expand` refuses
(`RvcIllegal`) refuses the image; 32-bit words are decoded in §5.

- **Addresses are never compacted.** A `c.addi` at `0x1002` stays there and occupies two bytes,
  so linker-resolved addresses hold; `compressed`, the instruction's length, is the only record of
  whether the next pc is `pc + 2` or `pc + 4`.
- `rvc::expand` takes the C extension in its RV64 form — `c.ld`, `c.sd`, `c.ldsp`, `c.sdsp`,
  `c.addiw`, `c.addw`, `c.subw`, six-bit shift amounts, and no `c.jal` — and refuses the
  floating-point forms, the reserved code points and the `Zc*` encodings. A HINT such as
  `c.addi x0, 5` is expanded; its 32-bit form writes `x0`.
- `0x0000`, RVC's defined-illegal encoding, is not refused: LLVM pads unreachable blocks with it.
  Reaching it is fatal at run time.

**A desynchronised sweep cannot make a wrong instruction provable.** A slot is a function of the
bytes at its own pc, so every `Instruction` slot is what a hart fetching there would decode; data
that shifts the sweep off the true boundaries can only lose true instruction starts, whose pcs
then have no table row (§5), or meet an unclaimed encoding and refuse the image.
`crates/loader/tests/differential.rs` holds the guests' slots, built from source, to
`llvm-objdump`'s listing, and the expansion to LLVM's own encoder over `guests/rvc-dense`, one
sequence assembled compressed and not: a wrong expansion would be a valid proof of another program.

## 3. `ProgramImage` and its wire form

The wire form is `postcard` over `ProgramImage`'s six fields in order, with no header; every
integer but `kind` is a LEB128 varint:

```text
ProgramImage = entry ‖ n ‖ n × Segment ‖ slot_base ‖ m ‖ m × Slot ‖ d ‖ d × number ‖ r ‖ r × Program
Segment      = vaddr ‖ mem_len ‖ len ‖ bytes    mem_len is p_memsz; bytes, the p_filesz file bytes
Slot         = kind: u8 ‖ word                  kind 0 a four-byte instruction, 1 a two-byte one,
                                                2 MidInstruction, 3 NonInstruction; word 0 for 2, 3
number       a declared delegation's ecall number
Program      = c ‖ c × Record                   an RX program, its records in order
Record       = 7 × u64                          the family, then the op's fields (rx.md §3.1)
```

`delegations`, the numbers, are the `u32` records of the ELF section
`constants::delegation::SECTION`, `.apogee.delegations`, ascending and distinct: `load_elf` finds it
by name in the section headers, refuses one that is not `PROGBITS` holding whole records within the
file (`MalformedDelegations`), and reads nothing else for it, an ELF without it declaring nothing
([precompiles.md](precompiles.md) §1). The reader re-checks what `load_elf` establishes — segments
at even addresses, sorted, disjoint and inside RAM; `slot_base` the lowest segment's address; each
four-byte `Instruction` followed by its `MidInstruction`; `entry` an `Instruction` slot; the numbers
ascending and distinct; each RX record one the section may hold, and `RX_RUN` declared where a
program is — but not `slots` against the bytes. `rx`, the RX programs, are the ELF section
`constants::delegation::rx::SECTION`'s, `.apogee.rx`, none where it has none ([rx.md](rx.md) §3.1).
`artifact-dump` writes this form ([tools.md](../tools.md) §5); no prover or verifier reads it,
`host::setup` starting from the ELF.

`ProgramImage::initial_word(addr)` is the little-endian word at `addr` before the first cycle:
file bytes where a segment has them, zero elsewhere. The image column (§8) and the trace's initial
RAM values are read from it.

## 4. The instruction set and family routing

`isa::decode` takes 32-bit words only and accepts exactly RV64IMA's 87 instructions — RV64I's 52,
M's 13, A's 22 — with any value in an operand field, `x0` destinations included, and the one legal
value in every fixed field: `funct7` (`funct6` beside a six-bit shift amount), `jalr`'s `funct3`,
all of `ecall` and `ebreak`, an atomic's `.w` or `.d` width, `lr`'s `rs2 = 0`. Everything else is
a `DecodeError`: RV128 encodings, F, D, Zicsr, `fence.i`, privileged instructions. `crates/isa/tests/sweep.rs` holds it, over all `2^30`
words with low bits `11`, to accepted counts derived from the ISA's tables and to an independent
encoder.

- **`fence` is every `MISC-MEM` word with `funct3 = 000`**, `2^22` of them, whatever its `rd`,
  `rs1`, `fm`, `pred` and `succ`: the ISA has a base implementation treat a reserved setting as a
  normal fence (`llvm-objdump` prints those `<unknown>`), and on one hart a fence does nothing.
- An immediate is the value the instruction uses: sign-extended for I, S, B and J, the shifted
  word for U — sign-extended to 64 bits like every other — the amount for a shift immediate. B
  and J displacements are even by encoding; nothing asks for 4-byte alignment.

`program::row_kind`, a total function, routes an instruction to one family and one bit of that
family's mask (§6):

| id | family | mnemonics, from mask bit 0 up |
| --- | --- | --- |
| 0 | `ADD_SUB_LUI_AUIPC` | *system* (`ecall ebreak fence`), `addi auipc add sub lui addiw addw subw` |
| 1 | `JUMP_BRANCH_SLT` | `slti sltiu slt sltu beq bne blt bge bltu bgeu jalr jal` |
| 2 | `BITWISE` | `xori ori andi xor or and` |
| 3 | `MUL_DIV` | `mul mulh mulhsu mulhu div divu rem remu mulw divw divuw remw remuw slli srli srai slliw srliw sraiw sll srl sra sllw srlw sraw` |
| 4 | `MEM_WORD` | `lw sw ld sd lwu` |
| 5 | `MEM_SUBWORD` | `lb lh lbu lhu sb sh` |
| 6 | `ATOMICS` | `amoadd amoswap lr sc amoxor amoor amoand amomin amomax amominu amomaxu`, each `.w`, then each `.d` |

Within a family the 64-bit-only forms follow the forms they extend. The shifts
are a multiply or a floor division by `2^s` ([mul-div.md](mul-div.md)), which is why they route to
`MUL_DIV`.

## 5. Decoded tables

`program::decode_program(image, params)` decodes every `Instruction` slot — a word `isa::decode`
refuses fails the program, reachable or not (`NotAllOpcodesSupported`) — and builds a table for
each family of the config. An instruction family's columns are setup columns, which each cycle's
decoder lookup reads ([lookup.md](lookup.md) §10) and the identity commits (§8), as an RX family's
program table's are ([rx.md](rx.md) §3.2); other families' tables have none.

- **One row per halfword, absolute.** Row `i` is pc `2i`, and a table has exactly its family's
  height `h` (§7).
- **A live row** holds one of the family's instructions in the fields of its lookup tuple
  (`program::lookup_tuple`): `pc, next_pc, rs1, rs2, rd, imm, extra_mask`, without `imm` for
  `ATOMICS`; no tuple holds `funct3`, the mask saying more. `next_pc` is the fall-through,
  `pc + 2` or `pc + 4` by the slot's length, never a branch target. A register the form lacks is
  0; `imm` is the low word of §4's value, 0 where the form has none, or a system code (§6), and
  its sign is the mask's bit 31.
- **Every other row is padding, `Fp::MINUS_ONE` in every field** (`FamilyTable::column_poly`).
  An all-zero row would be a claimable instruction at pc 0 with an empty mask; a live field is
  below `2^32`, so no live row is the padding row.
- **Reach.** Derivation fails (`TableTooShort`) unless the family's own last instruction has
  `pc ≤ 2h − 4`; another family's code may lie beyond it. Code is linked from `RAM_ORIGIN = 2^16`,
  so a family reaches 1.9375 MiB of it at `2^20` and 7.9375 MiB at `2^22`, the largest height,
  and `ADD_SUB_LUI_AUIPC` 64 KiB at `2^16`, its compact height.
- **No word form at the compact height.** Where `ADD_SUB_LUI_AUIPC`'s height is
  `constants::family::ADD_SUB_COMPACT_HEIGHT = 2^16`, derivation fails
  (`CompactWordForm { pc, word }`) on an `addiw`, `addw` or `subw`, compressed or not, in the
  sweep that claims the slots, so the lowest such pc is named: the compact form has no sign for
  their results ([add-sub.md](add-sub.md) §6). At `2^20` and above they are rows like any other.

Every `Instruction` slot is a live row of exactly one table, and no table has another
(`check_partition`).

**Code is static.** A cycle's instruction comes from these tables, never from RAM: a store into
`.text` changes what a load reads, not what executes, and a pc that is not an `Instruction` slot
has no row, so reaching it is fatal and unprovable ([execution-trace.md](execution-trace.md) §10).

## 6. The extra mask

A tuple's last field, `family_extra_mask`, is `1 << kind | neg << 31`, the kind being the
instruction's position in its row of §4's table (`constants::extra_mask`) and `neg`
(`extra_mask::IMM_NEGATIVE`) the immediate's sign: the instruction uses the immediate sign-extended
to 64 bits, whose high word is `(2^32 − 1)·neg`. A family whose immediate can be negative commits
`neg` as the bit `imm_negative`, which its `decoded_mask_bits` gate adds at weight `2^31`. A kind is a mnemonic, except family
0's bit 0, the **system** kind, whose three instructions are told apart by `imm`
(`constants::extra_mask::system_code`): `ecall` 0, `ebreak` 1, `fence` 2. A fence's `fm`, `pred`
and `succ`, and an atomic's `aq` and `rl`, are not recorded; on one hart they order nothing.

One-hotness is the table's, not a gate's: a circuit holds each bit it extracts boolean, and the
decoder lookup, which admits only the table's rows, is what excludes an empty or many-bit mask
([lookup.md](lookup.md) §10).

## 7. `VmConfig` and heights

`verifier_core::VmConfig { families: Vec<(family, height)>, bytecode_size_words }` is a program's
static shape: its families, ascending by id (`constants::family`), each with its height, the row
count of one of its shards; an execution's shard counts are not in it. `decode_program` derives
the family set, and nothing selects it:

1. an **instruction** family (0–6), whose rows are cycles, is present when the image holds one of
   its instructions;
2. a **window** family, whose rows are memory locations — `INIT_TEARDOWN` (7), `ZERO_WINDOWS` (8),
   `PUBLIC_INPUT` (9), `PUBLIC_OUTPUT` (10), `ADVICE_WINDOWS` (11) — is always present;
3. a **delegation** family (12–14, 21–28, and RX's 29–32 of [rx.md](rx.md) once built), whose
   rows are precompile calls, is present when the image declares its number (`program::declared_delegations`: a number of `image.delegations`, §3,
   each family of the number then present, an unregistered number refused as `UnknownDelegation`;
   [precompiles.md](precompiles.md) §1).

A height is a parameter (`ProgramParams::heights`, defaulting to
`constants::family::DEFAULT_HEIGHTS`, the standard heights of [circuits.md](circuits.md) §1.1),
except the public families',
pinned at `2^12` because it places their windows ([public-values.md](public-values.md) §2). Five
things constrain it:

- the menu, `constants::family::HEIGHT_MENU`: `2^12, 2^16, 2^18, 2^20, 2^22`
  (`HeightNotOnMenu`);
- an instruction family's code (§5);
- the window rules (`verifier_core::window_height`, `WindowRule`; [memory.md](memory.md) §3.5),
  and RAM window 0, `[0, 4·h_w)`, holding every file byte of the image (`ImageOutsideWindow`): at
  the standard window height `2^18`, window 0 is the first MiB, so an image's file bytes, linked
  from `RAM_ORIGIN = 2^16`, span at most 960 KiB, a compatibility limit of every deployment, which
  its diagnostics name ([orchestration.md](orchestration.md) §1.2);
- the floor of the family's lookup channels, below which the registry has no circuit and no key
  can be built: `2^20` for an instruction family, but `ADD_SUB_LUI_AUIPC`, which also has its
  compact form at `2^16`, without its word forms (§5), and nothing at `2^18`
  ([add-sub.md](add-sub.md) §6); `2^16` for every delegation family but `POSEIDON2_ROUNDS`, which
  reads no lookup ([lookup.md](lookup.md) §3);
- for a block a deployment's recursion verifies, the family's **standard height**, one a family
  for every guest ([circuits.md](circuits.md) §1.1): the native prover and verifier take
  any height the others allow, a deployment's leaves that one alone.

`bytecode_size_words`, `2^20` (4 MiB) by default, is a declared ceiling on the words from
`RAM_ORIGIN` to the image's last file byte (`ProgramTooLarge`); no circuit reads it.

The wire form is `8k + 8` bytes; `VmConfig::from_bytes` refuses a wrong length, a family id at or
above `constants::family::COUNT` or retired (`family::RETIRED`), ids not strictly ascending, a
height off the menu, and what `window_height` refuses:

```text
k: u32 LE ‖ k × (family: u32 LE ‖ height: u32 LE) ‖ bytecode_size_words: u32 LE
```

In a transcript a config is one `VM_CONFIG` message, `[f_1 … f_k, h_1 … h_k, bytecode_size_words]`:
the second message of the identity (§8) and the first of a statement's descriptor
([proof.md](proof.md) §2).

## 8. Program identity

A digest, `ProgramIdentity`, on the wire its 8 lanes' canonical bytes in order, 64 bytes
([primitives.md](primitives.md) §1): `digest()` of a fresh transcript after these messages
(`verifier_core::identity_digest`; tag values in [transcript.md](transcript.md) §4):

| # | tag | message |
| --- | --- | --- |
| 1 | `PROGRAM_IDENTITY` | `[code_version]`: `constants::family::CODE_VERSION`, 1, the only one derivation builds (`UnsupportedCodeVersion`) |
| 2 | `VM_CONFIG` | §7's |
| 3 | `PROGRAM_ENTRY` | `[entry_pc]` |
| 4 | `SETUP_COMMITMENT` | once per family of the config, in its order: its setup commitment's payloads, empty for a family with none |
| 5 | `CIRCUIT_DIGEST` | once per family of the config, in its order: its **circuit digest**'s 8 lanes |

A family's **circuit digest** (`verifier_core::circuit_digest`) is `digest()` of a fresh transcript
after one message, `FAMILY_CIRCUIT`: its circuit as a key carries it (`verifier_core::circuit_bytes`:
the family, the artifact's bytes, the channel specs). The identity is a two-level hash, and binds
what the bytes did: two circuits with one digest are a collision of the 512-bit digest
([transcript.md](transcript.md) §5.1). A recursion node recomputes a child's identity from its
config, entry pc and setup commitments, supplied as advice, and the circuits' digests, constants of
the node program ([recursion.md](recursion.md) §4.2): about 100 permutations, where absorbing the
bytes of every circuit, 1.7 MiB for a leaf's, took about 31,000. Message 5 is stage B's identity change, and the only one: message 4's
setup commitments stay v2.0.0's, their root levels unmoved ([pcs.md](pcs.md) §5). It moves every
program's identity; a key or proof made on one side of it is refused on the other as an ordinary
identity or key mismatch, `CODE_VERSION` still 1.

A family's **setup columns** (`program::setup_columns`) are an instruction family's decoded-table
columns in tuple order, or `INIT_TEARDOWN`'s **image column** (`program::image_init_column`), row
`y` being `image.initial_word(4y)` over RAM window 0, or an RX family's program table, `RX_CHAL`'s
then its binomial table ([rx.md](rx.md) §3.2); then, for a family that reads the generic
channel, the packed generic table's 4 columns ([lookup.md](lookup.md) §9). They are committed by
Akita under the family's opening schedule (`program::setup_openers`, [pcs.md](pcs.md) §3), the key
carries the commitments, and every shard's setup columns are opened, in its batch, against its
family's ([proof.md](proof.md) §3, §5), which ties the tables a proof reads to the identity.
Computing an identity commits every setup column, so it needs every family's circuit:
`program_identity` refuses a config with a family no circuit proves at its height (`NoCircuit`).

**It binds** the entry pc; the family set, every height, `bytecode_size_words` and the code version;
every circuit that proves the config, through its digest, so a key made by another registry has
another identity and a key cached by identity is never another registry's; every instruction the sweep found, with its pc,
length, operands and kind, and that no other pc holds one; every file byte of the image (`.text`,
`.rodata`, `.data`); and the generic table. One ELF at two settings of the heights has two identities.
`crates/program/tests/identity.rs`' `every_code_and_image_byte_moves_the_identity` holds an
instruction word, a `.rodata` byte and a `.data` byte to it.

**It does not bind**:

- anything an execution chooses: its input, advice, shard counts, window list;
- memory past a segment's file bytes (`.bss`, the heap and the stack): `mem_len` enters nothing,
  and such memory starts at zero whatever is declared;
- the symbol table, which `loader::function_symbols` and `loader::symbol_names` read beside the
  image for the profiler and listings, or anything else of the ELF §1 does not read.

**A verifier takes the identity from a channel the prover does not control** and compares it with
its key's; it never sees an ELF. Against a prover-supplied identity a proof shows only that some
program ran. Whoever holds the ELF and the parameters recomputes it.
