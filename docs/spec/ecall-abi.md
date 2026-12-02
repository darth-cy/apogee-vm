# The guest ABI

The ecall convention, every ecall number, the guest's address space and the SDK over them. A guest
has no file descriptors and no I/O syscall: its public input, journal and advice are memory
([public-values.md](public-values.md)), so an ecall ends the execution or hands a frame to a
delegation.
`constants::ecall` and `constants::guest_memory` are the numbers' one home; this page describes them,
and `crates/constants/tests/memory.rs` holds `apogee.ld`'s `MEMORY` line to the map.

## 1. The calling convention

| Register | Role |
| --- | --- |
| `a7` | the number |
| `a0` | in: the one argument, the exit status or a delegation frame's base |
| `a0` | out: the result, a negated errno |

`a1`–`a5` are reserved for a call that needs more arguments; none does. An ecall preserves every
register but `a0`: its row writes no other ([execution-trace.md](execution-trace.md) §6), so the
memory argument carries the rest across it.

## 2. Syscall numbers

Every number this VM implements.

| Number | Constant | Class | What |
| --- | --- | --- | --- |
| 93 | `EXIT` | deterministic | end the execution with status `a0`'s low word, read as an `i32`: the statement's exit status. Only 0 is provable: nonzero is a failed execution, which the prover and the verifier refuse ([proof.md](proof.md) §6, step 0) |
| `0x0510` | `POSEIDON2` | deterministic | the Poseidon2-A64-C5 permutation of the 16 lanes at `a0`, two little-endian words each, in place; a lane read mod `p`, written canonical |
| `0x0511` | `MUL_DIV_U256` | deterministic | `a`, `b`, `d` at `a0`, eight little-endian words each, become `⌊a·b/d⌋`, `a·b mod d`, `d`; the caller owes `d ≠ 0` and a quotient below `2^256`, which the emulator refuses as `DelegationFrame` |
| `0x0514` | `FALCON512` | deterministic | the Falcon-512 lattice check over the 5 words at `a0`: the addresses of `h`, `s2` and `c`, 512 `u16` coefficients each, every one read mod `q = 12289`, then `‖s1‖²`'s low and high words, written, `s1 = (c − s2·h) mod (q, x^512 + 1)` centered; the caller owes word-aligned arrays disjoint from each other and the frame, which the emulator refuses as `DelegationFrame` ([precompiles.md](precompiles.md) §7) |
| `0x0515` | `FALCON512_SAMPLE` | deterministic | the 8 lanes at `a0`, two little-endian words each, each below `808·q^4`, become their four base-`q` digits in place, two `u16` a word; a lane at or above the bound is refused as `DelegationFrame` ([precompiles.md](precompiles.md) §9) |
| `0x0516` | `FALCON512_DECODE` | deterministic | the 4 words at `a0`, a source's and a polynomial's addresses, the mode (0 a key's `h`, 1 a signature's compressed `s2`) and a word written: the encoding at the source decoded into 512 coefficients below `q`, a `u16` each, at the polynomial, `‖s2‖²` and the stream's end written over the last two words; a malformed encoding, and misaligned or overlapping addresses, are refused as `DelegationFrame` ([precompiles.md](precompiles.md) §8) |
| `0x0517` | `MPT_ROOT` | deterministic | the 18 words at `a0`, an op program's address and its count `n`, get the program's value over words 2–17, a crit-bit trie's root as 8 lanes, two little-endian words each, canonical; the caller owes `1 ≤ n ≤ 2^20` word-aligned ops whose info words decode, word-aligned blocks, each park taken by exactly one later JOIN and no word read twice, and the emulator refuses any other program as `DelegationFrame` ([precompiles.md](precompiles.md) §6.4) |
| `0x0518` | `RX_RUN` | deterministic | the recursion coprocessor, for a node program only: the 4 words at `a0`, a program's first op, its op count below `2^20`, a data pointer and 0, run that straight-line program of the image's `.apogee.rx` over `Fp2`, the transcript built in; specified in [rx.md](rx.md), the SDK's `guest_sdk::rx::rx_run`; a call whose caller owes otherwise (rx.md §4.1) is refused as `DelegationFrame` |

A class says who chooses the result. **deterministic**: a function of the guest's own state, which
a circuit proves. **advice**: chosen by the prover; no number has it. A proof admits these eight:
`ADD_SUB_LUI_AUIPC` holds an exit row's `a7` to 93, and a delegation call's row writes an anchor only
the family of its number reads ([precompiles.md](precompiles.md) §2). A delegation call preserves
`a0`, as every register; its frame is a word-aligned span a store could write, each word checked as
one, below `ADVICE_ORIGIN` (§5): a frame reaching the advice is the fatal `OutOfBounds`
([precompiles.md](precompiles.md) §1). `FALCON512`'s arrays, `FALCON512_DECODE`'s source and
`MPT_ROOT`'s ops and blocks are not their frames: each call reads them, each word checked and
bounded as a load's, and they may lie anywhere a load reaches, the advice included.

## 3. Retired numbers

| Number | Constant | Was |
| --- | --- | --- |
| 63 | none | POSIX `read(fd, buf, len)` |
| 64 | none | POSIX `write(fd, buf, len)` |
| 0x0507 | none | a delegation call: one keccak-f[1600] round over a frame at `a0` |
| 0x0508 | none | a delegation call: four SHA-256 compression rounds over a frame at `a0` |
| 0x0512 | none | a delegation call: the root of a fixed-depth Merkle path over a frame at `a0` |
| 0x0513 | none | a delegation call: Keccak-f[1600] of the 25 lanes at `a0`, in place |

A number is assigned once. A retired one is never reassigned and answers `-ENOSYS` (§4): given a
second meaning, it would run an old binary to a plausible wrong answer.

## 4. Every other number

| Constant | Value | What |
| --- | --- | --- |
| `ENOSYS` | 38 | answered as `-ENOSYS` in `a0` |

A number not in §2 answers `-ENOSYS` and falls through: the retired numbers, and every syscall a
library might make for host data — `getrandom`, `clock_gettime`, the seeding of std's
`RandomState`. Host data is prover advice, and a guest that needs it takes it from the advice
region, where checking it is visibly the guest's job. Such a call executes and cannot be proved:
the `ADD_SUB_LUI_AUIPC` fill refuses its row.

## 5. The memory map

`crates/guest-sdk/apogee.ld` declares one region, `constants::guest_memory`'s `RAM_ORIGIN` and
`RAM_LENGTH`:

```ld
MEMORY { RAM (rwx) : ORIGIN = 0x00010000, LENGTH = 0x7FFF0000 }
```

Addresses are 64-bit registers, but every address a guest reaches is below `2^32`: an effective
address at or above it is a fatal `OutOfBounds`, a jump target there `NotAnInstruction`, and the ELF's
entry and segments are refused there ([program.md](program.md) §1). The space below `2^32`:

```text
[0x0000_0000, 0x0000_8000)  hole: no family initializes it; an access is a fatal OutOfBounds
[0x0000_8000, 0x0000_C000)  public input window    PUBLIC_INPUT_ORIGIN    16 KiB
[0x0000_C000, 0x0001_0000)  journal                PUBLIC_OUTPUT_ORIGIN   16 KiB
[0x0001_0000, 0x8000_0000)  RAM                    RAM_ORIGIN, RAM_LENGTH
    0x0001_0000             .text, _start first; .rodata, .data, .bss, each page-aligned
    __heap_start            .bss's end rounded up to 16; the heap grows up from here
    0x7F80_0000             __stack_top − STACK_RESERVE (8 MiB): no heap block ends above it
    0x8000_0000             __stack_top, the initial sp; the stack grows down
[0x8000_0000, 2^32)         advice                 ADVICE_ORIGIN          up to 2^29 words
```

- A load or store reaches the four regions alike, every word carrying the `RAM` tag; the windows'
  and the advice's layouts, families and binding are [public-values.md](public-values.md) §2–§6.
  None is in the ELF, so no linker symbol names them. Advice is addressable only up to the words
  the host supplied, and not at all when it supplied none.
- The hole makes a null dereference a fatal error rather than a trace nothing could prove.
- `crates/loader` refuses a `PT_LOAD` outside RAM ([program.md](program.md) §1), and a decoded
  table's height bounds how far `.text` reaches ([program.md](program.md) §5).
- crt0's `_start` sets `sp`, zeroes `[__bss_start, __bss_end)` byte by byte, so that a zero `.bss`
  is the image's property and not the executor's, calls `main`, and exits 0 if it returns.
- Nothing detects a stack that grows past its reserve after the heap has filled below it.

### 5.1 The segment layout

A guest ELF loads under two loaders. `crates/loader` lays its `PT_LOAD`s into a flat space the
executor makes addressable whatever the headers say, with no pages and no permissions. A host loader
maps exactly the `PT_LOAD`s, page by page, at their permissions, and nothing else exists. The
headers are the image's account of its own memory, read by every tool but this VM, so `apogee.ld`
makes them true:

- **Every writable byte is declared.** `.bss` runs to `ORIGIN(RAM) + LENGTH(RAM)`, so the heap and
  the stack lie in one writable segment ending at `__stack_top`, whose file bytes stop at or before
  `.bss`, the 2 GiB reservation being `NOBITS`. Undeclared, the first stack push would fault.
- **No two segments share a page.** `.text`, `.rodata`, `.data` and `.bss` are each 4096-aligned: a
  page two mappings share takes the second's permissions, stripping execute from `.text`'s tail or
  putting zero fill on a read-only page, which a host loader refuses. The unwind tables a guest
  carries are listed in `.rodata`: unlisted, they would be an orphan the linker places itself, on
  `.text`'s page once `--gc-sections` empties `.rodata`.

`crates/loader/tests/layout.rs` holds every guest, built from source, to both by parsing its headers.

## 6. The guest-sdk surface

`crates/guest-sdk` is the guest's runtime. Only `exit` and the precompiles' shims issue an ecall;
the rest is loads and stores.

| Item | What |
| --- | --- |
| `entry!(f)` | exports the `main` crt0 calls, a wrapper calling `f` |
| `public_input()` | the public input payload, its length word clamped to the window |
| `read_input(buf)` | copies `min(buf.len(), public_input().len())` bytes and returns the count: it may return short |
| `commit(bytes)` | appends to the journal and its length word; exits 70 rather than overflow the window |
| `journal()` | what has been committed |
| `advice()` | the advice payload, its length clamped to the region; bound by nothing, so the guest checks it |
| `advice_mut()` | the same bytes, writable, the region's one borrow: a second call, or one beside `advice()`, panics |
| `as_u64s(bytes)`, `as_u64s_mut(bytes)` | 8-aligned bytes, a whole number of `u64`s, as the `u64`s they hold, each one `ld` or `sd` where it lies; any other bytes panic |
| `as_u32s(bytes)` | 4-aligned bytes, a whole number of `u32`s, as the `u32`s they hold, each one `lwu` where it lies; any other bytes panic |
| `exit(code)` | `EXIT`; publishes nothing beyond what was committed |
| allocator | bumps up from `__heap_start`, never frees; exits 71 when a block would end above `__stack_top − STACK_RESERVE` or the live `sp` |
| panic handler | exits 101 and writes nothing: a panicking guest has no proof (§2) |
| `poseidon2_permute(state)`, `Digest`, `poseidon2_compress(l, r)` | `POSEIDON2` over a `[u64; 16]`; 8 lanes, each below `p`; and the first 8 lanes of the permutation of two `Digest`s ([precompiles.md](precompiles.md) §5) |
| `U256` | a 256-bit integer; its division and `mul_div` are `MUL_DIV_U256` |
| `mpt_eval(ops)` | `MPT_ROOT` over an op program of `ops.len() / 2` ops, whose blocks may be advice read in place ([precompiles.md](precompiles.md) §5, §6.3) |
| `mpt::{leaf, record_leaf}`, `mpt::Trie::{open, root, set, set_opened, insert, remove}` | a table's crit-bit trie: a leaf, `POSEIDON2`, of a key and a value or of a record where it lies; a batch's touched keys opened from an advised proof and edited, by key or by an opened key's place, each root one `mpt_eval` ([precompiles.md](precompiles.md) §5, §6.1–§6.3) |
| `falcon512::s1_norm(h, s2, c)`, `falcon512::Poly` | `FALCON512` over three word-aligned `[u16; 512]`, which may be advice read in place: `‖s1‖²` ([precompiles.md](precompiles.md) §5) |
| `falcon512::sample(lanes)` | `FALCON512_SAMPLE` over a `[u64; 8]`, each lane below `808·q^4`, as its four base-`q` digits ([precompiles.md](precompiles.md) §5) |
| `falcon512::PublicKey::{decode, decode_into, key_digest, address, verify}` | a Falcon-512 key from its advised form, into a slot of the caller's or not, its key digest K and address, and a signature's verification under it and a context, any failure ending the execution: its decoding `FALCON512_DECODE`, its lattice check `FALCON512`, K and HashToPoint `POSEIDON2` and `FALCON512_SAMPLE` ([precompiles.md](precompiles.md) §5, §7.7) |
