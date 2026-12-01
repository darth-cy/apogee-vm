# The execution trace

What every memory query of an execution is, when it happens and the order the trace records it in;
the emulator that produces a trace and the containers that hold one. The memory argument
([memory.md](memory.md)) and every family's frame are built on this convention.

## 1. The clock

Cycle `c` occupies the four timestamps `4c + Δ`, one per **slot** `Δ ∈ {0, 1, 2, 3}`
(`constants::memory::TS_STEP`). Every instruction is one cycle and nothing else is, so the cycle
count is the instruction count.

- **Cycles are numbered from 1.** Timestamp 0 is every address's initial write, and a read must
  strictly precede its write, so a cycle-0 pc query could not follow the value it reads.
- **The clock is 38 bits** (`TS_BITS`): every timestamp is below `2^38`, the last cycle is
  `2^36 − 1`, and the cycle that would pass it is the fatal `ClockOverflow`, raised before it is
  recorded.

## 2. Address spaces

| Tag | Space | Address | At timestamp 0 |
| --- | --- | --- | --- |
| 1 | `REG` | a register index, `0..32`; its value 64 bits, two words | 0, `x0` included |
| 2 | `RAM` | the byte address of a 4-aligned word in RAM, a public window or the advice region | the image's bytes in RAM, 0 past them; the public input's and the advice's layouts; 0 in the journal |
| 3 | `PC` | 0 | the entry point |
| 4 | `DELEGATION` | a delegation call's frame base | nothing: a request's anchor, read by its invocation |
| 5 | `POSEIDON2` | a call's cycle, its lane pair `j` at boundary `b` the timestamp `8b + j` | nothing: the state between its rows |
| 6 | retired | | |
| 7 | retired | | |
| 8 | `FALCON` | a call's cycle, a chain's control at its stamp; `64·cycle + 17P + j`, split row `(P, j)`'s residue pair `r` at the timestamp `r` | nothing: a lattice check's chains and residues between its rows |
| 9 | `FALCON_DECODE` | a call's cycle, row `r`'s state tuple `j` at the timestamp `4r + j`, the end state's at `512 + j` | nothing: a decode call's state between its rows |
| 10 | `MPT` | a call's cycle, op `i`'s slot `s` at boundary `b` the timestamp `256i + 16b + s` | nothing: a trie program's state between its rows |
| 11 | `RX` | a call's cycle, op `i`'s slot `s` the timestamp `512i + s` ([rx.md](rx.md) §4.2) | nothing: an RX program's state between its rows; specified, not yet built |
| 12 | `RX_CONTROL` | a call's cycle, the control entering op `i` at the timestamp `512i` ([rx.md](rx.md) §4.2) | nothing: an RX program's control between its rows; specified, not yet built |

The tags are nonzero so that no real tuple is all zeros, as `x0`'s initial write would be; 6 and 7
are retired, never to be reassigned, and 13 is the tag the next space takes. Spaces 4, 5 and 8 to
12 are the precompile circuits' alone and no event is logged in them
([precompiles.md](precompiles.md) §2, §3, §6–§8). RAM is 32-bit words: a byte or halfword access
queries its word, a doubleword access its two words, and `trace::InitialMemory` is what RAM starts
from. A query's value is a `u64`: a register's 64 bits, a RAM word's 32.

## 3. A query

A memory query is one event at one address (`trace::MemoryEvent`): a **read** of `read_value`, last
written at `read_ts`, and a **write** of `write_value` at `ts = 4c + Δ`.

- A query that only reads writes back what it read: a register read or a load is one query.
- `read_ts < ts`, strictly; the gap `ts − read_ts − 1` is below `2^38`.
- Queries at distinct addresses may share a slot; two at one address never do. An address may be
  queried at two slots of a cycle — `add a0, a0, a1` reads `a0` at slot 1 and writes it at slot 3
  — which is why the log is ordered by slot.

## 4. The frame of each instruction class

Slot 0 is the pc query, every cycle: `pc` read, `next_pc` written. A register query exists for
every register field of the decoded instruction, whatever register it names, `x0` included.

| Class | Δ = 1 | Δ = 2 | Δ = 3 |
| --- | --- | --- | --- |
| `lui`, `auipc`, `jal` | | | `rd` |
| `jalr`, register-immediate | `rs1` | | `rd` |
| branches | `rs1` | `rs2` | |
| register-register, M | `rs1` | `rs2` | `rd` |
| loads but `ld` | `rs1` | the word, read | `rd` |
| `ld` | `rs1` | the low word, read | the high word, written back; `rd` |
| `sb`, `sh` | `rs1` | `rs2` | the word, the stored bytes merged in |
| `sw`, `sd` | `rs1` | `rs2`; the (low) word ← `rs2`'s low word | `sd`: the high word ← `rs2`'s high word |
| `lr` | `rs1` | `.d`: the high word, written back | the (low) word, written back; `rd` ← the value |
| `sc` | `rs1` | `rs2`; `.d`: the high word ← `rs2`'s | the (low) word ← `rs2`; `rd` ← 0 |
| AMOs | `rs1` | `rs2`; `.d`: the high word ← `op`'s | the (low) word ← `op(old, rs2)`; `rd` ← `old` |
| `fence` | | | |
| `ecall` | `a7` | `a0` (§6) | `a0` ← the result |

`ebreak` has no row (§10). A `.w` atomic reads its word and `rs2`'s low word sign-extended, and
writes `rd` the old word sign-extended; a `.d` atomic is the same over the doubleword. A row whose
slot holds two queries — an atomic's word and `rd` at slot 3 — holds them at distinct addresses. A
family's frame is the union of its instructions' queries
([memory.md](memory.md) §2). **`next_pc`** is the fall-through — `pc + 2` after a compressed
instruction, `pc + 4` otherwise — except a `jal`'s or taken branch's `pc + imm`, a `jalr`'s
`(rs1 + imm) & !1`, and the exit row's `HALT_PC` ([memory.md](memory.md) §5).

## 5. The x0 rule

`x0` is an ordinary register in the trace and a constant in the machine: it starts at 0, a read of
it is a `REG` query at address 0, and an instruction whose `rd` is `x0` logs its slot-3 write with
value 0, whatever it computed. So every query at `x0` reads and writes 0, which the x0 gadget
enforces ([memory.md](memory.md) §2).

## 6. ecall

An ecall's row is one cycle of `ADD_SUB_LUI_AUIPC`. It reads `a7` at slot 1; the rest depends on
the number ([ecall-abi.md](ecall-abi.md)):

| `a7` | Δ = 2 | `a0` written at Δ = 3 | `next_pc` | Besides |
| --- | --- | --- | --- | --- |
| `EXIT` | `a0`, the status | the status | `HALT_PC` | the execution stops |
| a delegation | `a0`, the frame base | none | fall-through | each frame word read and written at slot 0, the frame family's, and a Falcon call's arrays, a decode call's polynomial and source words, or a trie program's ops and blocks accessed there after it; the call, the arrays, the decode call with its words, or each op and each hash op of the program, recorded in each of its families' buffers ([precompiles.md](precompiles.md) §1) |
| any other | none | `-ENOSYS` | fall-through | no proof admits the row ([ecall-abi.md](ecall-abi.md) §4) |

## 7. The order of the log

Events are recorded in cycle order and, within a cycle, by slot and then by role: the pc query,
then one query per role the row has, in `trace::ROLES` order:

| Role | Slot | Space | What |
| --- | --- | --- | --- |
| `rs1` | 1 | `REG` | `rs1`; an ecall's `a7` |
| `rs2` | 2 | `REG` | `rs2`; an ecall's argument `a0` |
| `load` | 2 | `RAM` | a load's word; a word or doubleword store's low word; a `.d` atomic's high word |
| `ram` | 3 | `RAM` | a sub-word store's word; a doubleword load's or store's high word; an atomic's word |
| `rd` | 3 | `REG` | `rd`; an ecall's result `a0` |

A delegation call's frame events, at slot 0, follow the pc query and precede the roles.
`ROLES` is in slot order, so the log is in timestamp order, which `MemoryState::record` asserts;
`trace::Row::present` holds one bit per role in a `u8`, and no two roles share a `(space, slot)`
pair. The atomics family keeps its word at slot 3 for every instruction, `lr` included, so one
frame serves the whole A extension.

## 8. Routing

Every cycle goes to the one family whose decoded table claims its pc ([program.md](program.md) §4);
a pc no table claims, or one claimed by a family not its instruction's, panics the tracer.

## 9. The trace-level memory check

`MemoryEventLog::self_check(&InitialMemory)` runs the memory argument natively over a whole log.
First the timestamp rules: every address one its space has, every timestamp on the clock and in
order, every read before its write, one query per address and timestamp. Then the balance: as
multisets of `(space, address, timestamp, value)`, an initial write at timestamp 0 of every touched
address plus every query's write equals every query's read plus a teardown read of every address's
last write. With one write per address and timestamp and no negative gap, this pairs each read
with the last write before it: sequential consistency. What it cannot see:

- Teardown is each address's last write, taken from the log, so everything after an address's last
  honest query balances by construction: a final value changed, a final query moved later or
  added, trailing cycles removed. In a proof the final values are the boundary scalars and the
  window families' teardown columns, fixed before any memory challenge, and the verifier fixes
  `x0`'s and the pc's ([memory.md](memory.md) §4, §5).

## 10. The emulator

`crates/emulator` runs RV64IMAC on one hart over a `ProgramImage`, with no interrupts and no
privilege levels; `aq`/`rl` and `fence` order nothing. `emulator::run` returns an `Execution`: the
registers, the exit status, the cycle count and the public values. `emulator::trace_run` returns
the family buffers, the `MemoryEventLog` and the `CycleProfile` too, and `emulator::StreamingRun`,
the prover's pull-based tracer, hands over a family's buffer as a `ShardChunk` the moment it reaches
its height ([streaming.md](streaming.md) §2). The three differ only in what records a cycle, and a
run is a pure function of `(image, io)`, with no clock, randomness or threads, so two runs cut the
same shards. A nonzero exit status is an execution, not an executor error: the emulator reports it,
and the prover and the verifier refuse it ([proof.md](proof.md) §6, step 0).

**The cycle cap.** `emulator::run_bounded(image, io, max_cycles)` and
`StreamingRun::new_bounded(…, max_cycles)` are `run` and `StreamingRun::new` stopped once a run
passes `max_cycles` cycles: the cycle that would be number `max_cycles + 1` is the fatal
`CycleLimit { limit }`, raised before it is recorded, so a guest that never exits is stopped. The
cap is checked where the clock is, in the same per-cycle comparison against the lower of the cap
and the clock's last cycle `2^36 − 1` (§1); a cap the clock reaches first leaves `ClockOverflow`.
`run` is `run_bounded` at `u64::MAX`, unchanged, and the cap costs nothing measurable: over
`guests/amazon`'s batch from `crates/emulator/tests/guests.rs`, 3,860,659 cycles, in a release
build on an Apple M5 Pro on 2026-11-24, the medians of 15 runs are 67.4 ms for `run`, 67.5 ms for
`run_bounded` and 67.1 ms for `run` before the cap, 57 MHz each.

Four points differ from a hosted RV64IMAC. `sc` always succeeds, storing and writing 0, as the
circuits do ([memory-ops.md](memory-ops.md)). A misaligned halfword, word or doubleword access is
fatal, never split. Every address is below `2^32`: an effective address at or above it is the
fatal `OutOfBounds`, a jump target `NotAnInstruction`. The instruction stream is the image decoded at load, so a store into `.text` changes
RAM and not what executes.

Every other stop is a fatal `EmuError`, and `run` and `trace_run` return no trace beside one:
`NotAnInstruction` (the all-zero halfword included), `IllegalInstruction`, `Ebreak`, `Misaligned`,
`OutOfBounds` (an access outside [ecall-abi.md](ecall-abi.md) §5's regions, or an advice word past
what the host supplied), `ClockOverflow`, `CycleLimit` under a cap, and `PublicInputTooLong` and
`JournalTooLong` (the input, or the journal's length word at exit, above a window's payload). An
unassigned ecall number is not an error but `-ENOSYS` (§6).

There is no second executor: `crates/emulator/tests/trace.rs` restates §4's table and checks every
traced row against it, and §9's check and the checker's multiset, memory and family-row suites hold
the rest.

## 11. Trace containers

`crates/trace` holds what an execution leaves; the emulator is its only producer.

- **Family buffers.** `trace::FamilyTraces` holds one buffer per family of the `VmConfig`. A
  `FamilyTrace`, empty for a window family, is raw live rows, column-major, in small integer types:
  `cycle`, `pc`, `next_pc`, `present`, and per role `addr`, `read_ts`, `read_value`,
  `write_value`; no padding, no polynomial. A row stores everything its queries carry but a write
  timestamp, `4c + Δ`, and the pc query's read timestamp, `4(c − 1)`. A delegation family's is a
  `DelegationTrace`: per entry, its requesting cycle, its base, each of its words' query and its
  carry, an entry being what `constants::delegation::Per` names: a call (`Per::Call`), a Falcon
  call's arrays (`Per::Arrays`), a decode call (`Per::Decode`), an op of a trie program
  (`Per::Op`) or a hash op of one (`Per::Hash`). A decode call's entry and an op's have a fixed
  width, the decode call's source slots past the words it read and a JOIN's block slots
  `Query::ABSENT`, which no event records ([precompiles.md](precompiles.md) §6.7, §8.4).
- **`RowSlice`.** One shard's rows, `[i·h, min((i + 1)·h, len))`, borrowed: what the memory column
  builders read, never the log ([memory.md](memory.md) §2). A delegation shard's is a `FrameSlice`
  of its entries, `h` over the family's rows an entry of them, or for `RX_ARITH` and `RX_CHAL` the
  whole calls the executor's flushes put in it ([rx.md](rx.md) §7).
- **`MemoryState`**, the last-access tables: each register's, the pc's and each RAM word's last
  `(ts, value)`. `O(touched addresses)`, and all the register and pc boundary,
  the RAM window list (`trace::init_windows`) and the window families' teardown need.
- **`MemoryEventLog`**, the events and a `MemoryState`: `O(cycles)`, kept only by `trace_run`, read
  by §9's check, the `TraceArchive` and `checker::memory_columns_from_log`, the independent reading
  the column builders are held to.
- **`TraceArchive`**, the post-execution snapshot: buffers, log, profile, public values and advice.
  Its file is two `postcard` values, five phase sections and then their timings, so the
  deterministic payload is a byte prefix of it, and only a canonical encoding of self-consistent
  parts is read back. No proving path reads one; `checker::TamperHarness` and the retained archived
  path do ([streaming.md](streaming.md) §6).
- **`CycleProfile`, `ShardPlan`.** The profile counts rows per family, cycles for a cycle-owning
  family, summing to the cycle count, and 0 for a window family, and keeps each call's entry count
  of `RX_ARITH` and `RX_CHAL`, whose shards hold whole calls. `trace::plan_shards` is
  `⌈count / height⌉` per family but those two, whose count is the flushes it replays over their
  calls ([rx.md](rx.md) §7); a window family plans 0 there, its count being the prover's
  ([streaming.md](streaming.md) §4).
