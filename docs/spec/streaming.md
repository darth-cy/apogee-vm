# The streaming prover

How one execution becomes its opened batches, handed over one at a time, or, collected, a
`BlockProof`: the guest runs twice, and a fixed number of workers prove its shards as the executor
fills them. The block is [proof.md](proof.md)'s, and its bytes do not depend on the schedule; this
page fixes when each column exists, and so what a proof costs, and how the same witness is checked
against its circuits without a proof (§7).

## 1. The prover, and what it costs

`prover::prove_block_streaming(setup, io, k, max_in_flight, handover, layer)` proves a block, at
the layer its caller gives ([proof.md](proof.md) §2), in batches of `K = k` positions (§2), with
`max_in_flight` shards worked at once in either pass, and hands each batch to `handover` once it
is opened, a `BatchReady` that owns what it holds ([orchestration.md](orchestration.md) §2). It
returns a `BlockSummary`, never a `BlockProof`: the block's closing inputs, its header and `z_n`
([orchestration.md](orchestration.md) §2); its key's handle, the key's identity; its claim,
`(identity, io)`; its batches' count; and its `StreamingReport`. That is a server's entry point: a
block slot hands each batch to the queue and keeps nothing of it, and no `BlockProof` of the block
exists ([orchestration.md](orchestration.md) §4.1). A standalone caller collects the batches
explicitly: `prover::Collect`, a hook that keeps every `BatchReady` it is handed, and
`Collect::into_block(summary)`, the `BlockProof` of the header, the batches' positions in batch
order, which spell the statement's order, windows and memory commitments, their proofs and their
openings. `host::prove` is the two at layer 0, over the `ProverSetup` that `host::setup` builds
from an ELF, at its caller's `K`, and returns the block. A layer above 256 is refused as
`ProverError::Layer`, and a `k` outside 1 to `MAX_BATCH_SHARDS` or a `max_in_flight` of 0, before
any work. The `StreamingReport` holds each pass's wall clock and the executor's time inside it, the
cycle and shard counts, each pass's bound on the shards in flight and the most worked at once, `K`
and the batches' count, the most proved shards held at once, the openings' wall clock and the part
of it after the last shard was proved, and the claims the pause rule held back (§2).

Its working memory follows the shards in flight and `K`, not the shard or cycle count: its setup, a
partial buffer per family (§4), the last-access tables (§3), at most `max_in_flight` shards being
worked and one filled shard's rows per family waiting, however many one call fills (§4, §5), and
the statement, at most the row cap's (§2). Beside it, pass 2
holds each proved shard's held part, its proof among it, until its batch is opened and handed over,
at most `2K` shards by the pause rule (§2), and one opening at a time works over a batch of at most
`K`. The executor's whole
output, `emulator::trace_run`'s buffers and event log at about 300 bytes a cycle, never exists;
executing twice (§2) costs time instead.

A shard costs its height times its circuit's width ([circuits.md](circuits.md) §1), however few
of its rows are live. `gkr::forward` holds every inner layer as `Fp2` elements,
`16·Σ_{k≥1} w_k·2^{n_k}` bytes over layer `k`'s width and variable count (4.2 GiB for a `2^20`
`MUL_DIV` shard, 16.4 GiB for a `2^22` `MEM_SUBWORD` one), and `gkr::prove` adds a copy of the
layer it reduces and an `eq` table. A pass-2 worker proves a shard in three stages: the **fill**,
which reads the shard's rows into every base column, the multiplicities among them, and lets the
rows go; the **commitments**, of the `M` and `W` columns, whose openers the shard keeps for its
opening; and the **GKR pass**, over the columns and the layers above them. What a shard keeps from
its GKR pass to its batch's opening is its **held part**: its committed columns in their compact
backing, at most 8 bytes an entry, its `M` and `W` openers, and its proof, point, values and
digest; its inner layers go with its GKR pass, and no third execution is needed. The opening drops
the columns and openers, and the proof waits with the batch's opening until the batch is handed
over (§2). A pass-1 worker fills a shard
and commits its `M` columns, as a window round's task does over the final state (§2), and proves
nothing, so holds less.

None of it is estimated at run time. A deployment measures, for each family it supports at its
standard height ([circuits.md](circuits.md) §1.1), a shard's pass-1 and pass-2 peaks and its held
part; derives from the format the most an opening holds over every batch it admits, any mix and
order of at most `K` supported shards; and sizes its servers from those once, at start (§2, "What
a block costs"; [orchestration.md](orchestration.md) §4.4, §7.1). The prover holds each batch's
opening allowance, the opening model at the batch's own schedule, to that bound before it opens
the batch, a limit its hook carries (`Handover::limits`), and refuses one above it as
`ProverError::Sizing`, a defect of the derivation, never a wait.

## 2. The two passes

```text
pass 1                                       pass 2, in batches of K positions
  execute; for each shard as it fills:         execute again; for each shard as it fills, its
    fill it, commit its M columns,               claim once the pause rule admits it:
    keep the commitment, drop the rest           fill every column, commit M and W, prove it,
                                                 keep its proof and its held part; if it
                                                 completes its batch, open it, hand it over
  at exit: the window shards' M commitments,   at exit: the window families' shards, the
    the statement in execution order, G1–G9,     batches they complete, the block's summary
    each batch's boundary state, the closing
    inputs
```

Each pass drives a fresh `emulator::StreamingRun`, which hands over a family's buffer as a
`ShardChunk` the moment it reaches the family's height (§4); the workers of §5 take the chunks.

**Pass 1** runs the execution to its end, the worker that claims a filled shard running its
family's fill and committing the `M` columns among it (`prover::memory_commitment_of`), no
multiplicities built; it records the order the chunks arrive in. **The row cap holds as it runs.**
Before it keeps a filled shard's commitment, pass 1 adds the shard's height to its running
padded-row total and holds the total, with the rows of the window shards the exit will add as far
as the run knows them — `INIT_TEARDOWN`'s, the public pair's, one a supplied advice window, and one
a zero window the run has touched so far, a count the last-access tables keep as they grow (§3) —
to `2^32` ([proof.md](proof.md) §1.1), refusing the first shard past it, `ProverError::Rows`, and
stopping the run. So pass 1 never keeps more commitments than a statement at the cap has, which is
what a block slot's `E` counts ([orchestration.md](orchestration.md) §4.1). At exit it refuses an
execution whose status is not 0, `ProverError::NonzeroExit` ([proof.md](proof.md) §6, step 0): the
status exists only there, so the filled shards' commitments are spent and nothing else is, and
`host::prove` runs the guest once untraced first to spend none. Otherwise it derives the window
list, shard counts and boundary from the final state (§3) and refuses a statement of more than
`2^32` rows, `ProverError::Rows`, before committing anything more, as
`prover::statement_inputs` does on the archived path (§6). Then it asserts the counts are
`trace::plan_shards`', commits the window families' shards over the final state in rounds of at
most `max_in_flight`, and writes the statement in **execution order** ([proof.md](proof.md) §1.2):
`order` the chunks in the order they arrived, then the window families' shards by ascending family
id, each family's by index, and every list in that order. It runs G1–G9 ([proof.md](proof.md) §2)
and, in the same pass over the positions, records each batch's **boundary state**, the global
state and the cursor, its values and their seal, at its first position `jK` ([proof.md](proof.md)
§10.1), which a recursion leaf of the batch starts from, the values riding in the batch's handoff
to be held to the seal there ([recursion.md](recursion.md) §4.3): one pass for every batch. The
same pass ends at `z_n`, the last `ZERO_WINDOWS` id, which the block's closing inputs keep
([orchestration.md](orchestration.md) §2). A commitment reads no transcript, so only its place in
the absorbed order matters, not when it was computed.

**Pass 2** re-executes. The emulator is a pure function of `(image, io)`, with no clock, randomness
or threads, so it cuts the same shards in the same order; pass 2 asserts that its `CycleProfile`,
`Execution`, window list and boundary are pass 1's. Each shard gets every column, multiplicities
included, and `prover::prove_shard_columns`: its `M` and `W` columns committed again, the shard
transcript and the GKR proof, ending in the shard digest ([proof.md](proof.md) §4, §5). Proofs go
to their statement positions, each carrying its two memory roots among its outputs; the statement
lists no roots, so pass 1's statement is the block's whole ([proof.md](proof.md) §1.1). Its claims
follow statement order: the chunks as they arrive, in pass 1's order, then the window shards in
rounds.

**The batches** ([proof.md](proof.md) §5.1) are runs of `K` in statement order: batch `j` is the
positions `[jK, min((j + 1)K, n))`, `n` the statement's, `K` the caller's from 1 to
`MAX_BATCH_SHARDS`, a deployment's batch size, which its leaves verify
([orchestration.md](orchestration.md) §1.2). A batch is **complete** when every shard of it is
proved. Statement order being the order the execution fills its shards in, a batch completes as soon
as the execution has filled its shards and pass 2 proved them, mid-run, but for the batches holding
a shard that exists only at exit, a family's last, partial one or a window family's, which complete
in the tail. The partition is a function of `n` and `K` alone: no machine, schedule or shard's size
moves it, and no shard's proof depends on it.

**Openings and the handover.** Pass 2 opens its batches itself, one at a time and in batch order.
The worker whose shard completes a batch opens it once every batch before it has been opened and
handed over; a batch completed meanwhile waits, and the thread that hands one over opens the next
complete one. A window round's batches are opened by the thread that ran the round, once the
round's tasks have ended (§5), so no task of rayon's pool opens a batch or waits on a handover.
`prover::open_batch` runs over rayon beside the shards in flight: its batch transcript from the
global state digest and its shards' digests, then one Akita proof of every claim of its shards
([pcs.md](pcs.md) §7; [proof.md](proof.md) §5.2). The opening is the last use of a batch's
columns, which are dropped with it. The same thread then hands the batch to `handover`, a
`BatchReady` ([orchestration.md](orchestration.md) §2): its place in batch order and the block's
batch count; its shard proofs and opening; its part of pass 1's statement, its positions' families,
windows and memory commitments and the strings where it holds their windows, never the block's
closing inputs, which no leaf reads; `glob`; its boundary state, pass 1's at its first position,
the cursor's values beside their seal; and the key's handle and the layer. It owns all of it, each
buffer at its final length, and shares nothing with the block's slot, whose setup and key go with
the block whatever batches still wait ([orchestration.md](orchestration.md) §4.1). The hook may
block, as a queue bounded in bytes does until a leaf takes an older batch, and the next opening
waits for it to return, so its calls come one at a time, in batch order. It reads what the block
holds anyway and changes no byte of it.

**The pause rule.** A claim of a shard in batch `m` waits until batch `m − 2` has been opened and
handed over. So pass 2 keeps at most two batches live, one filling and one completing or being
opened: it holds the held parts of at most `2K` proved shards, beside its `max_in_flight` shards
being worked and one opening of at most `K`. A claim the rule holds back leaves its shard waiting,
the executor unstepped (§5). A window round takes the next shards, at most `max_in_flight` and at
least one, while the rule admits each at once. A round begins once the round before it, or the
pipeline before the first, has ended, its openings and handovers with it, so every batch before
its first shard's is complete, opened and handed over, and that shard is admitted: no round's task
waits, as a task on rayon's pool that did might hold the opening it waits for, and none opens or
hands over a batch, which the round's own thread does once its tasks end.

**Every wait ends.** A claim of batch `m` waits for batch `m − 2`. Claims follow statement order,
so every shard of batch `m − 2` is claimed, each proved by a worker that claims nothing first, and
the last completes it; it is opened once batch `m − 3` has been, which by induction it is; an
opening needs no claim, no lock a waiter holds and nothing of another block; and its handover
returns, the caller's queue draining without this block's later batches
([orchestration.md](orchestration.md) §4.2). A failure or a panic stops the pipeline and ends
every wait (§5). The rule counts a shard from its claim, proved or not, so it bounds what is held
whatever order the shards finish in.

**What a block costs.** With `E` the rest of a block slot: its block's program setup, the executor
at the VM's largest memory image with one filled shard's rows a supported family waiting, which
incremental emission holds whatever one call emits (§4), and the block's statement at the row cap,
which pass 1 holds as it runs (above), its closing inputs and boundary states; `W₁` and `W` the largest pass-1 and pass-2 peak of
one supported shard, `W` its held part included; `H` the largest held part of one supported shard:
its committed columns, its `M` and `W` openers, and its proof, point, values and digest; and `O_K`
the most an opening of at most `K` supported shards, in any mix and order, holds beside their held
parts, its proof included, a block proved at `s = max_in_flight` holds at most

```text
RAM_slot = E + max(s·W₁, s·W + 2K·H + O_K)
```

each term a maximum over the deployment's supported shards, `W₁`, `W` and `H` measured and `O_K`
derived over every legal batch, fixed as the deployment is frozen and never estimated at run time
([orchestration.md](orchestration.md) §4.1, §7.1). Nothing is spilled to disk.

**The opening holds pass 2's columns to pass 1's.** A batch's opening takes each shard's `M`
commitment from the statement, pass 1's, and its polynomials from pass 2's columns, so columns that
differed would give an opening the verifier refuses. Pass 2 recommits the `M` columns rather than
keep pass 1's openers through the second execution.

## 3. What survives an execution

A streaming run records no memory event. At exit `StreamingRun::finish` hands over each non-empty
partial buffer as its family's last shard, and a `StreamedExecution`: the last-access tables
(`trace::MemoryState`), the `CycleProfile` and the `Execution`
([execution-trace.md](execution-trace.md) §11). Beyond the shards' rows, the guest's inputs and
its journal, everything the statement needs is a function of that final state: the boundary
(`trace::build_boundary_finals`), `ZERO_WINDOWS`' list (`trace::init_windows`) and the window
families' teardowns ([memory.md](memory.md) §3). So a window family's shard exists only once the
execution is over (§5).

A fill reads one shard through `prover::ShardSource`, its `ShardRows` a `trace::RowSlice` (a
cycle-owning family), a `trace::FrameSlice` (a delegation family) or, for a window family alone,
the final `MemoryState`. The streaming path
builds it over a fresh chunk, `ShardSource::archived` over a slice of a `TraceArchive` (§6);
nothing else differs. Memory columns come from a shard's rows alone
([execution-trace.md](execution-trace.md) §11), and `checker::memory_columns_from_log` rebuilds
them from the event log, independently ([circuits.md](circuits.md) §3).

## 4. The shard plan

A family's rows, in the order they are appended, are cut into shards of its `VmConfig` height
`h`: shard `i` is rows `[i·h, min((i + 1)·h, len))`, the last padded to `h` with zero rows
([memory.md](memory.md) §2). `trace::plan_shards` is `⌈rows/h⌉` per family over the
`CycleProfile`, a cycle-owning family's rows being its cycles and a delegation family's its entries
times its rows an entry, so a family the execution never reached has no shard. A delegation shard
is whole entries, a call's, a call's arrays, an op's or a hash op's: `h` over the rows an entry of
them, a power of two dividing `h`. A trie program's ops may straddle shards, each op carrying what
its rows start from ([precompiles.md](precompiles.md) §6.7). An RX call's `RX_ARITH` and `RX_CHAL`
entries may not: each family's are pushed whole, its buffer flushed first where they would not fit,
so those two plan by calls, not `⌈rows/h⌉`: the profile keeps each call's entry count of them,
`plan_shards` replays the flushes over those, and `FrameSlice::shard` cuts an archived buffer by
the same replay over its calls ([rx.md](rx.md) §7). A window family plans 0; its shards
are windows ([memory.md](memory.md) §3), counted by `shard_counts` in `crates/prover/src/lib.rs`: one
`INIT_TEARDOWN` shard and one of each public window whatever the execution did, a `ZERO_WINDOWS`
shard per entry of `init_windows`, and one per advice window supplied
(`trace::advice_window_count`). The counts are the statement's `shard_counts`
([proof.md](proof.md) §1).

**The flush.** `StreamingRun` makes the cut as it runs. After a cycle is recorded, a buffer that
has reached `h` rows is handed over as `ShardChunk { family, index, rows }`, `index` the count of
its family's shards handed over before it, and replaced by an empty one; a delegation buffer
holding a shard's entries likewise, its chunk carrying them in `calls`. A cycle appends one row, to
its owning family's buffer, and a delegation call one entry to each of its families, or one per op
and per hash op of its program, each pushed and flushed in turn, so a buffer reaches `h` without
passing it and no entry is split, and `index` is `rows/h − 1`. An RX call's `RX_ARITH` and
`RX_CHAL` entries go in together instead, their buffer handed over short first where they would not
fit, so such a family's `index` counts its flushes. At exit `finish` hands over the partial
buffers. Chunks arrive in fill order, which pass 1 records as the statement's order
([proof.md](proof.md) §1.2) and pass 2's execution repeats, and pass 1 asserts that each family's
count is the plan's.

**Emission is incremental.** One step can fill many buffers of one family. A trie call's entries
fit one shard of each of its families only up to `h` ops of `MPT_NODES` and `h/16` hash ops of
`MPT_ROUNDS`, 4,096 at `2^16`, which the SDK's `Trie::root` keeps every call within
([precompiles.md](precompiles.md) §6.3), but a raw `MPT_ROOT` call may run `2^20` ops (§6.4 there),
many shards of each; an RX call's `RX_IO` and `RX_ROUNDS` entries fill as many shards as they take,
and its `RX_ARITH` or `RX_CHAL` entries two where a buffer handed over short is followed by a call
of exactly a shard's entries. So a flush never stacks a family's filled shards: where the family
already has a filled shard no worker has claimed, the run **suspends** at that flush, mid-call if
need be, its full buffer kept and the call's place, the op or entry it reached, held in the
`StreamingRun`; the stepping worker leaves with a shard, and the next claim that finds nothing
waiting resumes the step there (§5). A family holds at most one filled shard waiting and its
buffer, whatever one call emits, which is what a block slot's `E` counts
([orchestration.md](orchestration.md) §4.1); a suspended call emits the same entries in the same
order as one run through, so the shards, their fill order and every byte are unchanged. A node slot
runs the same rule over RX's calls, where a class keeps each RX family to one shard
([orchestration.md](orchestration.md) §1.1) and no flush suspends.

## 5. The pipeline

`pipeline` (`crates/prover/src/streaming.rs`) runs both passes: `max_in_flight` workers under
`std::thread::scope` and one `std::sync::Mutex` around a `Source`, which holds the executor, the
filled shards no worker has claimed, and the counts. Under the lock a worker gives back its shard
and claims the next: a waiting one, or else it steps the executor itself until a buffer fills
(`Source::next`, the only place the guest runs). Outside the lock it builds the shard's columns,
works it and drops all of it but its held part (§1), and, where its shard completes a batch, opens
the batch and hands it over (§2) before it gives the shard back. These are the prover's only
threads. Beside the pipeline's lock, pass 2 places a proved shard and takes a complete batch under
one more, `prover::eager`'s, which is never held while a shard is worked or a batch opened or
handed over, nor while another lock is taken: a claim takes it inside the pipeline's to read the
pause rule, and nothing takes the two the other way (§2). Within a shard, parallelism is rayon
over data.

| held | bound | by |
| --- | --- | --- |
| claimed shards, and all built from them | `max_in_flight` | one a worker, in pass 2 its rows only until its fill has read them (§1); asserted in `Source::claim` |
| filled, unclaimed shards | rows only, at most one per family | the executor steps only for a claim with nothing waiting, and a flush onto a family with one waiting suspends the step, mid-call if need be, until a claim takes it (§4); asserted in `Source::admit`. A claim the pause rule holds back leaves its shard waiting, so the executor waits with it |
| proved shards' held parts | at most `2K`, two batches' | held from a shard's GKR pass to its batch's opening; a claim of batch `m` waits until batch `m − 2` has been opened and handed over (§2) |
| openings running | one, of at most `K` shards, then its handover | `prover::eager`: batches open one at a time, in batch order, each once the one before it is handed over (§2) |

The executor never runs ahead of demand, and no worker waits for another: a slow shard holds one
worker, and an opening and its handover the worker that runs them, its place in the window held
until they end; only a claim the pause rule holds back waits, for an opening and its handover (§2).
The workers are not rayon threads. A shard's forward pass and sumchecks run on rayon's global pool,
so `RAYON_NUM_THREADS` sets the cores the shards share, and a worker blocked in that work cannot
take a second shard as a rayon thread waiting in a nested join would. Fills run on the workers' own
threads, one each, so up to `RAYON_NUM_THREADS + max_in_flight` threads are runnable. Fork-join
cannot express this: below one shard per core, a round waits for its slowest shard.

- **The block is independent of the schedule.** A shard's proof is a function of the global state
  and its own columns, its transcript a fresh sponge seeded with the digest ([proof.md](proof.md)
  §4), and a batch's opening of its shards' digests, columns and points, in a sponge of its own,
  the batches runs of `K` in statement order (§2), so neither when a batch is opened nor how long
  its handover blocks reaches anything; no proof depends on the thread count
  ([gkr.md](gkr.md) §5); proofs and openings are placed by statement position and batch.
  `crates/prover/tests/streaming.rs` compares the bytes at 1 and 8 in flight.
- **The failure returned is the earliest in fill order**, at any worker count: claims follow fill
  order, a claimed shard is worked to its end, a failure stops later claims (`Source::fail`), and
  an executor failure ranks after every shard it filled.
- **No deadlock**: the lock is never held while a shard is worked or taken twice by one worker,
  and nothing waits under it but the executor's step. A suspended step holds no lock and waits for
  nothing but a claim, which takes the waiting shard and so frees its family's flush (§4). A claim
  the pause rule holds back waits outside it, for an earlier batch's opening and handover, which
  need no claim; a failure or a panic ends the wait (§2).
- **A panic** stops the claims, through a drop guard (`StopOnPanic`) or, inside the executor, the
  poisoned lock; the shards in flight finish, and the panic is re-raised as itself.

The window families' shards follow the pipeline, built from the final state in rayon rounds of
at most `max_in_flight` and under the pause rule (§2), which are all that a `ThreadPool::install`
around the call bounds; the batches a round completes are opened and handed over, in batch order,
by the thread that ran the round once its tasks have ended, so no task of the pool waits on a
handover (§2).

**The knob.** `max_in_flight`, `s`, at least 1, is an argument because only the caller knows the
machine: a server's block slots are sized at it ([orchestration.md](orchestration.md) §4.1,
§4.4), and `host::prove` takes it from its caller. Both passes run at it, and it moves no byte
(above).
`prover::DEFAULT_MAX_IN_FLIGHT`, 8, is what every proving path in the repository passes, a
calibration to re-derive from the frozen-deployment release test.
`StreamingReport::pass1_max_in_flight` and `pass2_max_in_flight` are the two passes' bounds, the
second 0 where no pass 2 ran (§7), and `peak_in_flight` the most shards claimed or in one round at
once in either pass; each pass's own peak is its `pass 1 done` or `pass 2 done` log line's
([tools.md](../tools.md) §3).

## 6. The retained archived path

`emulator::trace_run` keeps a whole execution, every buffer and the `MemoryEventLog`, and
`trace::TraceArchive::from_execution` holds it ([execution-trace.md](execution-trace.md) §11).
The per-shard component reads one through `ShardSource::archived`, with the same fills and shard
proving: `prover::statement_inputs` (counts, order, windows, boundary, every shard's memory
commitment), `global_commit_phase`, `shard_columns`, `prove_shard`, `prove_shard_columns` and
`open_batch`. `checker::TamperHarness` is built on it
([circuits.md](circuits.md) §3): it writes changed cells into shards' columns, re-runs the global
commit phase where a tamper moves the boundary, and re-proves, which needs an execution held still
and read twice. Streaming has no such seam: pass 2 rebuilds, by re-executing, the columns pass 1
read, so a cell changed in either pass would contradict the other. A changed `M` column is
recommitted in that fresh global phase, which moves every challenge.

`prover::prove_block(setup, archive, plan, k, resume, layer)`, `advance(setup, archive, until, k,
resume, layer)` and `finish(archive)` prove a block from an archive at `layer`, in batches of
`K = k` (§2): under the same `K` and layer, the streaming path's block over the same execution,
byte for byte, `statement_inputs` writing the statement in the order the streaming run hands its
shards over, which the archive's execution fixes (§4). `crates/prover/tests/block.rs` holds the
two equal, and nothing else calls them. `prove_block` refuses a plan that is not `plan_shards` of
the archive's profile. `advance` fills the archive's four later phase sections in order, timing
each, and decodes any it already holds, so an imported archive resumes, only at the layer and
under the key it was begun with, and its openings as `resume` says. The global transcript reads two
things its statement does not carry, G1's layer and G5's identity, which binds G2's config and the
rest of the key ([proof.md](proof.md) §2, [program.md](program.md) §8): `PostCommit` records both,
and `advance` refuses, `ProverError::Archive`, one begun at another layer or under another key, or
whose statement breaks the occurrence rule under the key's config ([proof.md](proof.md) §1.2),
before it reads the sections after it.

**A retry's openings.** The batch transcripts read the batches' ranges (§2,
[proof.md](proof.md) §5.2), which `PostOpening` holds with the `K` that cut them. Nothing before
them reads `K`: the global transcript absorbs the statement, the layer and the key, and a shard's
transcript forks from the digest and ends at S5 over its own columns, so its GKR pass, `PostGkr`'s
entry, and its proof and digest are the same under every `K`. So openings another `K` cut are a
retry's choice, `prover::Resume`:

- `Refuse`, the default, keeps openings that are `K`'s batches, whatever `K` recorded them, and
  refuses any other, `ProverError::Archive`, as it does a section that does not decode;
- `Rebuild` keeps openings that decode and are `K`'s batches, and empties any other section, one
  that does not decode among them, with `Final` (`TraceArchive::truncate`, the filled phases staying
  a prefix), then opens every batch again under `K` from `PostGkr`, one at a time in batch order,
  as a resumed archive does. It never needs `PostOpening` to decode.

An archive holding no openings opens under `K` whatever `resume` says.

**One layout.** `PostOpening` begins with the marker `u32::MAX` and its layout's version, 2, and a
section of another version, or without the marker, does not decode. An archive of an earlier layout
is refused at `PostCommit`, before any section after it is read: its statement has no `order`, and
read as one its window list stands where `order` does, `count(ZERO_WINDOWS)` entries where the
counts sum to at least three more, `INIT_TEARDOWN`'s and the public pair's
([memory.md](memory.md) §3.5), so the occurrence rule refuses it wherever its bytes decode at all,
`ProverError::Archive` either way. Truncated to its execution, it is proved again.

`Final` is written from `PostOpening`'s batches, and `prove_block` refuses, as
`ProverError::Archive` and not by a panic, a final block `BlockProof::shape` refuses. The setup
prefix (`pcs::shared_setup`) and `PROTOCOL_VERSION` are the build's. A stopped streaming run starts
again. No column is stored: a phase rebuilds them from the archive. Its batches open as §2's do but
for the pause rule, the archive being held whole: where `advance` makes both the GKR passes and the
openings, a batch is opened as soon as its shards' GKR passes are done, beside the later shards',
by the rayon task whose shard completed it, one opening at a time, its shards' groups recommitted
from columns rebuilt from the archive. `PostGkr` is filled when the last GKR pass is done and
`PostOpening` when the last opening is, each timed over its own span of that region. An archive
resumed after `PostGkr` has every batch complete, and opens them one at a time in batch order: the
openings at the end, which `tests/block.rs` holds to the eager ones byte for byte. The sections, in
[proof.md](proof.md) §9's encodings, each refusing a byte too many or too few:

| section | content |
| --- | --- |
| `PostCommit` | the layer `u32` and the key's identity `Fp[8]` it was begun under, G1's and G5's; the statement's `PublicInputs` bytes, its order and memory commitments in; the global transcript after G9 as its `postcard` snapshot ([transcript.md](transcript.md) §3); the five memory challenges; the digest |
| `PostGkr` | per shard, in statement order: family `u32`, index `u32`, `ts_start` and `ts_end` `u64`, the witness commitment, the outputs, the GKR proof, the base claims' point, the shard transcript's snapshot after the GKR proof |
| `PostOpening` | the marker `u32::MAX` and the layout's version `u32`, 2; `K` `u32`, 1 to `MAX_BATCH_SHARDS`; each shard's `ShardProof` bytes, then the batches as `BlockProof` encodes its `openings` |
| `Final` | the `PublicInputs` bytes, then the proofs, then the batches |

## 7. The circuit check

`host::check(setup, io, max_in_flight, max_cycles) -> Result<CheckReport, CheckFailure>` holds
the execution a proof would be made of to every circuit the proof would be verified by,
committing and proving nothing. A Prover Host runs it on each candidate batch, so a batch whose
proof would fail is refused before any proving starts: a run the executor accepts and the circuits
reject is a completeness defect of the core.

1. **The untraced run.** `emulator::run_bounded(image, io, max_cycles)` refuses a fatal run, a
   run that passes `max_cycles` cycles (`EmuError::CycleLimit { limit }`,
   [execution-trace.md](execution-trace.md) §10) and a nonzero exit status before any column
   exists, as `host::prove`'s first run does.
2. **The witness pass.** `prover::witness_block_streaming(setup, io, max_in_flight, max_cycles,
   work)` is pass 1's execution (§2) under the same cap, the same pipeline (§5) and the same
   statement record, but where pass 1 commits a shard's `M` columns it fills every column through
   the fill and multiplicities pass 2's proof takes them from (`ShardWitness`) and hands them to
   `work`; window shards come after the exit, in rounds of `max_in_flight`. Its memory is §1's
   working memory without any forward pass, and nothing is held for an opening: at most
   `max_in_flight` shards' committed columns, each moved into `work`.
3. **Each shard**, as it fills: `checker::evaluate_rows` evaluates every row-local relation of
   the family's flat list on every row through the kernel, padding rows among them, and folds the
   halving lists over the rows into the circuit's outputs ([circuits.md](circuits.md) §3); then
   each channel's root pair must hold, the public windows' value columns must be the statement's
   words, and the time window must be within the clock.
4. **The statement**: `check_memory_windows`, `check_ts_windows` over every shard's record, and
   `verifier_core::verify_global_memory` over every shard's roots: the boundary in range,
   `v_10 = exit_status`, and the multiset reconciling against the register and pc boundary.

The challenges are the check's own: the five memory challenges, then `g` and `β`, squeezed from a
Poseidon2 transcript ([transcript.md](transcript.md)) that absorbs the program identity, the
public input and the advice under `CIRCUIT_CHECK`. The witness is a function of exactly those, so
no input can be chosen against the values it is checked at; each fingerprint wrongly agrees with
probability about its degree over `|Fp2|`.

| a proof's check ([proof.md](proof.md) §6) | the circuit check |
| --- | --- |
| 0, exit status 0 | the untraced run's status, and the record's |
| 2, the window rules and the payload ceiling | `check_memory_windows`; the executor refuses an input or journal past its window |
| 4, the time window | each shard's, and `check_ts_windows` over all (B4) |
| 7–8, the GKR pass | every relation on every row, exactly, rather than at a random point |
| 9, each channel's root pair | the same pairs, folded from the rows |
| 10c, the public windows | every word of the value column, rather than one evaluation |
| 10b, the boundary and the reconciliation | `verify_global_memory` itself, over the folded roots |
| 3, at most `2^32` rows | the prover's own refusal once the counts exist, `Prover(ProverError::Rows)` |
| 1, 3's lists and shapes, 5, 6, 11, B1, B3 | not checked: they read commitments, the transcript or a proof's shape, which an honest prover's columns always meet |

A refusal, `CheckFailure`, names what fails: `Execution(EmuError)`, `NonzeroExit { status }`,
`Prover(ProverError)` (a column the fill refuses, such as an unassigned ecall's row),
`Relation { family, shard, row, relation }` (the lowest row, the first relation there in relation
order), `Channel { family, shard, channel, unmatched }` (the first tuple no table row holds, from
`checker::channel_sums`, or `None` where the counts are what is wrong), `PublicValue { family,
shard, row }`, `Statement(_)`, `Memory(_)`, or `Unsupported { family, detail }`, a circuit the
evaluator cannot read, a defect of the core. A shard's failure is the earliest in fill order, as
§5's is.

**What it does not establish.** That the two passes of a proof build the same columns, which the
executor's determinism gives and pass 2 asserts; that the commitments and openings verify, which
they do for an honest prover's columns; and anything [proof.md](proof.md) §1's statement binds
that this execution does not choose: the identity a verifier holds, the key.

**Cost**, measured on 2026-11-24 on an Apple M5 Pro (18 cores, 48 GB), release build, under
`apogee-host`'s `guard.sh 8 900`, on a guest's run of 3,860,659 cycles with its execution families
at `2^20`, 22 statement shards:

| | wall | peak RSS |
| --- | --- | --- |
| `emulator::run` | 68 ms | 3.8 MB |
| `host::check`, `max_in_flight` 8 | 4.9 s, the executor 0.8 s of it | 5.3 GB |
| `host::check`, `max_in_flight` 1 | 11.9 s | 2.2 GB |
| `host::setup`, once a program | 2.1 s | 0.34 GB |

The peaks include the setup. A check's time is the prover's fill of every shard and one
evaluation of every row; its memory is the shards' committed columns, where a proof of the same
shards holds their forward passes too (§1), and each proved shard's columns until its batch is
opened (§2).
