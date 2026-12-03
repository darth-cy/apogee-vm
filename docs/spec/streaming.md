# The streaming prover

How one execution becomes a `BlockProof`: the guest runs twice, and a fixed number of workers
prove its shards as the executor fills them. The block is [proof.md](proof.md)'s, and its bytes do
not depend on the schedule; this page fixes when each column exists, and so what a proof costs,
and how the same witness is checked against its circuits without a proof (§7).

## 1. The prover, and what it costs

`prover::prove_block_streaming(setup, io, max_in_flight, layer)` proves every block, at the layer
its caller gives ([proof.md](proof.md) §2), one above 256 refused as `ProverError::Layer` before
any work: `host::prove` wraps it at layer 0, an app's, over the `ProverSetup` that `host::setup`
builds from an ELF. Beside the block it returns a `StreamingReport`: each pass's wall clock and
the executor's time inside it, the cycle and shard counts, each pass's bound on the shards in
flight and the most held at once, the cut (§2), and the opening batches' count, the most bytes
held for them at once, their wall clock and the part of it after the last shard was proved, and
pass 2's held cap, if any, and the claims it held back (§2).

Its working memory follows the shards in flight, not the shard or cycle count: a partial buffer
per family (§4), the last-access tables (§3), at most `max_in_flight` shards being worked and one
filled shard's rows per family waiting (§5), and the output, the `ShardProof`s. Beside it, pass 2
holds each proved shard's committed columns until its opening batch is opened, as soon as the
batch's last shard is proved (§2), within its held cap where its plan sets one (§2), and one
opening at a time works over its batch's root successor, which the cut bounds (§2). The executor's
whole output, `emulator::trace_run`'s buffers and event log at about 300 bytes a cycle, never
exists; executing twice (§2) costs time instead.

A shard costs its height times its circuit's width ([circuits.md](circuits.md) §1), however few
of its rows are live. `gkr::forward` holds every inner layer as `Fp2` elements,
`16·Σ_{k≥1} w_k·2^{n_k}` bytes over layer `k`'s width and variable count (4.2 GiB for a `2^20`
`MUL_DIV` shard, 16.4 GiB for a `2^22` `MEM_SUBWORD` one), and `gkr::prove` adds a copy of the
layer it reduces and an `eq` table. A pass-2 worker proves a shard in three stages, and
`ProverSetup::shard_bytes` is the most of them:

```text
fill        = rows + records + 8·(w_0 + 2)·2^{n_0}
commitments = 8·w_0·2^{n_0} + views + opener_M + opener_W
gkr         = 8·w_0·2^{n_0} + opener_M + opener_W
              + 16·(Σ_{k≥1} w_k·2^{n_k} + max_{k≥1} w_k·2^{n_k} + 2^{n_0})
shard_bytes = max(fill, commitments, gkr)
```

The **fill** is pass 1's (below), its columns every base column, the multiplicities among them;
it reads the shard's rows, which the worker lets go as soon as the columns are filled, so neither
later stage holds them. The **commitments** hold the base layer, every column of which is
committed, at 8 bytes an entry, the `M` opener beside the `W` one being formed, and the `A` views
`pcs::commit` reads (`commit_M`'s terms, below). The **GKR pass** holds the columns and both
openers, which the shard keeps for its opening (§2), beside its layers. An opener is charged once,
as the shard's held bound charges it (§2). Every family of the reference config of more than
`2^12` rows peaks in its GKR pass: 15.6 GiB for the `2^22` `ADD_SUB_LUI_AUIPC` shard, whose
964 MiB of rows are gone by then.

**What pass 1 holds** is less: it proves nothing, its worker filling a shard and committing the
`M` columns among them, as a window round's task does over the final state (§2).
`FamilyRegistration::pass1_shard_bytes` bounds one such shard, read from the code:

```text
pass1_shard_bytes = rows + records + 8·(w_0 + 2)·2^{n_0} + commit_M
```

| term | bytes |
| --- | --- |
| `rows`: the shard's, its worker's until it claims the next (§5) | 241 a row of an execution family, `trace::FamilyTrace`'s columns; `12 + 28·words + 8·carry` an entry of a delegation family, `trace::DelegationTrace`'s, `2^{n_0}` over its rows an entry; none for a window family, whose fill reads the final state every window shard shares. A buffer grows a row or an entry at a time and is handed over at its power of two, so it holds no more |
| `records`: an execution family's fill's, beside its columns | its decoded row, 312 a row, and while a memory column builder runs, its frame's events, a vector a row of one 40-byte `Option<MemoryEvent>` a query: 24, its block rounded up to 16, and 16 for the allocator's header; none for any other family, whose fill writes its columns from its entries |
| `8·(w_0 + 2)·2^{n_0}`: the fill's columns | every column at 8 bytes an entry, as a builder writes it, `u64` or `Fp`, or at its compacted backing's width; and two more, the one being compacted, held in both forms (`trace::column`), and one whole-height vector a builder holds beside it, the compact frame's gaps |
| `commit_M`: the `M` group's commitment under the shard's root level (`pcs::commit`) | its `A` views as NTT spectra, `16·d_A·n_A·m·4`, and the two primes' tables, `64·d_A`; the inner images, `8·n_A·d_A` a block; each outer slice's image, quotient, compression chain and payload, `5,120·n_B + 2,688` |

A slice's image digits and a block's accumulators, at most 1.4 MB a task at the root levels, are
the pool's tasks', bounded by its threads and not by the shards; the executor's buffers, the
waiting shards' rows and the final state are beside the window, as in pass 2 (§5).
`prover::pass1_window_bytes_of(families, config, counts, max_in_flight)`, which needs no key, and
`ProverSetup::pass1_window_bytes` are the `max_in_flight` largest over a statement's shards, as
`window_bytes_of` is of `shard_bytes`. A pass-1 shard is a pass-2 shard's first steps, the same
fill and the same commitment with fewer columns beside it. Over the reference profile's config
the model is at most `shard_bytes` for every family but the two public windows of `2^12` rows,
0.59 and 0.54 MiB, which count their fill beside their commitment's fixed tables, 0.38 MiB of
them, and come to 32 bytes past it: 5.4 GiB for the `2^22` `ADD_SUB_LUI_AUIPC` shard against 15.6,
1.8 GiB for a `2^20` `MUL_DIV` one against 7.2; and the reference statement's pass-1 window is
5.4 GiB at one in flight against 15.6, 15.0 GiB at eight against 49.5.

A job a worker cannot hold even idle at one shard in flight is refused,
`ProverError::Capacity { required, available }`: the bytes it needs there and the worker's usable
memory (§2). The caller may retry it on a larger worker; it is not an unsupported workload, a plan
no route or shape forms (`ProverError::Menu`, §2). The prover makes none itself: a plan for pass 2
returns it (§2).

## 2. The two passes

```text
pass 1                                       pass 2, under the cut fixed after pass 1
  execute; for each shard as it fills:         execute again; for each shard as it fills:
    fill it, commit its M columns,               fill every column, commit M and W, prove it,
    keep the commitment, drop the rest           keep its proof, its columns and its openers;
                                                 open its batch if it was the batch's last
  at exit: the window shards' M commitments,   at exit: the window families' shards, each
    the statement, then G1–G9                    opening the batch it closes, the statement's
                                                 roots, the BlockProof
```

Each pass drives a fresh `emulator::StreamingRun`, which hands over a family's buffer as a
`ShardChunk` the moment it reaches the family's height (§4); the workers of §5 take the chunks.

**Pass 1** runs the execution to its end, the worker that claims a filled shard running its
family's fill and committing the `M` columns among it (`prover::memory_commitment_of`), no
multiplicities built. At exit it refuses an execution whose status is not 0,
`ProverError::NonzeroExit` ([proof.md](proof.md) §6, step 0): the status exists only there, so the
filled shards' commitments are spent and nothing else is, and `host::prove` runs the guest once
untraced first to spend none. Otherwise it derives the window list, shard counts and boundary from
the final state (§3) and refuses a statement of more than `2^32` rows, `ProverError::Rows`
([proof.md](proof.md) §1.1), before committing anything more, as `prover::statement_inputs` does
on the archived path (§6). Then it asserts the cut equals `trace::plan_shards`, commits the window
families' shards over the final state in rounds of at most `max_in_flight`, puts every commitment
in statement order and runs G1–G9 ([proof.md](proof.md) §2). A commitment reads no transcript, so
only its place in the absorbed order matters, not when it was computed.

**Pass 2** re-executes. The emulator is a pure function of `(image, io)`, with no clock,
randomness or threads, so it cuts the same shards; pass 2 asserts that its `CycleProfile`,
`Execution`, window list and boundary are pass 1's. Each shard gets every column, multiplicities
included, and `prover::prove_shard_columns`: its `M` and `W` columns committed again, the shard
transcript and the GKR proof, ending in the shard digest ([proof.md](proof.md) §4, §5). Proofs go
to their statement positions, and `prover::public_inputs` copies each shard's two memory roots
into the statement.

**The opening batches** ([proof.md](proof.md) §5.1). `prover::opening_batches(shapes, lead, cut)`
cuts the statement's shards in order. A statement of at most `cut.per` shards whose root
successor's class is within `cut.budget` entries is one batch. Any other is cut in two runs, its
first `lead` shards and the rest, each greedily: a batch takes the next shard of its run while it
holds fewer than `cut.per` and its root successor's class stays within `cut.budget`; it is the
longest such run the planner plans ([pcs.md](pcs.md) §5), a run it refuses passed over rather
than ending the batch, and a shard alone is always a batch. The first run is the **leading window
shards**, `INIT_TEARDOWN`'s and `ZERO_WINDOWS`', which lead statement order ([proof.md](proof.md)
§1.2) and exist only at exit (§3): batch 0 ends with them, so no shard the execution fills is held
with them to the end, and the rest's first batch can close mid-run (eager openings, below). A
statement of one batch is not split: that batch holds the public windows too, so it closes at exit
wherever it ends, and a split would add an opening for nothing. Otherwise the split costs at most
one batch, none where a batch already ends at `lead`. `ProverSetup::statement_batches(counts,
cut)` is a statement's cut: its shapes, `ProverSetup::statement_shapes(counts)`, and its `lead`,
its `INIT_TEARDOWN` and `ZERO_WINDOWS` counts. The **class** is the root successor's `2^μ` entries
([pcs.md](pcs.md) §4): the witness the root fold commits, its layout's end padded to a power of
two, which is what the prover allocates (`prover::root_successor`). It grows with a batch's shards
in steps and never falls: the first shard that carries it past the budget ends the batch, and a
shard that leaves it in its class is taken, so a shard more need not cost more. An opening's
working memory follows its class and its layout (below, "An opening's memory"): 256 `POSEIDON2`
shards at `2^22` lay out about 2.6·10^10 entries before alignment, a class of at least `2^35` and
an opening of 847 GiB, and the reference block's 43 shards about 4.4·10^8, a class of at most
`2^30` and 15.09 GiB. The cut is a
function of the shards' shapes alone, their families' heights and column groups, which pass 1
fixed, and of `cut`, so the block stays independent of the schedule (§5), and no shard's proof
depends on its batch.

**The cut**, `prover::BatchCut { per, budget, menu }`, is the prover's, which the verifier never
sees: it holds a block only to `MAX_BATCH_SHARDS` ([proof.md](proof.md) §5.1), and a batch to the
shape the batch names, if any (§5.3 there). `prove_block_streaming`
fixes it after pass 1, when the statement is known, from the machine
(`ProverSetup::machine_cut`), by a pure function of three inputs, `BatchCut::for_machine`:

```text
memory   bytes: /proc/meminfo's MemTotal, lowered to the process's cgroup
         memory.max (Linux); sysctl hw.memsize (macOS)          prover::machine_memory
cores    std::thread::available_parallelism                     prover::machine_cores
window   the max_in_flight largest shard_bytes among the
         statement's shards (§1)                                ProverSetup::window_bytes

per      = clamp(4·cores, 64, MAX_BATCH_SHARDS)
budget   = max(2^26, ⌊(memory − ⌊memory/8⌋ − window) / 32⌋)  entries, the subtraction stopping at 0
```

An eighth of the memory is left to the system, the executor's tables and the allocator: the rest,
`memory − ⌊memory/8⌋`, is `prover::usable_memory(memory)`, what a worker gives its jobs. What the
window leaves, the budget shares at 32 bytes an entry of a batch's root successor class between
one running opening and the held shards: the opening about 14 at the reference block's class
(below, "An opening's memory") and about 27 where a batch's layout fills its class; the held
shards' columns and openers about 7.5 bytes an entry of a batch's successor before alignment
(measured: 1.99 GB held for 2.84·10^8 entries, 3.36 GB for 4.40·10^8), for the batch being opened
and the one filling behind it. The 32 is a budget over classes alone; what one batch's opening
holds is its model's, `prover::opening_bytes_of`. `per` follows the cores because a batch that closes
only at exit is opened after the last shard is proved, on every core: at 0.36 CPU-µs an entry of
its root successor (stage A), about 9 CPU-s a `2^20` execution shard, four shards a core hold
that tail to about one wall clock on any machine; 64, the ceiling until 2026-11-30, is the floor.
A machine whose window leaves nothing cuts at `2^26` entries, a few shards a batch. Where the
memory cannot be read, the cut is `BatchCut::DEFAULT`: `per` the ceiling and `budget`
`prover::DEFAULT_BATCH_BUDGET`, `2^30`. No dependency reads any of it: the probe is two files on
Linux and one `sysctl` call on macOS.

**The overrides.** `APOGEE_BATCH_CUT`, `per=<shards>` and `budget=<entries>` separated by a comma,
either alone, replaces what it names of the derived cut; it is read before pass 1, and one that
does not parse is `ProverError::Cut`, before any work. `prover::prove_block_streaming_batched`
takes a whole cut in place of both, and a smaller `per` is a test's way to several batches from a
small statement. `BatchCut::WHOLE`, `per` the ceiling and no budget, is the cut under which a
statement the planner plans in at most `MAX_BATCH_SHARDS` shards is one batch.

**The opening delay.** `APOGEE_OPEN_DELAY_MS`, a whole number of milliseconds, is a measurement
switch, never for production: where it is set, every batch pass 2 opens sleeps that long before its
opening starts, in the one opening's turn (below), so the batches that close meanwhile wait behind
it, held, as they do wherever openings lag their shards, and a test can make that backlog form.
It is read once a proof, before pass 1, by every entry point that runs pass 2, and one that does not
parse is `ProverError::OpenDelay`, before any work; unset, no opening sleeps. The order and the
moments batches are opened at reach no byte (§5), so it changes no proof byte, only what the report
measures: `held_bytes`, `held_waits`, and `open_ns` and `open_tail_ns`, which count the sleep.

**The cut for recursion.** A cut may carry a **menu**, `BatchCut::menu`: a list of batch shapes
([proof.md](proof.md) §5.3), a recursion class's ([orchestration.md](orchestration.md) §1.2). Under
one, `opening_batches` cuts by it in place of the two runs above:

1. from position 0, each batch `[a, b)` is the longest run of at most `cut.per` shards that a shape
   of the menu embeds — the run's kinds, in order, are the kinds at some of the shape's positions —
   among the shapes whose class, the root successor of all their positions, is within `cut.budget`;
2. it is opened under the first such shape in the menu's order, its mask the leftmost embedding:
   each shard at the first position of its kind past the last shard's;
3. a statement whose next shard no such shape embeds is refused, `ProverError::Menu`, after pass 1
   and before pass 2: that machine cannot prove the block for that menu.

A statement one shape embeds whole, within `per` and `budget`, is one batch, its leading window
shards not split off: under a menu the menu says where a batch ends. Two cuts carry one
([orchestration.md](orchestration.md) §1.1, §4): `BatchCut::for_leaf(shapes, machine)`, the
machine's cut under `shapes`, the shapes of the profiles of the block's config, a block's bound for
recursion, made once pass 1 has fixed the statement, at its own in-flight window, or, under a
deployment's pinned planning ([orchestration.md](orchestration.md) §4), over `WHOLE` in place of
the machine's cut, the same on every machine; and
`BatchCut::for_node(shape)`, `WHOLE` under the menu `[shape]`, a node's own block, whose statement
is its class's shape exactly, so one batch with every position marked. The prover, below
`recursion`, takes the shapes and not the class. A cut with no menu — `for_machine`'s, `WHOLE`,
`DEFAULT` — opens every batch under no shape; the overrides replace `per` and `budget` and keep a
menu.

**A cut is checked before any work.** `BatchCut::check` holds a cut to what a batch is opened under
and what `PostOpening`'s reader takes back (§6): `per` from 1 to `MAX_BATCH_SHARDS`, and under a
menu every shape of 1 to `MAX_BATCH_SHARDS` positions, each kind bounded ([proof.md](proof.md)
§5.3). It holds the whole menu: the planner passes over a shape it cannot plan, so no batch is
opened under one, but `PostOpening` records every shape, and one its reader refused would make an
archive its own retry refuses. Every entry point that takes a caller's cut refuses one that fails
it, `ProverError::Cut`: `prove_block` and `advance` before any work (§6),
`prove_block_streaming_batched` before pass 1, and the cut a `prove_block_streaming_planned` or
`prove_block_streaming_events` plan returns as soon as it returns, before any shard is proved. A
machine's cut passes it, overridden or not.

**The partition depends on the machine**, but for a cut no machine sets, as a pinned plan's
`WHOLE` under its deployment's shapes. Two machines, or one at two values of `max_in_flight`,
may cut one statement differently: other openings, the same statement and shard proofs, and
blocks the verifier accepts all the same ([proof.md](proof.md) §5.1). Under one cut the block is
the same at any schedule (§5), and the archived path's (§6), so on one machine the two are equal.

**Eager openings.** A batch is opened as soon as its last shard is proved, by the worker, or the
window round's task, whose shard closed it, before that worker claims its next shard.
`prover::open_batch` runs over rayon beside the shards in flight: its batch transcript from the
global state digest and its shards' digests, and its shape under a menu (O2a), then one Akita proof
of every claim of its shards and of its padding shards, which are zero and need no column
([pcs.md](pcs.md) §7; [proof.md](proof.md) §5.3). No batch waits for another: each opens in its own
transcript ([proof.md](proof.md) §5.2), and the block places the openings in batch order, which is
all the wire asks ([proof.md](proof.md) §9). One opening runs at a time, so the memory is the
window, the held shards and one batch's opening (below); a batch that closes while another is opened waits,
and batches waiting together open in batch order. The opening is the last use of a batch's columns,
which are dropped with it. `prover::prove_block_streaming_events(setup, io, max_in_flight, cut,
on_batch, layer)` is `prove_block_streaming_batched` under the cut `cut` returns, called once pass
1 has fixed the statement, with its shard counts, as the machine's cut is made then; it also hands
each batch, as it is opened, to `on_batch`: a `BatchReady`, its shard proofs, its opening, `glob`,
pass 1's statement and the
key ([orchestration.md](orchestration.md) §2), on the thread that opened it and before the next
opening begins, so the calls come one at a time, in the order the batches open. The hook reads
what the block holds anyway, and changes no byte of it.

**An opening's memory.** `prover::opening_bytes_of(kinds)`, which needs no key, is the most
`open_batch` holds at once for a batch of shards of `kinds`, or one opened under a shape of them,
its padded positions included: `pcs::open_bytes` of the batch's schedule, the peak of the opening's
simultaneous allocations ([pcs.md](pcs.md) §8.1), and the padding shards' zero openers and columns,
at most one set of each distinct kind of the shape, whatever its mask. Under every shape the
reference deployment opens, the peak is the root's fused sumcheck: the root successor, a byte an
entry of its class `c`, and 26 bytes an entry of its layout's end `L` and 16 of its binary run `B`
for its tables, beside what the root fold holds of its partials, response and successor. The held
shards' columns and `M` and `W` openers are not in it: they are `held_bytes` (below), as the key's
`S` openers are the key's. The reference block's opening is 15.09 GiB, its padding at most 0.06 of
them; the reference block padded to 67 positions under a shape of 25 `ADD_SUB_LUI_AUIPC` shards at
`2^22`, of class `2^31`, 53.94 GiB. A batch the planner refuses is `u64::MAX`: nothing opens it.

**The plan for pass 2.** `prover::prove_block_streaming_planned(setup, io, pass1_in_flight, plan,
on_batch, layer)` is `prove_block_streaming_events` with pass 2's concurrency and held cap the
caller's too: pass 1 runs at `pass1_in_flight`, then `plan` is called once, with what pass 1
fixed, a `Pass1 { counts, order }` of the statement's shard counts and its positions in the order
pass 2 claims them (the floor, below), and returns a `Pass2 { cut, max_in_flight, held }`: the cut
the shards are opened in, the shards pass 2 works at once, at least 1 (0 is the caller's bug and
panics, as `max_in_flight` 0 does at every entry point), and its held cap, `None` for none (below).
An `Err` from `plan` refuses the block there, as it is, after pass 1 and before any shard is proved:
`ProverError::Capacity` where the block does not fit its worker even at one shard in flight (§1).
Only the cut moves bytes (§5): the block is `prove_block_streaming_batched`'s under the plan's cut
at any two concurrencies and caps, and each batch is handed to `on_batch` as above. It is where a
scheduler admits pass 2, whose window, batches' openings and held floor are known only then; pass
1, which holds less (§1), may run at more shards in flight. `prove_block_streaming_events` is it
with pass 2 at its `max_in_flight` under the cut its `cut` returns and no cap,
`prove_block_streaming_batched` under a fixed cut and no hook, and `prove_block_streaming` under the
machine's cut at its `max_in_flight`.

**What pass 2 holds.** From its GKR pass to its batch's opening a shard keeps its committed
columns in their compact backing, at most 8 bytes an entry, its `M` and `W` openers, and its
point, values and digest; its inner layers go with its GKR pass, and no third execution is needed.
Shards are proved in fill order and a batch is a range of statement order, so a batch closes
mid-run only if all its shards fill mid-run, as a range of one family's full shards does with the
last of them. A batch holding a window family's shard, which exists only at exit (§3), or a
family's last, partial one closes at exit: those are opened in the tail. In a statement of
several batches no batch holds a leading window shard beside a later shard, so the execution's
first shards are not held to the end beside `INIT_TEARDOWN`'s. A long execution's middle batches
open as they close, so their columns are held only while their batch fills and opens; a statement
whose batches all close at exit holds, as before, every committed entry of the block: at most
8.4 GiB of columns for the reference block's 1.13 billion entries, 43 shards in one batch.
`StreamingReport::held_bytes` is the most held at once, measured, and `open_tail_ns` the openings'
wall clock after the last shard was proved.

**What bounds the held shards**, without a cap, is the statement alone. A worker opens the batch
its shard closes, one opening at a time, and the other workers go on proving and placing shards
beside it (§5), as the archived path's tasks do (§6): a shard is held until its own batch's opening
ends, however many batches close behind the one being opened. So the most pass 2 holds for the
openings is every shard of the statement at once:

```text
held ≤ Σ_shards  8·(|M| + |W| + |S|)·2^v + opener(|M|·2^v) + opener(|W|·2^v)
```

each shard's committed columns at 8 bytes an entry, their widest backing, and its `M` and `W`
openers, `opener(e)` what `pcs::commit` leaves of `e` entries under the shard's root level: §1's
`commit_M` without the `A` views and tables, which go with the commitment.
`prover::held_bytes_of(families, config, counts)`, which needs no key, and
`ProverSetup::held_bytes(counts)` give it once pass 1 has fixed the statement; a family's term is
`FamilyRegistration::held_bytes`, and `HeldShard::bytes` is at most its shard's. A schedule under
which no opening ends before the last shard is placed reaches it, but for the columns' narrower
backings: any schedule of a cut of one batch, or of batches that all close at exit, and of any
other cut whose first opening outlasts the rest of pass 2. The reference block, one batch, holds at
most 8.49 GiB.

The cut's 32 bytes an entry of a batch's class (above) are one running opening and the held
shards of two batches: the one being opened and the one filling behind it, as measured. Without a cap a block of many batches holds more wherever its openings lag
its shards. While one batch opens, the other workers fill and close the batches after it, which
wait beside it, held, with the one filling behind them; at exit every batch that closes there,
batch 0, each holding a window family's shard or a family's last, partial one, and each whose last
shard is proved after the execution ends, is held at once and released one opening at a time in
the tail. The reference statement with 64 `ADD_SUB_LUI_AUIPC` shards at `2^22` in place of its
one, 106 shards, is cut by `BatchCut::DEFAULT` into 6 batches of a class of at most `2^30`, and may
hold 158.6 GiB, five times the 32 GiB its largest batch is priced at. Neither `max_in_flight` nor
the budget bounds the held shards below the statement's; a held cap does.

**The held cap.** A plan's `held`, in bytes, bounds them by backpressure on the claims. Pass 2
**reserves** each shard at its family's `FamilyRegistration::held_bytes`, `h`, from its claim to
the end of its batch's opening, and a batch is **closing** from the claim of its last shard to the
end of its opening. A worker claims the next shard in fill order only where the reservations with
its `h` are within the cap, or no batch is closing; otherwise the shard is left waiting, the
executor unstepped (§5), and the worker waits until an opening ends and tries again. A window
round takes the next shards while the same holds, at most `max_in_flight` and at least one: every
opening has ended when a round begins, so no batch is closing then, and no round's task waits, as
a task on rayon's pool that did might hold the opening it waits for. A wait needs a closing batch,
and a closing batch is released without another claim: its shards are all claimed, each proved by
a worker that claims nothing first, its last closes it, and its opening waits for no claim. With
no batch closing every reserved shard's batch still needs a claim, and a wait would never end: that
claim is made, and the floor, below, is what it can reach. A failure or a panic stops the pipeline
and ends every wait (§5). `HeldShard::bytes` is at most its shard's `h`, so pass 2 holds at most
what it reserves. `None` is pass 2 without a cap, and so is a cap no reservation reaches: the same
claims at the same moments. `StreamingReport::held_cap` is the cap and `held_waits` the claims it
refused.

**The floor.** With `σ_1 … σ_N` the statement's positions in the order pass 2 claims them,
`Pass1::order` — the shards the execution fills, in fill order, pass 1's, which pass 2's execution
repeats (§4), then the window shards in statement order — and `h(p)` position `p`'s held bound:

```text
open_j  =  Σ h(σ_i) over the i < j whose batch holds a position among σ_j … σ_N
floor   =  max_j ( open_j + h(σ_j) )
```

`open_j` is what the claims before `σ_j` reserve in batches not wholly claimed: the floor is the
most reserved at a claim if each shard were proved as it is claimed and each batch opened as it
closes. `prover::held_floor_of(families, config, counts, order, batches, 0)`, which needs no key,
and `ProverSetup::held_floor(pass1, batches, 0)` give it once pass 1 has fixed the statement and a
cut its batches.

**Theorem.** Under a cap `C ≥ floor` the reservations never exceed `C`, so neither does what pass 2
holds for the openings, and every wait ends. *Proof.* Reservations rise only at a claim, and the
claims come in the order `σ`: a worker's under the pipeline's lock, at the head of fill order, and
a round's in statement order, after every claim of the pipeline. A claim made while a batch is
closing is admitted only within `C`. One made while none is finds every batch wholly claimed
released, so every reserved shard is a `σ_i`, `i < j`, whose batch holds an unclaimed position:
the reservations are at most `open_j`, and with `σ_j`'s at most the floor. A wait ends as above. ∎
The floor is exact: at one shard in flight a worker opens what its shard closes before it claims
again, so no batch is closing at a claim, and the reservations reach `open_j + h(σ_j)` at every
`j`. It depends on neither `max_in_flight` nor the order shards finish in: a shard is reserved from
its claim, proved or not, and a batch is closing from its last claim, so shards in flight that
finish out of fill order add nothing. Under a cap below it, a claim no closing batch can make room
for passes the cap.

**Batches behind.** `held_floor_of(…, b)` is the floor with the last `b` batches wholly claimed
still reserved beside each claim, as if their openings had not ended: a cap at which the claims go
on while `b` batches open, as the eager openings intend, where the floor holds them back while one
does. A cap between the two waits less than the floor.

The reference block, one batch, closes at its last claim: its floor, and one batch behind, is every
shard held, 8.49 GiB, at any order. The 106-shard statement above, claimed as an execution that runs
every family evenly fills it, its full shards spread through the run and its partial ones at exit,
has a floor of 40.15 GiB under `BatchCut::DEFAULT`'s 6 batches, the largest 38.83 GiB, and 78.28 GiB
one batch behind; under the reference deployment's pinned cut ([orchestration.md](orchestration.md)
§4), 64 batches, every one but the first and the last a single add/sub shard, 10.86 GiB, and 13.24
GiB one batch behind; against 158.62 GiB without a cap.

**What a capped pass 2 holds.** A shard in flight holds at most its `shard_bytes` (§1), of which its
reservation covers `h`; a placed one at most its `h`, within the reservations; and one opening,
at most the largest `opening_bytes_of` of the block's batches, `open`, is beside them. So under a
cap `C` at least the floor, at `k` shards in flight pass 2 holds at most

```text
window_beside_held(k) + C + open
```

for its shards and openings, `window_beside_held(k)` the `k` costliest shards' `shard_bytes − h`:
`prover::window_beside_held_of(families, config, counts, k)`, which needs no key, and
`ProverSetup::window_beside_held`. A shard's `h`, its committed columns and its `M` and `W`
openers, is within its `shard_bytes` once and reserved from its claim, before the openers exist,
so what it holds past its reservation is its fill's rows and records, or its GKR pass's layers,
at whichever stage is the most: the reference statement's window beside a cap is 42.38 GiB at
eight in flight, and its window 15.57, 22.78 and 49.48 GiB at one, two and eight. The claims in
flight are reserved too, so under the floor alone
all but one may wait while a batch is closing; `prover::held_window_of(…, k − 1)` and
`ProverSetup::held_window`, the `k − 1` largest `h`, is the room beside the floor at which `k` run
while the closing batches are the floor's, the room a scheduler that sizes a cap for `k` adds
([orchestration.md](orchestration.md) §4).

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
fit, so such a family's `index` counts its flushes. A step fills at most one buffer a family while a
trie call's entries fit one shard of each of its families, `h` ops of `MPT_NODES` and `h/16` hash
ops of `MPT_ROUNDS`, 4,096 at `2^16`, and the SDK's `Trie::root` keeps every call within one at the
default heights ([precompiles.md](precompiles.md) §6.3). An RX call has no such bound: its `RX_IO`
and `RX_ROUNDS` entries fill as many shards as they take, and its `RX_ARITH` or `RX_CHAL` entries
two where a buffer handed over short is followed by a call of exactly a shard's entries. At exit
`finish` hands over the partial buffers. Chunks arrive in fill order, not statement order, and
pass 1 asserts that each family's count is the plan's.

## 5. The pipeline

`pipeline` (`crates/prover/src/streaming.rs`) runs both passes: `max_in_flight` workers under
`std::thread::scope` and one `std::sync::Mutex` around a `Source`, which holds the executor, the
filled shards no worker has claimed, and the counts. Under the lock a worker gives back its shard
and claims the next: a waiting one, or else it steps the executor itself until a buffer fills
(`Source::next`, the only place the guest runs). Outside the lock it builds the shard's columns,
works it and drops all of it but what its batch's opening reads (§2), and opens the batch its
shard closes before it gives the shard back. These are the prover's only threads. Beside the
pipeline's lock, pass 2 places a proved shard and takes a closed batch under one more,
`prover::eager`'s, which is never held while a shard is worked or a batch opened, nor while another
lock is taken: under a held cap a claim takes it inside the pipeline's to reserve, and nothing takes
the two the other way (§2). Within a shard, parallelism is rayon over data.

| held | bound | by |
| --- | --- | --- |
| claimed shards, and all built from them | `max_in_flight` | one a worker, in pass 2 its rows only until its fill has read them (§1); asserted in `Source::claim` |
| filled, unclaimed shards | rows only, one per family but an RX call's | the executor steps only for a claim with nothing waiting, a step fills at most one buffer a family but an RX call's families (§4) and the exit one; asserted in `Source::admit`. A claim a held cap refuses leaves its shard waiting, so the executor waits with it |
| proved shards' committed columns and openers | the block's committed entries; under a held cap at least its floor, the cap | held from a shard's GKR pass to its batch's opening, as soon as the batch closes; under a cap, reserved from the shard's claim, a claim the cap does not hold waiting while a batch is closing (§2) |
| openings running | one, its root successor's class within `budget`, at most `opening_bytes_of` its batch (§2) | `prover::eager`: a batch that closes while another is opened waits for it (§2) |

The executor never runs ahead of demand, and no worker waits for another: a slow shard holds one
worker, and an opening the worker that runs it, its place in the window held until the opening
ends; only a claim a held cap refuses waits, for an opening (§2). The workers are not rayon
threads. A shard's forward pass and sumchecks run on rayon's global pool, so `RAYON_NUM_THREADS`
sets the cores the shards share, and a worker blocked in that work cannot take a second shard as a
rayon thread waiting in a nested join would. Fills run on the workers' own threads, one each, so up
to `RAYON_NUM_THREADS + max_in_flight` threads are runnable. Fork-join cannot express this: below
one shard per core, a round waits for its slowest shard.

- **The block is independent of the schedule.** A shard's proof is a function of the global state
  and its own columns, its transcript a fresh sponge seeded with the digest ([proof.md](proof.md)
  §4), and a batch's opening of its shards' digests, columns and points, in a sponge of its own,
  the batches cut from the statement and the cut (§2), so the order batches are opened in reaches
  nothing; no proof depends on the thread count ([gkr.md](gkr.md) §5); proofs and openings are
  placed by statement position and batch. `crates/prover/tests/streaming.rs` compares the bytes at
  1 and 8 in flight.
- **The failure returned is the earliest in fill order**, at any worker count: claims follow fill
  order, a claimed shard is worked to its end, a failure stops later claims (`Source::fail`), and
  an executor failure ranks after every shard it filled.
- **No deadlock**: the lock is never held while a shard is worked or taken twice by one worker,
  and nothing waits under it but the executor's step. A claim a held cap refuses waits outside it,
  for a closing batch's opening to end, which needs no claim; a failure or a panic ends the wait
  (§2).
- **A panic** stops the claims, through a drop guard (`StopOnPanic`) or, inside the executor, the
  poisoned lock; the shards in flight finish, and the panic is re-raised as itself.

The window families' shards follow the pipeline, built from the final state in rayon rounds of
at most `max_in_flight`, which are all that a `ThreadPool::install` around the call bounds; a
round's task whose shard closes a batch opens it, as a worker does.

**The knob.** `max_in_flight`, at least 1, is an argument because only the caller knows the
machine; `host::prove` takes it from its caller. Under the machine's cut it also sizes the window
the budget is left from (§2), so it can move the batches, and nothing else. Each pass has its
own: the same at every entry point but `prove_block_streaming_planned`, whose plan gives pass 2's
(§2). `prover::DEFAULT_MAX_IN_FLIGHT`, 8, is what every proving path in the repository passes: on
an r8i.8xlarge at `2^20` execution shards, 4 → 8 cut the business guests' prove time by 16–25% for
10–13 GiB more peak, the CPU-seconds unchanged, and 16 added nothing for an 11-shard statement.
`StreamingReport::pass1_max_in_flight` and `pass2_max_in_flight` are the two passes' bounds, the
second 0 where no pass 2 ran (§7), and `peak_in_flight` the most shards claimed or in one round at
once in either pass, at most the larger; each pass's own peak is its `pass 1 done` or `pass 2 done`
log line's ([tools.md](../tools.md) §3).

## 6. The retained archived path

`emulator::trace_run` keeps a whole execution, every buffer and the `MemoryEventLog`, and
`trace::TraceArchive::from_execution` holds it ([execution-trace.md](execution-trace.md) §11).
The per-shard component reads one through `ShardSource::archived`, with the same fills and shard
proving: `prover::statement_inputs` (counts, windows, boundary, every shard's memory commitment), `global_commit_phase`,
`shard_columns`, `prove_shard`, `prove_shard_columns`, `open_batch` and `public_inputs`.
`checker::TamperHarness` is built on it ([circuits.md](circuits.md) §3): it writes changed cells
into shards' columns, re-runs the global commit phase where a tamper moves the boundary, and
re-proves, which needs an execution held still and read twice. Streaming has no such seam: pass 2
rebuilds, by re-executing, the columns pass 1 read, so a cell changed in either pass would
contradict the other. A changed `M` column is recommitted in that fresh global phase, which moves
every challenge.

`prover::prove_block(setup, archive, plan, cut, resume, layer)`, `advance(setup, archive, until,
cut, resume, layer)` and `finish(archive)` prove a block from an archive at `layer`, its batches
`cut`'s (§2): under the same cut and layer, the streaming path's block over the same execution,
byte for byte, and `ProverSetup::machine_cut` gives both paths one machine's cut.
`crates/prover/tests/block.rs` holds the two equal, and nothing else calls them. `prove_block`
refuses a plan that is not `plan_shards` of the archive's profile.
`advance` fills the archive's four later phase sections in order, timing each, and decodes any it
already holds, so an imported archive resumes, only at the layer and under the key it was begun
with, and its openings as `resume` says. The global transcript reads two things its statement does
not carry, G1's layer and G5's identity, which binds G2's config and the rest of the key
([proof.md](proof.md) §2, [program.md](program.md) §8): `PostCommit` records both, and `advance`
refuses, `ProverError::Archive`, one begun at another layer or under another key before it reads
the sections after it.

**A retry's openings.** The batch transcripts read the cut's ranges, shapes and masks (§2,
[proof.md](proof.md) §5.2), which `PostOpening` holds with the cut they were opened under. Nothing
before them reads a cut: the global transcript absorbs the statement, the layer and the key, and
a shard's transcript forks from the digest and ends at S5 over its own columns, so its GKR pass,
`PostGkr`'s entry, and its proof and digest are the same under every cut. So openings another cut
made are a retry's choice, `prover::Resume`, which reads of `PostOpening` only what it needs:

- `Refuse`, the default, keeps openings that are `cut`'s batches, ranges, shapes and masks,
  whatever cut recorded them, and refuses any other, `ProverError::Archive`, as it does a section
  that does not decode;
- `Archived` finishes under the archive's own cut: it reads the recorded cut first, plans the
  statement under it alone, and keeps the openings where they are that plan's batches, the block
  that cut's, refusing them where not. `cut` is not planned, so one the statement does not plan
  under, a menu none of whose shapes fits it (`ProverError::Menu`, §2), refuses nothing here. A
  section of the layout before recorded cuts (below) has no cut of its own: its openings are kept
  where they are `cut`'s batches, as under `Refuse`, and otherwise refused as a section that
  predates recorded cuts, which `Rebuild` opens again;
- `Rebuild` keeps openings that decode and are `cut`'s batches, and empties any other section, one
  that does not decode among them, with `Final` (`TraceArchive::truncate`, the filled phases
  staying a prefix), then opens every batch again under `cut` from `PostGkr`, one at a time in
  batch order, as a resumed archive does. It never needs `PostOpening` to decode.

An archive holding no openings opens under `cut` whatever `resume` says. **Three layouts** of
`PostOpening` have been written: the marked one below, which begins with `u32::MAX`; **the layout
before recorded cuts**, which begins with its proofs' count, one a statement shard; and between
them, for one revision, **the unmarked cut**, the marked section without its marker and version,
which begins with its cut's `per`, 1 to `MAX_BATCH_SHARDS`. A statement of at most `2^32` rows
([proof.md](proof.md) §1.1) at heights of at least `2^12` has at most `2^20` shards, so no section
of an older layout begins with the marker; a marked section of a version but 1 does not decode.
An unmarked section is read **by trial**, as each older layout. A reading holds where it consumes
the section whole and is the statement's: one proof a statement shard, in statement order, each of
its shard's family and index, and batches consecutive from position 0 to the last, each nonempty;
the unmarked cut's holds its cut to §2's check too, once it has dropped its menu's shapes of no
position: the revision that wrote it took a menu holding one beside shapes it planned, and its
planner passed over it, as over any shape it did not plan, so the cut it opened its batches under is
the menu without it. Exactly one must hold, or the section does not
decode, and both never do (below). The layout before's reading has no recorded cut; the unmarked
cut's has its own, which every policy takes as it takes a marked section's. So an upgrade strands
no checkpoint.

**No section is read both ways.** Position 0's index is 0, and the statement has `N` shards, at
most `2^20`. The layout before puts its count in bytes 0–3, its first proof's length in 4–7 and
that proof's family and index in 8–11 and 12–15, its time window after them; the unmarked cut puts
`per` in 0–3, its budget in 4–11, its menu's presence byte in 12 and, without a menu, its proofs'
count in 13–16. Let the layout before read a section as the statement's. The unmarked cut reads
its `N` as `per`, which its check holds to at least 1, and with `N ≥ 1` the first proof is position
0's: the presence byte is that index's low byte, 0, so no menu, and the proofs' count the index's
upper three bytes, 0, and the window's low byte, a multiple of `2^24`, not `N`. Let the unmarked
cut read a section as the statement's. The layout before reads its `per`, at least 1, as the
count, so a first proof, whose index is bytes 12–15: with a menu its low byte is the presence
byte, 1, and without one its upper three bytes are the low three of the count `N`, `2^8·N` in all.
Neither is 0. The argument reads no position of a shape, so dropping a menu's empty shapes, after
the bytes are read, leaves it as it is.

`Final` is written from
`PostOpening`'s batches, and `prove_block` refuses, as `ProverError::Archive` and not by a panic,
a final block `BlockProof::shape` refuses. The setup prefix (`pcs::shared_setup`) and
`PROTOCOL_VERSION` are the build's. A stopped streaming run starts again. No column is stored: a
phase rebuilds them from the archive. Its batches open by §2's
rule: where `advance` makes both the GKR passes and the openings, a batch is opened as soon as its
shards' GKR passes are done, beside the later shards', by the rayon task whose shard closed it, one
opening at a time, its shards' groups recommitted from columns rebuilt from the archive. `PostGkr`
is filled when the last GKR pass is done and `PostOpening` when the last opening is, each timed
over its own span of that region. An archive resumed after `PostGkr` has every batch closed, and
opens them one at a time in batch order: the openings at the end, which `tests/block.rs` holds to
the eager ones byte for byte. The sections, in [proof.md](proof.md) §9's encodings, each refusing a
byte too many or too few:

| section | content |
| --- | --- |
| `PostCommit` | the layer `u32` and the key's identity `Fp[8]` it was begun under, G1's and G5's; the statement's `PublicInputs` bytes, its memory commitments in and its roots not; the global transcript after G9 as its `postcard` snapshot ([transcript.md](transcript.md) §3); the five memory challenges; the digest |
| `PostGkr` | per shard, in statement order: family `u32`, index `u32`, `ts_start` and `ts_end` `u64`, the witness commitment, the outputs, the GKR proof, the base claims' point, the shard transcript's snapshot after the GKR proof |
| `PostOpening` | the marker `u32::MAX` and the layout's version `u32`, 1; the cut its batches were opened under: `per` `u32`, 1 to `MAX_BATCH_SHARDS`, `budget` `u64`, and its menu's presence byte, then, present, its shapes, each a list of kinds `(v u32, m u32, w u32, s u32)` of 1 to `MAX_BATCH_SHARDS`, [proof.md](proof.md) §9's batch shape without its mask bytes, the whole cut held to §2's check; each shard's `ShardProof` bytes, then the batches as `BlockProof` encodes its `openings`. The unmarked cut is the same without the marker and the version, and the layout before recorded cuts without the cut too |
| `Final` | the complete `PublicInputs` bytes, then the proofs, then the batches |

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
| 1, 3's lists and shapes, 5, 6, 10a, 11, B1, B3 | not checked: they read commitments, the transcript or a proof's shape, which an honest prover's columns always meet |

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
`apogee-host`'s `guard.sh 8 900`, on `guests/amazon`'s batch from
`crates/emulator/tests/guests.rs` (77 signed purchases, 3,860,659 cycles) with its execution
families at `2^20`, 22 statement shards:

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
