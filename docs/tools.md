# Tools

The binaries around the prover and verifier, none on a proof path: `bench` measures components
(§1), `profiler` counts a guest's cycles (§2), a `debug-info` build logs a proving run (§3),
`checker` validates circuits and the global transcript (§4), `artifact-dump` exports a guest's
`ProgramImage` (§5), `verifier` checks a final proof from files (§6), `kat-gen` writes the
committed reference vectors (§7), a generator outside the workspace is a reference oracle (§8), and
`tools/mpt` builds tables' tries, roots and proofs on the host (§9); §10 lists the K-shard
pipeline's dev-box gate.

## 1. bench

```text
cargo run --release -p bench [-- <routine>...]   every routine, or those named; --list lists them
cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]
```

The routines time one component each, over their own data: `field-arith` (`Fp` and `Fp2` against
`ark-ff`),
`poly-bind`, `zerocheck-prove`, `zerocheck-verify` and `gkr-prove`. Their numbers are
machine-dependent and internal.

`block` is the one routine over files, and a bare run leaves it out. It proves one ordinary block:
a guest's ELF, public input and advice, read from the files named, under
`ProgramParams::defaults()`, through `host::prove` at `K = 32`, 32 shards an opening batch, with
one shard in flight per thread of rayon's pool, which `RAYON_NUM_THREADS` sets. It writes the proof
in its wire form (`BlockProof::to_bytes`, [proof.md](spec/proof.md) §9), reads it back and checks
it with `host::verify`; with `<journal>`, the statement's output must also be that file's bytes.
It prints the shard count, the cycles, the opening batches, the prover's CPU seconds (the process's
user and system time over the prove call, from `/proc/self/stat`), its wall clock, the process's
peak resident set (`VmHWM`, from `/proc/self/status`), the proof's bytes in that wire form, and
the verification's wall clock. The two `/proc` readings are Linux's and print `n/a` elsewhere; the
dev box, where it runs, gives relative answers only.

## 2. The cycle profiler

```text
cargo run --release -p profiler -- elf <file> [--advice <f>] [--input <f>] [--top <n>] [--json <path>]
```

`elf` runs any guest over the given input and advice, at the smallest menu height its code fits.
A run prints a table, the `--top` (30) functions in it, and with `--json` writes a
`ProfileReport`; any error exits 2. Its numbers are counts of executed cycles, the same on any
machine.

### 2.1 One histogram over pc

`profiler::profile` adds 1 to one `u64` per halfword slot of the image for each executed cycle,
reading each chunk's `pc` column off `emulator::StreamingRun` and dropping the chunk, so it holds
the histogram and one partial buffer per family. A function's cycles are the sum over its
`[st_value, st_value + st_size)` (`loader::function_symbols`), its own and not its callees'; its
calls are the count at its first instruction, which runs once a call, so code entered only past
its entry shows cycles and no calls. A mnemonic's cycles are the sum over its slots, a category's
over its functions', and the unattributed ones are at slots no symbol covers.

### 2.2 Classification

`tools/profiler/src/categories.rs` puts each function in one of four categories — memory copy,
allocation, the core runtime, and everything else, the guest's own code — by `RULES`, ordered
substring rules where the first match wins, then `FALLBACK_RULES`, the generic runtime paths, each
matched against the demangled path and the raw symbol (`categories::classify`). The order is the
meaning: `compiler_builtins::mem::memcpy` is memory copy because its rule comes before
`compiler_builtins`'. Legacy mangling is decoded whole, v0 to its identifiers.

A function's cycles include what was inlined into it. The unattributed share and the mnemonic mix,
which no symbol table can misattribute, are the checks on attribution.

## 3. The proving debug log

`crates/prover/src/debug.rs` and the prover's log lines exist only with its `debug-info` feature,
the workspace's one cargo feature: off by default, enabling no dependency, changing no proof byte
(`crates/prover/tests/debug_info.rs` proves one statement with the log off and at `deep` and
compares the blocks). Without it `dlog!` and `debug_only!` expand to nothing, so no scan is
compiled into a proving run. `gkr::explain_self_check` is compiled always.

```text
cargo test --release -p prover --features debug-info --test <suite> -- --include-ignored
APOGEE_DEBUG=off | phase | detail | deep [:FAMILY,FAMILY]
```

`APOGEE_DEBUG`, read at each log site, picks the level, case ignored: unset or empty is `phase`,
`none` and `0` also mean `off`, `1` to `3` the other levels. `:FAMILY,…` (names as the log prints
them, or ids) keeps those families at the level and lowers the others one step; lines naming no
family stay. A bad level falls back to `phase`, an unknown family is dropped, and either is
reported once as `apogee ERROR`. Lines go to the raw `io::stderr()` handle, one locked write
each: libtest shows captured `eprintln!` output only for a failed test, and an OOM kill, a hang
or a `SIGINT` loses it.

| level | adds |
| --- | --- |
| `phase` | the identity in full, in `to_bytes` order as the `verifier` CLI takes it; each shard's `take`, and in pass 2 its `proved`; the global digest and memory challenges, on the `apogee commit` line; each shard's `begin h=` … `gkr done`; each opening batch's `apogee open` lines, `[a, b) begin` … `done` |
| `detail` | each family's circuit inventory; each shard's time window, `g`, `β` and roots; `gkr::self_check` |
| `deep` | each GKR layer's shape and bytes; the top layer's all-zero columns |

**Where a run died.** A shard's `begin` without its `done` names the shard that died
(`FAMILY#index`, `[k/N]` its statement position); a pass-2 `take` without its `proved`, one in
flight; an `apogee open` `[a, b) begin` without its `done`, the batch being opened. `fill#`
is fill order, which picks the failure returned, and `in_flight=` below the bound mid-pass means
the workers wait on the executor or, in pass 2, a claim on the pause rule
([orchestration.md](spec/orchestration.md) §4.1). `fill_ms` is the one-thread fill, `ms` a wall
clock shared with the shards in flight. Every shard forks from the `apogee commit` line's values,
so two runs that should agree diverge there or inside a shard.

**The openings.** `apogee stream batches`, after pass 1, gives the block's batches
([streaming.md](spec/streaming.md) §2): `k=`, a batch's most shards, the deployment's `K` under a
server, `batches=`, and `in_flight=`, the shards pass 2 works at once, a block slot's `s` under a
server ([orchestration.md](spec/orchestration.md) §4.1). Pass 2 opens each batch once it is
complete, in batch order and one at a time, between two `apogee open` lines,
`[a, b) begin shards=` and `[a, b) done bytes= ms=`: `bytes=` is its `Opening`'s encoding, without
the 12 bytes of range and length the block adds, and `ms=` its wall clock. `pass 2 done` gives
`batches=`, `held_bytes=`, the most columns and openers held at once, `waits=`, the claims the
pause rule held back, `open_ms=`, every opening's wall clock summed, and `tail_ms=`, the openings'
wall clock after the last shard was proved, both parts of its `ms=`; the archived path's
`apogee block openings done` gives `shards=` and `batches=`, after
`apogee block openings rebuilt held= planned=` where a retry rebuilds openings that are not its
`K`'s batches, their batch count, or `undecoded` for a section that does not decode, and `K`'s
([streaming.md](spec/streaming.md) §6). A shard's `done bytes=` is its proof alone, which carries
no opening.

**`self_check`** recomputes every gate on every row before the backward pass, a second forward
pass ([gkr.md](spec/gkr.md) §5). `gkr::explain_self_check` turns a failure into the row's first
disagreeing gate and every operand's value, a committed column by its artifact name and an inner
one by the relation that wrote it, where a verifier says only `LayerInconsistency { layer }`.

The log's verdicts:

| marker | |
| --- | --- |
| `self_check FAILED` | a gate fails on the prover's own values |
| `OUTPUT-LAYOUT-BREAK` | outputs other than 2 + 2·channels: `reduce_shard` and `channel_cones` index channel roots from opposite ends |
| `ALL ZERO` | a top-layer column all zero: a root of 0 |

```console
$ APOGEE_DEBUG=detail <a debug-info run> 2>&1 | tee run.log
$ grep -c 'begin h=' run.log; grep -c 'gkr done' run.log    # unequal: a shard died
$ grep 'begin h=' run.log | tail -1
$ grep FAIL run.log
$ grep -E 'LAYOUT-BREAK|ALL ZERO' run.log
```

At `detail` the self-check doubles each shard's forward work; `deep` reads no layer's cells but
the top's.

## 4. checker

```text
cargo run -p checker -- laws <artifact>       Laws 1–4, then the lookup rules (check_laws)
cargo run -p checker -- padding <artifact>    the padding contract (check_padding)
cargo run -p checker -- dump <artifact>       the circuit, readably (checker::dump)
cargo run -p checker -- tape <verifying-key> <public-inputs>
```

An artifact is a `CircuitArtifact` file, the bytes of `to_bytes`, decoded for encoding only so that
a lawless one reaches the checks. No artifact is committed. The validators are
[circuits.md](spec/circuits.md) §3's, independent of `constraints`; `padding` omits the
product-tree clause; `dump` prints any decodable artifact.

`tape` loads a key (`verifier::load_verifying_key`) and a `PublicInputs` file, an archive's `.vk`
and `.public`, refuses a statement the key does not describe
(`verifier_core::derive_global_phase`), and runs `checker::check_global_tape`, both at layer 0, an
app's block's: G1 is two lanes at every layer ([proof.md](spec/proof.md) §2), so the tape is every
layer's. That renders the global commit phase's event log a line a message, `absorb <TAG> <n>` (`n`
scalars, or a bytes message's chunks, [transcript.md](spec/transcript.md) §3) or `squeeze <TAG>`,
and holds it to `expected_global_tape`: G1–G9 ([proof.md](spec/proof.md) §2) written from the
statement's shape, sharing nothing with `verifier_core::global_commit`. It prints the tape or the
first line out of order, and checks the script, not the values, which the log does not carry.
`checker` exits 0 when a check holds or a listing prints, 1 naming the failure, 2 on a usage error.

## 5. artifact-dump

```text
cargo run -p artifact-dump -- <guest.elf> [--out <dir>]
cargo run --release -p artifact-dump -- tables <guest.elf>
```

The first writes `<name>.img`, the ELF's `ProgramImage` in its `postcard` wire form with nothing
around it ([program.md](spec/program.md) §3), and `<name>.img.txt`, a report rendered from the
image read back off those bytes, which must equal the loaded one or nothing is written: segments,
the listing (address, length, encoding, expanded word), `.symtab` names marked as outside the
artifact, and the artifact's and the ELF's SHA-256, which pin bytes and are not the program
identity. `<name>` is the ELF's stem; `--out` defaults to the working directory.

`tables` prints the `VmConfig`, each instruction's pc, `next_pc`, family, mnemonic and decoded
fields, and the program identity, at `ProgramParams::defaults()` ([program.md](spec/program.md)
§8), which commits every column it lists, and the image's file-byte span beside window 0's at the
standard window height, 960 KiB from `RAM_ORIGIN`, the limit a deployment's diagnostics name
([orchestration.md](spec/orchestration.md) §1.2).

## 6. The verifier CLI

```text
cargo run --release -p verifier -- final <admitted> <dir> <stem>
```

This is the one form. The CLI accepts a **final proof** and nothing else ([proof.md](spec/proof.md)
§10.4): the proof of a recursion tree's top node, whose journal lists the claim of every block
verified below it, every segment closed. It reads the four files
`verifier::proof_archive::write_final` writes, `<dir>/<stem>.vk`, `.public`, `.block` and `.claims`,
through `read_final`, and runs `verifier::verify_final`, F1 to F6, F6 over `.claims` read one claim
at a time. A block's proof that no node
verified is not one: its key's identity is not an admitted one (F1), and its archive
([proof.md](spec/proof.md) §9) has no `.claims`. A shard's proof carries no opening, and no form
takes it. The `block` form is retired; `verify_block` stays the library's entry point.

`<admitted>` is the verifier's admitted list, from a channel the prover does not control: the
identities of the deployment's two node classes, the leaf's then the join's
([orchestration.md](spec/orchestration.md) §1.5). F1 holds the top key's identity to it and F2 the
top node's public input. The file is 1 to 16 lines (`FAM_MAX`), each an identity's 64 canonical
bytes in `to_bytes` order as 128 lowercase hex digits, then a newline, and nothing else: no blank
line, no space, no carriage return, no other case. `proof_archive::write_admitted` writes it and
`read_admitted` reads it. Written beside a proof by its prover, it is the prover's claim, as a block
archive's `.identity` is.

Accepted, the CLI prints the final proof's block claims on stdout in block order, the order the
top journal's claims chain runs over them, which it kept as F6 streamed them, a line each,
`<identity> <io>`: each digest's 8 lanes'
canonical bytes in order, as an identity's
`to_bytes` lays them, as 128 lowercase hex digits. A line states that the program of `identity`
exited 0 on the public input and journal whose `io_digest` is `io` ([proof.md](spec/proof.md)
§10.3). Nothing else goes to stdout; stderr names the proof and how many claims it holds.

| exit | when |
| --- | --- |
| 0 | the final proof verifies; its claims are on stdout |
| 1 | it is refused, nothing on stdout: a file of it missing or not its form, named, or F1 to F6, with `verify_final`'s class and reason |
| 2 | a usage error, before any file of the proof is read: another verb or count of arguments, the retired `block` form among them, answered by the usage line naming `final`; or an `<admitted>` that cannot be read or is not its form |

## 7. kat-gen and the committed vectors

`cargo run -p kat-gen` writes every group, `cargo run -p kat-gen -- <group>` one.

| group | writes | from |
| --- | --- | --- |
| `poly` | multilinear-polynomial vectors over A64-C5's `Fp2` | `ark-poly` over arkworks' own A64-C5 field and extension |
| `loader`, `isa` | synthetic ELFs, fib's public-I/O record; an RV64IMA corpus, words that must not decode | the pinned toolchain's `llvm-objdump` |
| `program` | a mul-free program | hand-built |

**A file is committed only if no implementation change can move it.** `kat-gen` links nothing of the
repository's but `test-support`. A test holds the implementation to a vector's contents; nothing
pins a vector by hash and CI does not regenerate one, so run the generator when you change it.

**No circuit is committed.** A suite calls the constructor; the toys are
`crates/constraints/tests/common/{toy,lookup_toy}.rs`, which other crates' suites include by `#[path]`.

**No guest ELF is committed**, nor anything derived from one. A guest ELF is not reproducible across
machines, since rustc embeds absolute paths in the panic-location strings of `core` and of crates
outside the guest workspace, which the guest build does not remap, and every guest-sdk edit moves
every guest's bytes. So `guests/` is source only: a suite that runs a guest builds it with
`test_support::guest_elf`, into `target/guests`, and lists it with the pinned toolchain's
`llvm-objdump` and `llvm-nm` as it runs. Two clean builds on one machine agree
(`crates/loader/tests/reproducible.rs`).

## 8. The transcript's generator

`crates/transcript/src/params.rs` and the known answer in its `tests/permutation.rs` are one
run of HorizenLabs' generator, edited at three lines ([transcript.md](spec/transcript.md) §1.2):
line 9 sets the field, line 17 the width, and a line after 109 adds the full rounds.

```console
$ git clone https://github.com/HorizenLabs/poseidon2 && cd poseidon2
$ git checkout 055bde3f4782731ba5f5ce5888a440a94327eaf3
$ ed -s poseidon2_rust_params.sage <<'EOF'
109a
R_F_FIXED += 4 # A64-C5: t/4 full rounds against round skipping (ePrint 2026/306)
.
17c
t = 16 # A64-C5: rate 8, capacity 8
.
9c
p = 2^64 - 59 # A64-C5
.
w
q
EOF
$ cat > run.sage <<'EOF'
import sys
import sage.rings.polynomial.polynomial_singular_interface as psi
_can = psi.can_convert_to_singular
psi.can_convert_to_singular = lambda R: _can(R) and R.characteristic() < 2**31
load(sys.argv[1])
EOF
$ sage run.sage poseidon2_rust_params.sage
```

The wrapper is for Sage 10.8, which hands `Polynomial.inverse_mod` to Singular, and Singular crashes
in `algorithm_1` at a characteristic of `2^31` or more. It turns that route off for such rings
only; an inverse is unique, so the output is the same. The output's `MAT_DIAG16_M_1` and `RC16`
are `params.rs` value for value, without the partial rows' zero lanes, and its last vector is the
permutation of `[0, 1, …, 15]` that `the_permutation_is_the_generators` asserts.

## 9. The host's trie

`tools/mpt`, the crate `apogee-mpt`, is the trie's host half ([precompiles.md](spec/precompiles.md)
§6): what a test or a batch driver builds a table's root and its batches' proofs with, linked by no
prover, verifier or guest. `leaf(key, value)` and `branch(c, l, r)` are §6.1's hashes over
`transcript::poseidon2_permute`; `Trie::new(key_len)` is an empty table, with `insert(key, leaf)`,
which inserts or replaces, `remove`, `get` and `root`. `witness(key)` is the key of the leaf a walk
on `key`'s bits reaches. `proof(touched)` is §6.2's bytes for the touched keys, each in the table,
in any order: for a batch, the keys it reads, sets or removes and each insert's witness, all on the
table before the batch. Its suites hold the hashes and small tables to the hand formulas, a root to
the definition whatever the insertion order, and a proof to an opener written from the guest's
validation, which batches of sets, inserts and removes then edit to the root after.

## 10. The K-shard dev-box gate

Every heavy suite of the K-shard pipeline, `#[ignore]`d in workspace runs, in the order they gate
it ([orchestration.md](spec/orchestration.md) §7.3). Each needs the owner's permission and runs on
the dev box, from a clean worktree of the commit under test, in release with one test thread;
`/usr/bin/time -v` records a run's peak memory beside its wall clock.

```text
# Stage 1: the statement in execution order, runs of K opened unpadded, at two K and three s
cargo test --release -p prover --test streaming --test block -- --include-ignored --test-threads=1
cargo test --release -p verifier --test batches --test closing -- --include-ignored --test-threads=1
cargo test --release -p checker --test tamper --test rx -- --include-ignored --test-threads=1

# Stage 2: RX_CHAL's data mode, rx-data proved beside rx-ops and rx-chain
cargo test --release -p verifier --test rx -- --include-ignored --test-threads=1

# The leaf: a proved block's batch in RX against native, a leaf proved, its cost
cargo test --release -p recursion --test leaf_rx --test leaf --test cost --test shard_recorded \
  -- --include-ignored --test-threads=1

# The join: over proved leaves, closing their block, in RX against native
cargo test --release -p recursion --test join_rx --test open_recorded \
  -- --include-ignored --test-threads=1

# The deployment: both classes' images derived and identities committed, then their setups
/usr/bin/time -v cargo test --release -p tree --test deployment \
  -- --include-ignored --test-threads=1 --nocapture

# The final proof: verify_final and the verifier CLI over a join's real final proof
cargo test --release -p verifier --test final_proof --test cli -- --include-ignored --test-threads=1

# End to end: a deployment, a server, two blocks through both stages, the final proof verified
/usr/bin/time -v cargo test --release -p host --test prove \
  -- --include-ignored --test-threads=1 --nocapture

# The release test (orchestration.md §7.4): a deployment frozen from the dev box's measured sizes
# and server parameters, the file APOGEE_RELEASE names (crates/host/tests/release.rs lists its
# lines); its openings against O_K and P, then its workloads end to end, the CLI built first
cargo build --release -p verifier
APOGEE_RELEASE=<inputs> cargo test --release -p tree --test release \
  -- --include-ignored --test-threads=1 --nocapture
APOGEE_RELEASE=<inputs> /usr/bin/time -v cargo test --release -p host --test release \
  -- --include-ignored --test-threads=1 --nocapture
```
