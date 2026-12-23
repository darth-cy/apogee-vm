# Tools

The binaries around the prover and verifier, none on a proof path: `bench` measures components
(§1), `profiler` counts a guest's cycles (§2), `checker` validates circuits and the global
transcript (§4), `verifier` checks a final proof from files (§6), `kat-gen` writes the committed
reference vectors (§7), a generator outside the workspace is a reference oracle (§8), and
`tools/mpt` builds tables' tries, roots and proofs on the host (§9); §10 lists the K-shard
pipeline's dev-box gate; `host`'s binary and the Go module in `wrap/` make a core release's
Ethereum files (§11).

## 1. bench

```text
cargo run --release -p bench [-- <routine>...]   every routine, or those named; --list lists them
cargo run --release -p bench -- block <elf> <input> <advice> [<journal>]
```

The routines time one component each, over their own data: `field-arith` (`Fp` and `Fp2` against
`ark-ff`), `poly-bind` and `gkr-prove`. Their numbers are machine-dependent and internal.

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

## 4. checker

A library, no binary. Over a `CircuitArtifact`: `check_laws`, Laws 1–4 and then the lookup rules;
`check_padding`, the padding contract; and `dump`, the circuit, readably. The validators are
[circuits.md](spec/circuits.md) §3's, independent of `constraints`; `check_padding` omits the
product-tree clause; `dump` renders any artifact, a lawless one included.

`check_global_tape` takes a key and a statement the key describes, at a layer: G1 is two lanes at
every layer ([proof.md](spec/proof.md) §2), so the tape is every layer's. It renders the global
commit phase's event log a line a message, `absorb <TAG> <n>` (`n` scalars, or a bytes message's
chunks, [transcript.md](spec/transcript.md) §3) or `squeeze <TAG>`, and holds it to
`expected_global_tape`: G1–G9 ([proof.md](spec/proof.md) §2) written from the statement's shape,
sharing nothing with `verifier_core::global_commit`. It returns the tape or the first line out of
order, and checks the script, not the values, which the log does not carry.

## 6. The verifier CLI

```text
cargo run --release -p verifier -- final <admitted> <dir> <stem>
```

This is the one form. The CLI accepts a **final proof** and nothing else ([proof.md](spec/proof.md)
§10.4): the proof of a recursion tree's top node, whose journal claims the one block verified
below it, every segment closed. It reads the four files `verifier::proof_archive::write_final`
writes, `<dir>/<stem>.vk`, `.public`, `.block` and `.claims`, through `read_final`, and runs
`verifier::verify_final`, F1 to F6. A block's proof that no node verified is not one: its key's
identity is not an admitted one (F1). A shard's proof carries no opening, and no form takes it. The
`block` form is retired.

`<admitted>` is the verifier's admitted list, from a channel the prover does not control: the
identities of the leaf and the join, in that order ([orchestration.md](spec/orchestration.md)
§1.5). F1 holds the top key's identity to it and F2 the top node's public input. The file is 1 to 16
lines (`FAM_MAX`), each an identity's 64 canonical bytes in `to_bytes` order as 128 lowercase hex
digits, then a newline, and nothing else: no blank line, no space, no carriage return, no other
case. `proof_archive::write_admitted` writes it and `read_admitted` reads it. Written beside a proof
by its prover, it is the prover's claim.

Accepted, the CLI prints the final proof's claim on stdout, one line, `<identity> <io>`: each
digest's 8 lanes' canonical bytes in order, as an identity's `to_bytes` lays them, as 128 lowercase
hex digits. The line states that the program of `identity` exited 0 on the public input and journal
whose `io_digest` is `io` ([proof.md](spec/proof.md) §10.3). Nothing else goes to stdout; stderr
names the proof.

| exit | when |
| --- | --- |
| 0 | the final proof verifies; its claim is on stdout |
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

`crates/transcript/src/params.rs` and the A64 known answer in its `tests/permutation.rs` are one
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

P2BN254's constants, `RC` in `crates/transcript/src/p2bn254.rs`, and its known answer come from the
same generator, edited at the same three lines for BN254 ([transcript.md](spec/transcript.md)
§6.1), but no Sage run made them. A Python port of the generator did, written for the run and not
committed: its round numbers, Grain LFSR and sampling, diagonal draws with
`check_minpoly_condition`, `poseidon2()` and printout, line for line over GF(p), without
`algorithm_1` to `3`, which draw nothing. Before it was used, the port reproduced two Sage runs'
output value for value, each with its known answer:

- the script at BN254, line 9 set to line 10's prime and nothing else edited: HorizenLabs'
  published `poseidon2_instance_bn256.rs`, its `t`, `d`, `R_F` and `R_P`, `MAT_DIAG3_M_1`,
  `MAT_INTERNAL3` and all 192 values of `RC3`, and the answer of its
  `poseidon2_tests_bn256::kats()`;
- the A64 run above: `params.rs`'s 16 diagonal entries, from the seventh diagonal drawn, its 234
  round constants, and `GENERATOR_KAT`.

Edited for BN254, it printed `+++ R_F = 12, R_P = 56 +++`, the 68 rows of `RC3`, whose 92 nonzero
values are `RC` in order, and the permutation of `[0, 1, 2]` that
`the_bn254_permutation_is_our_known_answer` asserts. With Sage, the same checkout and `run.sage`
reproduce the run with these three edits in place of A64's:

```console
$ ed -s poseidon2_rust_params.sage <<'EOF'
109a
R_F_FIXED += 4 # P2BN254: A64's four extra full rounds against round skipping (ePrint 2026/306)
.
17c
t = 3 # P2BN254: rate 2, capacity 1
.
9c
p = 21888242871839275222246405745257275088548364400416034343698204186575808495617 # BN254's r
.
w
q
EOF
$ sage run.sage poseidon2_rust_params.sage
```

No Sage run has checked it yet: its `RC3`, without the partial rows' zero lanes, should be `RC` value
for value, and its last vector the known answer.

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
it. Each needs the owner's permission and runs on the dev box, from a clean worktree of the commit
under test, in release with one test thread; `/usr/bin/time -v` records a run's peak memory beside
its wall clock.

Three suites prove a statement of more than `K` shards, so more than one opening batch:
`guests/fib` at 500,000 steps at the standard heights, 45 shards in two batches. Each runs on a
line of its own, with its time and peak memory recorded:

- `verifier`'s `closing`, `more_than_k_shards`: the block proved, verified in memory and read back
  from its bytes, and closed natively; its copies tampered in the second batch refused by
  `verify_block` and the closing alike; a boundary state moved at the cut refused by the closing
  as not linking; the cut moved, refused.
- `recursion`'s `prove_final`, `more_than_k_shards`: the block proved to its final proof by
  `prove_final`, two leaves and one join, which `verify_final` accepts.
- `recursion`'s `prove_final`, `moved_boundary_state`: the block proved again and a leaf proved
  for each batch, then the second batch's leaf proved again from a boundary state moved at its
  first position, the cursor's last zero-window id or a lane of the global sponge. Each moved leaf
  proves and verifies, and the join's merge program refuses it as not linking, where the honest
  leaves' join plans and closes the block. No join is proved.

Measured on the dev server (32 vCPU, 247 GiB) in two runs of the gate on 2026-12-23, at 254b677
and at 3d01979, v3.1.0-beta's commit, whose only differences are in other tests: the closing suite
took 3 min 32 s and 3 min 37 s at peaks of 58.9 and 60.5 GiB, the final proof's 10 min 37 s and
10 min 42 s at 65.6 and 66.2 GiB, and the moved boundary state's 12 min 33 s and 12 min 41 s at
68.2 and 68.8 GiB, about 27 min in all. Each peak is the largest single process's resident set,
the test binary's (`/usr/bin/time -v`).

```text
# The statement in execution order, runs of K opened unpadded; then a statement of more than K
# shards proved, verified and closed, refused tampered in its second batch, with a boundary state
# moved at the cut and with the cut moved
cargo test --release -p prover --test streaming --test block -- --include-ignored --test-threads=1
cargo test --release -p verifier --test batches --test closing -- --include-ignored --test-threads=1 \
  --skip more_than_k_shards
/usr/bin/time -v cargo test --release -p verifier --test closing more_than_k_shards \
  -- --include-ignored --test-threads=1 --nocapture
cargo test --release -p checker --test tamper -- --include-ignored --test-threads=1

# The leaf and the join: a proved block's records, a leaf proved, each node's RX run against native
cargo test --release -p recursion --test leaf --test shard_recorded --test open_recorded \
  -- --include-ignored --test-threads=1
cargo test --release -p recursion --lib node::run::rx -- --include-ignored --test-threads=1

# The final proof: verify_final and the verifier CLI over a join's real final proof, then one
# block proved to its final proof, then the same block's final proof at two counts of shards in
# flight, the same bytes, then a block of more than K shards proved to its final proof, two leaves
# and one join; then that statement's leaves, one proved from a boundary state moved at the cut,
# which the join's merge program refuses
cargo test --release -p verifier --test final_proof --test cli -- --include-ignored --test-threads=1
/usr/bin/time -v cargo test --release -p recursion --test prove_final one_block \
  -- --include-ignored --test-threads=1 --nocapture
cargo test --release -p recursion --test prove_final max_in_flight \
  -- --include-ignored --test-threads=1
/usr/bin/time -v cargo test --release -p recursion --test prove_final more_than_k_shards \
  -- --include-ignored --test-threads=1 --nocapture
/usr/bin/time -v cargo test --release -p recursion --test prove_final moved_boundary_state \
  -- --include-ignored --test-threads=1 --nocapture
```

## 11. A release's Ethereum files

A core release carries two files in `wrap/`, beside the Go module: `verifier.json`, its key,
`{"vk", "fam", "circuit", "proving_key"}`, and `vector.json`, a statement that key accepts,
`{"identity", "input", "journal", "proof"}`, every value `0x` and lowercase hex. `vk` is
`ApogeeVerifier.Key.vk`'s 28 words in EIP-197's order, each G2 coordinate's imaginary part first:
α, β, γ, δ, IC0, IC1 and IC2, then G and GσNeg, the key of the circuit's one commitment, to the
values its lookups check ([proof.md](spec/proof.md) §10.5). `fam` is the 64 bytes of the digest of
the admitted identities, `circuit` and `proving_key` the SHA-256 of the compiled circuit and of the
proving key. A Prover Host proves a batch through `host::eth::prove` ([proof.md](spec/proof.md)
§10.5): its Groth16 proof is the Go prover's, `wrap wait`, a subprocess (step 7), 384 bytes,
A ‖ B ‖ C ‖ D ‖ PoK: Groth16's three points, then the commitment and its proof of knowledge.
`host json` refuses the form from before the range checks were lookups, a key of 18 words and a
proof of 256 bytes.

The steps, in order, on the dev server unless step 3 says otherwise, from the repository's root, in
a working directory `$W`, an absolute path. What each step measured is in the table after them.

1. **The Go build**, static, with gnark as `wrap/go.mod` pins it (v0.16.5) and Go 1.27.5 or
   later: the file's `go 1.27.5` is a minimum, so a newer Go builds with itself, and
   `GOTOOLCHAIN=go1.27.5` holds a build to 1.27.5, the Go of each release's kept build (this
   section's end):

   ```text
   (cd wrap && CGO_ENABLED=0 go build -trimpath -o "$W/wrap" .)
   ```

   A build has a kept build's bytes only if it is made the same way: for linux/amd64, with
   go1.27.5, from a clean checkout of the commit the kept build was made at, as Go writes that
   commit and whether the tree was modified into the binary (`go version -m` prints both), and with
   Go's module cache at the kept build's path, as the binary holds the paths of gnark-crypto's
   assembly files in that cache (`strings` on the kept build shows them).

2. **The op list, its circuit and the circuit's hash.** A batch of a guest at the standard
   heights is proved to its final proof, then W over it. Its input is the vault's 308 bytes, the
   one length the circuit takes, and its journal is not empty, as the Suite's forge tests cut a
   byte from each string of the vector:

   ```text
   cargo run --release -p host -- list <elf> <input> <advice> "$W"
   "$W/wrap" compile "$W/w.ops" "$W/w.circuit"
   ```

   `list` writes W's op list, `w.ops`, the same for every batch, and the batch's data tape and
   record, `w.data` and `w.record`; it prints `fam`. `compile` prints the circuit file's SHA-256,
   the same on every run, so anyone can rebuild both and compare it with `circuit`.

3. **A one-machine setup.** `setup` draws the key's secret inside its own process, from the
   operating system's random source, and writes the proving key and the verifying key alone. Whoever
   learned that secret could make a proof of any statement, a false one included, that the key's
   verifiers accept, so such a key is only as trustworthy as the machine and the run that made it.
   `GOMEMLIMIT` kept the bits circuit's setup within the dev server's 247 GiB:

   ```text
   GOMEMLIMIT=210GiB "$W/wrap" setup "$W/w.circuit" "$W/w.pk" "$W/w.vk"
   ```

   Two kinds of release key have come from it. **A dev key**, made on the shared dev server, for
   tests and for Production on the local test chain, 31337: v3.0.0-alpha's, which v3.0.1-alpha
   keeps. **The Beta key**, v3.1.0-beta's: Apogee's public product runs as a Beta on keys Apogee
   makes, this the first, on Ethereum mainnet too, until the wrap step's Groth16 proof is gone from
   settlement, in place of a public ceremony (step 4). It was made on a machine Apogee controls,
   with `wrap` built from v3.0.1-alpha's tag, its `setup` the same as v3.1.0-beta's, by a run that
   had no network: macOS's sandbox refused the run every network call and every file write outside
   the folder it wrote the two keys to, and `setup` neither prints nor writes the secret. Its
   fingerprint, the SHA-256 of its 28 `vk` words, each as 32 bytes big-endian, 896 bytes in all, is
   `2e6058adc0c179b56c1223b7e1be453918536e6ee2a1d3dcaf76a2e49a1fdfdb`; the Suite takes no other
   one-machine key for Production on Ethereum mainnet. Trusting the Beta key is trusting Apogee,
   which made it: whoever kept its secret could make a proof of a false statement that every
   verifier holding the key accepts. On that machine, an 18-core Apple M5 Pro with 48 GiB, the setup
   took 8 min 37 s and 22.1 GiB at peak under `GOMEMLIMIT=30GiB`, and `prove` of the echo batch, the
   heavy test's (below), 43.3 s and 19.3 GiB with a build of `host` running beside it; both peaks
   are macOS's peak memory footprint.

4. **A phase-2 ceremony**, from which no release's key has come yet: the Beta runs on the Beta key
   instead (step 3). Its steps, over Perpetual Powers of Tau's phase-1 file at the circuit's domain
   or above, as snarkjs's README lists them, its blake2b checked against the published one:
   `powersOfTau28_hez_final_24.ptau` for this circuit's 2^24, which holds while `compile` counts at
   most 16,777,216 constraints (the measurement build, at 2^26, needed
   `powersOfTau28_hez_final_26.ptau`; the bits circuit, at 2^28, the complete
   `powersOfTau28_hez_final.ptau`, 268,435,456 constraints at most):

   ```text
   "$W/wrap" p2-init "$W/w.circuit" <ptau> c0
   "$W/wrap" p2-contribute c<i-1> c<i>        each contributor in turn; prints c<i>'s SHA-256
   "$W/wrap" p2-verify "$W/w.circuit" <ptau> c1 … cn
   "$W/wrap" p2-final "$W/w.circuit" <ptau> <beacon> "$W/w.pk" "$W/w.vk" c1 … cn
   ```

   `p2-verify` checks each contribution against the one before; `p2-final` verifies them again
   and seals the last with `<beacon>`, hex, public randomness fixed before it is known. Each
   contribution updates the commitment key's secret σ as it updates δ (gnark's `mpcsetup`), so the
   commands are the same with the lookups. None of the four has run at full size: measure
   `p2-init` on the dev server before a ceremony is scheduled. A key `setup` makes on one machine
   has G ≠ γ, as gnark's `Setup` draws G at random, and a key `p2-final` seals has G = γ, both
   G2's generator ([proof.md](spec/proof.md) §10.5; `TestEndToEnd` and `TestCeremony` hold both).
   The Suite runs Production on Ethereum mainnet and the local test chain, 31337, alone. It takes a
   key of the first shape on 31337, and on Ethereum mainnet only one it pins by its fingerprint, the
   Beta key alone, refusing any other of that shape with 409 `dev_key`; a key of the second shape it
   takes on both chains (apogee-coordination's chain configuration). The shape tells `setup`'s keys
   from `p2-final`'s, not a ceremony of many contributors from one machine's run of the p2 steps, so
   what operators enable for Production stays the gate.

5. **Export, the reference proof and the two files**:

   ```text
   "$W/wrap" export "$W/w.vk" "$W/w.circuit" "$W/w.pk" > "$W/w.export"
   "$W/wrap" prove "$W/w.circuit" "$W/w.pk" "$W/w.data" "$W/w.record" "$W/w.proof"
   cargo run --release -p host -- json "$W" wrap
   ```

   `prove` prints d. It reads no op list: the circuit holds the checks, and the witness is the
   circuit's inputs alone ([proof.md](spec/proof.md) §10.5). `wait`, over the same five files, is
   `prove` with the circuit and the key loaded first: it reads the lanes, and proves, once a line,
   a newline alone, comes on its stdin, and stdin's end before that line, as when whoever started
   it gives up or dies, is an exit 1 with no proof.
   `json` writes `wrap/verifier.json`, the export's 28 words and its hashes and the record's
   `fam`, and `wrap/vector.json`, the record's identity, input and journal and the proof's 384
   bytes; it refuses an export not of `wrap export`'s form with 28 words, a record that does not
   read or whose `fam` is not the code's, `recursion::prove::fam`, and a proof of another length.
   `host list` exits 1 on a failure and `host json` too; either exits 2 on a usage error.

   The usage's line for `wait`, two spaces then `wait <circuit> <pk> <data> <record> <proof>`, is
   an interface: a Prover Host given a `wrap` runs it with no command as it starts, and starts only
   if it exits 1 with that line on its stderr, as v3.0.0-alpha's `wrap` has no `wait`
   (apogee-coordination's row on a release's Ethereum files). `TestUsageNamesWait` holds the usage
   to that line, so a release that words it otherwise fails its own tests instead of every Prover
   Host's start.

   The circuit's range checks, `RANGE`'s, `HALVES`'s and those of d's SHA-256 (each record lane's
   seven bytes and each sum's carry), all go through one range checker, which looks each value's
   limbs up in a table of small integers for each limb width. d's SHA-256 also looks each word's
   chunks up beside their spreads, each bit i moved to bit 2i, in tables of its own, so that its
   XORs, ANDs and majorities are sums of spreads. Every lookup draws its challenge from the
   circuit's one commitment, D, to private wires alone. `compile` refuses a circuit of any other
   number of commitments, or one committing a public wire, and `prove` and `wait` one without its
   commitment; both hash D into `h` by SHA-256 ([proof.md](spec/proof.md) §10.5), as every check of
   the proof must. `export` prints one JSON object, `{"vk", "circuit", "proving_key"}`, each value
   `0x` and lowercase hex: `vk` the key's words, 32 bytes each, in `ApogeeVerifier.Key.vk`'s
   order, and `circuit` and `proving_key` the SHA-256 of the circuit's file and of the proving
   key's file; it refuses a key of any other shape than one public input, `d`, and one
   commitment, to no public wire, and a key with a point at infinity, as `d`'s IC1 is when `d`
   is in no constraint.

6. **In the tag's tree**: commit `wrap/verifier.json` and `wrap/vector.json`, then make the
   annotated tag at that commit. Until the wrap step and its Groth16 proof are gone, every
   release's tag is a pre-release, `vX.Y.Z-alpha` or `vX.Y.Z-beta`, never a bare `vX.Y.Z`; a tag
   never moves, so the tags made stay as they are. The Suite reads `wrap/verifier.json` from its
   copy of the tag (`server/cores.js`'s `key`): a release without one has no Production verifier.
   Its forge tests hold `ApogeeVerifier` to the vector.

   Before the tag, three tests on that commit tie the key's files to the code, each run's log kept
   with the release's records:

   ```text
   cargo test --release -p recursion --test wrap -- --include-ignored --test-threads=1
   APOGEE_WRAP_RELEASE_OPS="$PWD/target/tmp/wrap/w.ops" \
     go test -C wrap -run TestReleaseCircuit -v -timeout 0 .
   cargo test -p host --test eth the_release_fam_is_the_codes
   ```

   The first, `a_final_proof_wraps` (below), holds the `w.ops` it writes to the SHA-256 it names:
   the code makes the release's op list. It also holds its record's `fam` to
   `recursion::prove::fam`. The second holds that list to the same SHA-256, compiles it with a
   `wrap` it builds as step 1 does, and holds the circuit file's SHA-256 to `verifier.json`'s
   `circuit`, the hash `export` took of the circuit the key was set up over: the list makes that
   circuit. The third, in every workspace run, holds `verifier.json`'s `fam` to
   `recursion::prove::fam`, the digest of the identities `prove_final` admits: a verifier made from
   the release admits the node programs the code proves with. An op list the code makes anew fails
   the first two until both name its hash, and needs a new circuit and key. `compile` refuses a
   list of no ops, whose circuit would hold d to the record and check nothing else, so that a key
   set up over it would accept any statement.

   The review's attacks on the circuit and its keys, `wrap/review_test.go`, slow ones included,
   also run on that commit before the tag, with `-timeout 0` as the file's header asks, the run's
   log kept with the release's records too:

   ```text
   APOGEE_WRAP_SLOW=1 go test -C wrap -run '^TestReview' -v -timeout 0 .
   ```

   CI's `wrap` job runs the module's tests that need none of its variables, `TestUsageNamesWait` and
   `TestReleaseVector` among them (`.github/workflows/ci.yml`), and passes on that commit before the
   tag. `TestReleaseVector` holds the two files to each other: `ApogeeVerifier`'s equations, written
   in Go, accept `vector.json`'s proof under `verifier.json`'s key for the d formed from its `fam`
   and the vector's identity, input and journal, and refuse it for d + 1 and for a journal byte
   flipped, so a release that changes its key makes both files anew.

7. **The proving key and the circuit travel by SHA-256**, outside the tree: `w.pk` and `w.circuit`
   are each kept as a file named by its SHA-256, `verifier.json`'s `proving_key` and `circuit`. A
   release whose key is a one-machine setup's, as every release's so far, does not publish them:
   Apogee's own Prover Hosts hold them. A release whose key is a ceremony's would publish both for
   any operator. A Prover Host's operators supply both, with `wrap` built from the tag's `wrap/`. As
   it starts, the machine holds each of the two files to the SHA-256 its operators give it, which
   for the release's files are `verifier.json`'s `proving_key` and `circuit`, and refuses a `wrap`
   without `wait` (step 5); it hands the three paths to `host::eth::prove` (`host::eth::Prover`).
   The call starts `wrap wait` before it proves the wrap step, so the Go prover loads the circuit
   and the key while the wrap step is proved and holds them in memory beside it: 13.4 GiB more at
   that time, measured on the dev server at 67bec84 in a Prover Host's Production batch at 8 shards
   in flight. Once the wrap step is proved and its op list built for the data tape, the call writes
   the batch's data tape and record, about 9 MB, to a directory under `TMPDIR`, which it removes,
   and hands them over with a newline on the Go prover's stdin; on any path out before the proof it
   kills the Go prover and reaps it.

The heavy test `recursion --test wrap` (`a_final_proof_wraps`) writes `w.ops`, `w.data` and
`w.record` to `target/tmp/wrap`; given `APOGEE_WRAP=$W`, holding `wrap`, `w.circuit` and a proving
key `w.pk`, it also proves the batch through `host::eth::prove` and writes `w.proof` and
`vector.json` beside them, that key's vector. With that key's export there, `host json` writes its
`verifier.json` beside the same `vector.json`: the release's, when the key is the release's.
Measured on the dev server at e2ccee2, without `APOGEE_WRAP` the test took 8 min 40.1 s and
55.4 GiB; with it, see the table.

```text
APOGEE_WRAP="$W" cargo test --release -p recursion --test wrap \
  -- --include-ignored --test-threads=1 --nocapture
"$W/wrap" export "$W/w.vk" "$W/w.circuit" "$W/w.pk" > target/tmp/wrap/w.export
cargo run --release -p host -- json target/tmp/wrap target/tmp/wrap
```

**What the steps cost**, measured on the dev server (32 vCPU, 247 GiB) over bbcf4d0's op list or,
for this circuit, e2ccee2's, but where marked est. Three circuits. The **bits circuit** is
bbcf4d0's own: a range check of k bits takes the value's k bits as wires and k + 1 constraints,
and d's SHA-256 is worked bit by bit. The **measurement build** checked `RANGE`, `HALVES` and the
digest's one plain range check by gnark's lookups (`std/rangecheck`), under one commitment, and
left the digest's other bit decompositions as at bbcf4d0. **This circuit** is the code's here,
measured at e2ccee2: every range check through its one checker, a table for each limb width, and
d's SHA-256 by lookups of chunks and spreads, all under one commitment. Its op list, 12,099,844
ops to bbcf4d0's 17,056,928, reduces values that thousands of products share (a challenge's
powers, for one) modulo the core's prime p once, where each is made, not at each product
([recursion.md](spec/recursion.md) §6.7). It also takes a conjugate (x^p, x's second coordinate
negated) as one subtraction, not a power, and the wrap step's (W's) own key as constants, not as
lanes it proves again; it no longer hashes the final response into the transcript, as no
challenge is drawn after it; and it drops what no check needs.

| | the bits circuit | the measurement build | this circuit |
| --- | --- | --- | --- |
| constraints, domain | 260,986,266, 2^28 | 38,718,689 (53,140,950 wires), 2^26 | 14,618,544 (18,710,419 wires), 2^24, 2,158,672 (12.9%) to spare |
| circuit file | 9.70 GB | 4.68 GB | 3.36 GB |
| `compile` | 16 min 24 s, 160.6 GiB | 3 min 59.6 s, 52.7 GiB | 3 min 7.4 s, 50.1 GiB |
| dev `setup` | 1 h 8 min, 227.9 GiB under `GOMEMLIMIT=210GiB`; proving key 98.5 GB, verifying key 716 bytes | 24 min 28.8 s, 64.9 GiB; proving key 17.2 GB, verifying key 1,040 bytes | 7 min 36.8 s, 22.7 GiB; proving key 5.81 GB, verifying key 1,040 bytes |
| `prove`, from cold | 16 min, 200.5 GiB under `GOMEMLIMIT=210GiB`: about 14 min reading the key and the circuit from a disk that reads 125 MB/s, then 1 min 49 s proving (gnark's solver 16.1 s, its prover 92.9 s) | 4 min 51.7 s, 53.4 GiB: about 3 min 54 s reading the key, the circuit and the op list and building the witness, then 55.9 s proving (gnark's solver 16.6 s, its prover 39.3 s) | 2 min 26.6 s, 20.0 GiB: about 2 min 6 s reading the key, the circuit and the op list and building the witness, then 20.0 s proving (gnark's solver 8.1 s, its prover 11.9 s) |
| the heavy test, with `APOGEE_WRAP` | 17 min 58 s, 199.5 GiB | not run | 11 min 43.0 s, 55.6 GiB |
| phase 1's points, in memory | est. 96 GiB | est. 24 GiB | est. 6 GiB |
| `p2-init`, `p2-verify`, `p2-final`, each | est. 27 h | est. 4 to 7 h | est. 1.5 to 2.6 h |

This circuit's count is 26 above its range checker's own cost model, the one by which it picks its
limbs' width: est. 14,618,518 over the op list's ops as counted on the dev server at e2ccee2. The
width is 17 bits here, for the op list's 638,416 range checks of 2 to 187 bits, `HALVES`'s 13,192
of 127 bits and d's 72,096 byte and carry checks: 3,359,324 constraints, for 3,097,164 lookups, a
constraint each, and 17 tables, one for each width from 1 to 17 bits. To that come 15,328
Poseidon2 permutations at 276 each, 4,230,528; 4,692,981 products of two wires; the list's 990,334
checks of one bit; d's other 1,294,312 constraints, measured on a Mac over the whole record; and
51,039 more: `HALVES`'s two other constraints each, and one for each of the list's 14,562 `EQUAL`s
and 29,881 sums of 300 terms or more. The same sum comes within 250 constraints of each test list
in `wrap/testdata` compiled with d on a Mac.

The bits circuit's earlier estimate, 86.8M constraints at 2^27, was a third of what it measured. For
its proof a faster disk, or a key already in memory, takes most of the 14 min away; its machine
needs at least 256 GiB. This circuit's proof, its files already in the page cache, took
1 min 17.7 s and 19.6 GiB, 57.7 s of it before gnark's solver. Most of that was not reading: gnark's
`frontend.NewWitness` walks every field of the witness's circuit three times, and the circuit then
held the op list, 12,099,844 ops; the walk took 31.6 s on an 18-core Mac, est. 34 to 42 s on the dev
server. The rest was reading the circuit, 5.82 s, the key, est. 6 to 13 s, and the op list, 2.41 s
at most. The table's `prove` rows, and these, are measured from a `prove` that took the op list.
`prove` builds the witness from the circuit's inputs alone, 0.18 s on the same Mac, the same
witness bytes, and reads no op list. On the dev server at 67bec84, the echo batch's files in the page
cache, it took 34.0 s and 19.2 GiB, about 13 s of it before gnark's solver, where v3.0.0-alpha's
`wrap`, given the op list, took 1 min 17.9 s and 20.0 GiB; and the heavy test with `APOGEE_WRAP`,
which starts `wrap wait` before the wrap step, took 10 min 34.1 s and 61.2 GiB, the table's 11 min
43.0 s and 55.6 GiB before. Its peak is the test's own process, not the Go prover's beside it; what
raised it was not isolated. Phase 1's points are est. from their count, 384 bytes times
the domain's size. The phase-2 steps, gnark's single-threaded initialization each,
are est. linearly from two small runs: one at 224k constraints, where a contribution took 1 s,
gives the bits circuit's 27 h, the measurement build's 4 h and this circuit's 1.5 h; one of a
165,765-constraint circuit with one lookup commitment, whose phase-2 initialization took
1 min 47 s on an 18-core Mac, gives the measurement build's 7 h and this circuit's 2.6 h.

**Each release's `wrap`**, as Apogee keeps it: a file named by its SHA-256, as the circuit and the
proving key are, built for linux/amd64 with go1.27.5 (step 1 says when a build has its bytes).

| release, at | its `wrap` | built at |
| --- | --- | --- |
| v3.0.0-alpha, 1c7ff09 | `f6c0fe61c99378757814f234878a4a00f7cf7528c7e38eadf41a54530cf91441`, 15,533,468 bytes | e2ccee2, an ancestor of the tag, to whose `wrap/` the tag adds only tests, `verifier.json` and `vector.json` |
| v3.0.1-alpha, 67bec84 | `d8509236251de7138a65470105d9335dcf809f22f4522ffe78ba311c83e04875`, 15,543,461 bytes | 67bec84, the tag's commit |
| v3.1.0-beta, 3d01979 | `993549a456b18ca19d8044e098308aedc0291e3bd06cca82cd37e039021e5efb`, 15,543,461 bytes | 3d01979, the tag's commit |

v3.0.0-alpha's and v3.0.1-alpha's do not serve each other's Prover Host: v3.0.0-alpha's `prove`
takes six files, the op list among them, and it has no `wait`; v3.0.1-alpha's `prove` takes five
and refuses six. v3.1.0-beta's is v3.0.1-alpha's code but for one line of its usage, `setup`'s.
v3.0.1-alpha keeps v3.0.0-alpha's circuit, keys and op list; v3.1.0-beta keeps its circuit and op
list, with the Beta key in place of its keys. v3.0.1-alpha's tag message, which cannot change,
leaves out a change to `host::eth`'s API: `Lanes` and `lanes` are new, `Listed` is `{ops, lanes}`,
and `groth16` takes `Lanes`. v3.1.0-beta's tag message leaves out dc066f3, two lines of pcs's
`src/prove.rs` that drop `sigma_direct` from an import a release build warned was unused and name
it by its path in a check that runs only with debug assertions; what the code does is unchanged.
