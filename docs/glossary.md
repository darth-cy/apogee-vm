# Glossary

The project's own vocabulary, one line a term, each linked to the section that defines it. Terms
the literature fixes (GKR, LogUp, RISC-V) are not listed.

| term | meaning | defined in |
| --- | --- | --- |
| A64-C5 | the prime `2^64 − 59`; `Fp`, the base field, is the integers modulo it | [primitives.md §1](spec/primitives.md) |
| admitted list, admitted digest | the identities a node admits, the leaf's and the join's, in its public input; `fam`, their digest. The final verifier holds the list from its own channel | [recursion.md §1.1, §1.4](spec/recursion.md) |
| advice | memory whose initial values the prover chose, bound by nothing | [public-values.md §6](spec/public-values.md) |
| anchor | the tuple a precompile call's ecall row writes and its frame row reads, pairing the two | [precompiles.md §2](spec/precompiles.md) |
| archived path | proving from a held `TraceArchive`; only the tamper harness does | [streaming.md §6](spec/streaming.md) |
| artifact | a circuit as data, `CircuitArtifact`; also an exported `ProgramImage` | [gkr.md §4](spec/gkr.md), [program.md §3](spec/program.md) |
| base claims | each committed column's claimed value where the backward pass ends | [gkr.md §5](spec/gkr.md) |
| base field, challenge field | `Fp`, every committed and statement value, and `Fp2 = F_p[x]/(x^2 − 2)`, every challenge and every value one reaches | [primitives.md §1](spec/primitives.md) |
| batched proof, sibling, chain | the advice a batch opens a table's touched keys by: their pruned trie's siblings, each owned by the chain of the last touched key under its parent | [precompiles.md §6.2](spec/precompiles.md) |
| block | `BlockProof`: config, statement, its shards' proofs and its opening batches | [proof.md §1](spec/proof.md) |
| block claim | `(identity, io)`: the program of that identity exited 0 on the public input and journal whose digest is `io` | [proof.md §10.3](spec/proof.md) |
| boundary | the registers' and pc's final timestamps and values; they have no rows | [memory.md §4](spec/memory.md) |
| cached entry | a sub-expression inlined into its list's gates, not a column | [gkr.md §3](spec/gkr.md) |
| canonical form | an element as its value below the modulus: an `Fp` in 8 bytes little-endian, an `Fp2` as its two coordinates' | [primitives.md §1](spec/primitives.md) |
| challenge slot | a gate coefficient's challenge: drawn, or derived by the verifier | [gkr.md §3, §5](spec/gkr.md) |
| channel | one LogUp identity over a shard's lookups into one table | [lookup.md §1](spec/lookup.md) |
| claims chain | block claims hashed one after another in block order; a join's journal holds its piece of it, `h_start` to `h_end`, a leaf's being empty, and the final verifier recomputes it over the final proof's claim | [proof.md §10.4](spec/proof.md) |
| closing | holding a block's merged segment to its statement's header, C1–C5: the statement walk anchored at both ends, the key, the strings' digests, the memory reconciliation; it yields the block's claim | [proof.md §10.3](spec/proof.md) |
| column claims | every committed column's base claim at one point, which the shard's opening batch opens | [proof.md §5](spec/proof.md) |
| commitment, opening | Akita's commitment to one group of columns — `M`, `W` or `S` — and the one proof of every claim on the groups of an opening batch's shards | [pcs.md](spec/pcs.md), [proof.md §3, §5](spec/proof.md) |
| composition assumption | that each proof stays an argument of knowledge when its Fiat–Shamir hash, Poseidon2, runs inside the node that verifies it; a final proof's claims rest on it | [architecture.md §4](architecture.md) |
| copower | `x < p` as `x·2^32/p < 2^32`, void without a direct bound | [lookup.md §11](spec/lookup.md) |
| cursor, key root | the statement walk's per-family counts and last zero-window id at a position, sealed; a Merkle root over the key's `(family, height, M lanes, setup digest)` entries, `kt` | [proof.md §10.1](spec/proof.md) |
| cycle-owning | the execution families 0–6, whose rows are cycles | [execution-trace.md §11](spec/execution-trace.md) |
| decoded table | an instruction family's setup columns: row `i` is pc `2i` | [program.md §5](spec/program.md) |
| discharge | the rule that each lookup is one leaf of its tree | [lookup.md §11](spec/lookup.md) |
| enforcing, producing | a gate vanishing on every row; one writing the next layer | [gkr.md §1](spec/gkr.md) |
| Ethereum proof | the Groth16 proof, on BN254, of the circuit that verifies the wrap step's proof: 384 bytes, which an app's verifier contract, `ApogeeVerifier`, checks against `d` | [proof.md §10.5](spec/proof.md), [architecture.md §2](architecture.md) |
| extra mask, kind, kind bit | `family_extra_mask` = `1 << kind`, a kind being a mnemonic's index; `b_k` its bit | [program.md §6](spec/program.md) |
| family | a circuit and the rows it proves: instructions (0–6), memory locations (7–11) or precompile calls (12–14, 21–28) | [circuits.md §1](spec/circuits.md) |
| final proof, final verifier | the top node's proof and its claims, no segment open; `verify_final`, F1–F6, the `verifier` CLI's one form | [proof.md §10.4](spec/proof.md), [tools.md §6](tools.md) |
| frame | an execution family's queries; a precompile call's RAM words, which its frame family's row reads and writes | [memory.md §2](spec/memory.md), [precompiles.md §1](spec/precompiles.md) |
| gate list, row-wise, halving | the gates from layer `k` to `k + 1`, keeping the height or halving it | [gkr.md §1](spec/gkr.md) |
| gated key, neutral tuple | a lookup tuple under its selector; off, it reads a neutral table row | [lookup.md §4](spec/lookup.md) |
| generic table | the tagged table of `ZeroEntry`, `AND`, `SIGN`, `POW`, `POW_W` | [lookup.md §9](spec/lookup.md) |
| global transcript, global state digest | G1–G9: the statement, then the memory challenges; G9 seeds each shard and each opening batch | [proof.md §2](spec/proof.md) |
| Go prover, `wrap` | the Go module in `wrap/` and its binary: it turns the op list into the Ethereum proof's circuit and makes the circuit's keys and proofs; `wrap wait` loads the circuit and the key first and proves once a newline comes on its stdin | [tools.md §11](tools.md) |
| `HALT_PC` | 1: the exit row's `next_pc`, the pc's final value | [memory.md §5](spec/memory.md) |
| height | a family's rows a shard: `2^12`, `2^16`, `2^18`, `2^20` or `2^22` | [program.md §7](spec/program.md) |
| identity, image column | a digest, 8 `Fp` lanes, of the code version, `VmConfig` and entry pc; meant to commit the decoded tables and the image column too | [program.md §8](spec/program.md) |
| in flight | shards worked at once, at most `max_in_flight`, 8 by default | [streaming.md §5](spec/streaming.md) |
| journal | the public output: what the guest leaves in the output window | [public-values.md §1](spec/public-values.md) |
| laws | Laws 1–4: locality, derived width, top layer, single source of truth | [gkr.md §4](spec/gkr.md) |
| layer | layer 0 the committed columns, the top the outputs; `L{k}[j]` between | [gkr.md §1](spec/gkr.md) |
| live row, padding row | `m_pc = 1`, or a zero row; in a decoded table, an instruction, or −1 throughout | [memory.md §2](spec/memory.md), [program.md §5](spec/program.md) |
| `M`, `W`, `S`, `V` | memory, witness and setup columns; virtual tables. W also names the wrap step | [gkr.md §2](spec/gkr.md) |
| multiplicity | a channel's `W` column counting each table row's lookups | [lookup.md §7](spec/lookup.md) |
| node, leaf, join | a guest whose execution verifies batches of blocks and lower nodes' proofs, at a layer above theirs; a leaf verifies one batch of at most `K` shards and passes its segment up open, closing no block; a join verifies at most `F` node proofs and closes the blocks they complete, at most `F` | [recursion.md](spec/recursion.md), [orchestration.md §3.1](spec/orchestration.md) |
| one-machine setup, dev key, Beta key | a key `wrap setup` makes, its secret drawn in one run on one machine: whoever kept the secret could prove a false statement under it, so the key is only as trustworthy as that run; the dev key, v3.0.0-alpha's and v3.0.1-alpha's, for tests and the local test chain; the Beta key, v3.1.0-beta's, made by Apogee, the first key the Beta runs on, Ethereum mainnet included | [tools.md §11](tools.md) |
| op list | the wrap step's verification recorded as ops over BN254's scalar field, `w.ops`, the same for every batch: `recursion::ops` writes it and `wrap compile` turns it into the circuit | [recursion.md §6.7](spec/recursion.md), [tools.md §11](tools.md) |
| op program, park | the ops `MPT_ROOT` evaluates a pruned trie by, LOAD, SIB and JOIN; a park, the value an op leaves for a later JOIN | [precompiles.md §6.3](spec/precompiles.md) |
| opening batch, batch transcript | a range `[a, b)` of statement shards whose claims one Akita proof opens, a block's batches the runs of `K` = 32, `[jK, min((j + 1)K, n))`, the last holding the rest, and a leaf's any range of 1 to `K` of them, at any start; O1–O3, the fresh sponge it is opened in | [proof.md §5.1, §5.2](spec/proof.md) |
| padding contract | `padding.row` makes row-local relations vanish and tree inputs 1 | [gkr.md §4](spec/gkr.md) |
| pass 1, pass 2 | executing to fix the statement; again to prove each shard, opening each batch as soon as its last shard is proved | [streaming.md §2](spec/streaming.md) |
| precompile, delegation | an ecall a circuit of its own answers over a frame: the Poseidon2 permutation, `mul_div_u256`, a crit-bit trie's root, Falcon-512's lattice check, decoder and sampler | [precompiles.md](spec/precompiles.md) |
| Prover Host | Apogee's machine that checks an app's batches with the core and, in Production, proves them for Ethereum through `host::eth::prove` | [tools.md §11](tools.md) |
| public window | windows 2 and 3 at `2^12`: input at `0x8000`, journal at `0xC000` | [public-values.md §2](spec/public-values.md) |
| query | one read and one write at one address in one cycle | [execution-trace.md §3](spec/execution-trace.md) |
| reconciliation | `∏ read roots · R_b = ∏ write roots · W_b`, once a statement | [memory.md §4](spec/memory.md) |
| registry | `family_circuit`: each family's one circuit | [circuits.md §1](spec/circuits.md) |
| scratch | `scratch[i]`, a flat relation's intermediate, one per inner column | [gkr.md §2](spec/gkr.md) |
| segment | what verifying one opening batch establishes, merged with its neighbours until its block closes: its range, the global sponge and the cursor at both ends, the key root, its roots' products, the strings' digests it took and the challenges it ran under | [proof.md §10.2](spec/proof.md) |
| shard | `h` rows of one family, or one window, proved alone but for the memory argument and its opening batch | [streaming.md §4](spec/streaming.md) |
| shard digest | S5: `digest()` of the shard transcript after its GKR pass, binding its claims; its opening batch absorbs it at O2 | [proof.md §4, §5](spec/proof.md) |
| slot | `Δ` in a cycle's timestamps `4c + Δ`; a `ProgramImage` halfword; a frame position | [execution-trace.md §1](spec/execution-trace.md), [program.md §2](spec/program.md), [memory.md §2](spec/memory.md) |
| snapshot | a guest database's digest: its tables' roots folded by `poseidon2_compress` in the schema's order | [guest-program-manual.md §3.3](guest-program-manual.md) |
| soundness error, term | a bad set's density for one draw; a proof's error is its draws' terms summed, a tree's its proofs'. The memory argument's term leads, below `2^−89.5` a statement at its row cap, LogUp's `g` next | [proof.md §11](spec/proof.md) |
| standard height, supported pair | the one height recursion verifies a family at, the same for every guest; a supported family at it | [circuits.md §1.1](spec/circuits.md), [orchestration.md §1.2](spec/orchestration.md) |
| statement | `PublicInputs`: input, journal, exit status and the execution's record; at most `2^32` rows, each shard at its family's height | [proof.md §1](spec/proof.md) |
| statement digest, `d` | the Ethereum proof's one public input: SHA-256 of `apogee-vm/eth/v1`, `fam`, the claim's identity, the input's length, the input and the journal, its top three bits cleared | [proof.md §10.5](spec/proof.md) |
| statement shard, shard-set exactness | a `(family, index)` below its count; a block proves each once, in order | [proof.md §1](spec/proof.md) |
| tamper twin | a forgery proved as an honest prover would, refused in its class | [circuits.md §3](spec/circuits.md) |
| tape | `checker::tape`'s listing of the global transcript's messages | [tools.md §4](tools.md) |
| trie, table, crit bit | a table's keys, one length, and their leaves as its canonical crit-bit trie, each branch at the least bit where its keys differ; the root is the table's digest | [precompiles.md §6.1](spec/precompiles.md) |
| tuple | `T(AS, ADDR, TS, VAL)`: a memory access as one `Fp2` element | [memory.md §1](spec/memory.md) |
| `VmConfig` | a program's families, their heights, `bytecode_size_words` | [program.md §7](spec/program.md) |
| window | `h` words from byte `4h·w`, initialized and torn down by one shard | [memory.md §3](spec/memory.md) |
| wrap step, wrap layer | a join of one child, the top node, at layer 256, its transcript Poseidon2 over BN254's scalar field and its opening Akita-G; its record holds `fam`, the top claim's identity, the input and the journal, and the Ethereum proof's circuit verifies its proof. The specs write it W, apart from the witness columns' `W` | [recursion.md §4.8](spec/recursion.md), [proof.md §10.5](spec/proof.md) |
| write-side induction | an execution family writes only words, so operands need no bound | [memory-ops.md §5](spec/memory-ops.md) |
