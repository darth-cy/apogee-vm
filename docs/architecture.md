# Architecture

Apogee proves executions of RV64IMAC programs. This page is the system end to end: what a proof
states, how one is made and checked, what it assumes and where it stops. Each paragraph names the
page that specifies its subject; [glossary.md](glossary.md) indexes the vocabulary.

Every committed column is committed, and every claim on one opened, by Akita
([pcs.md](spec/pcs.md)): the setup columns in the key, digested into the identity; each shard's
memory columns in the statement, before the memory challenges; its witness columns in its proof,
before its lookup challenges ([proof.md](spec/proof.md) §3). The suites that prove a statement are
`#[ignore]`d for their cost, and run by name.

## 1. What a proof states

A verifier holds two things it does not take from the prover's word, one of them from a channel the
prover does not control ([proof.md](spec/proof.md) §1, §3):

- the **program identity**, a digest of eight field elements: of the code version, the program's
  `VmConfig` — the circuit families it uses and their heights — its entry pc, the commitments to its
  instruction tables, its initial memory image and the generic lookup table, and those families'
  circuits ([program.md](spec/program.md) §8);
- a **verifying key**: that config, those commitments and each family's circuit. Loading it
  recomputes the identity from its own contents and holds its circuits to the registry's bytes
  ([proof.md](spec/proof.md) §7).

The proof's **statement**, `PublicInputs`, carries the public input bytes, the public output bytes
(the **journal**), the exit status, and the record of the execution's shape — shard counts, its
statement order, memory windows, the final registers and pc, and every shard's memory commitment —
but no shard's memory roots, which each shard's proof outputs ([proof.md](spec/proof.md) §1).

A proof that verifies is meant to establish that the program of that identity, started at its entry
pc over its image, with the public input in its input window and some advice of the prover's
choosing, executes instruction by instruction to `EXIT` with status 0, having written that
journal: no other status has a proof ([proof.md](spec/proof.md) §6). Nothing is claimed of the
advice, and nothing is hidden: no proof is blinded.

A block reaches a verifier compressed by **recursion** into one **final proof**
([proof.md](spec/proof.md) §10.4): the top proof of a tree of node programs that verified it, whose
journal holds the chain of its **block claim**, the claim itself beside it. The claim is an
identity and the digest of a public input and a journal, stating that program exited 0 on those
bytes. Its verifier holds the **admitted list** in place of one identity: the identities of the node
programs it trusts, from its own channel ([recursion.md](spec/recursion.md) §1.4). The `verifier`
CLI accepts a final proof and nothing else ([tools.md](tools.md) §6).

On Ethereum, an app's verifier contract, the Suite's `ApogeeVerifier`, accepts instead the final
proof's **Ethereum proof**: 384 bytes, a Groth16 proof of a circuit that verifies the proof of one
more step over the final proof, the **wrap step**. Its one public input is a digest of the admitted
list's digest, the claim's identity, the public input and the journal (§2, step 7).

How the core coordinates with the other Apogee components is canonical in apogee-coordination
(`../apogee-coordination/README.md` in the workspace, `github.com/darth-cy/apogee-coordination`).

## 2. From a binary to a proof

1. **The program.** `loader` reads the ELF into a `ProgramImage`, expanding compressed instructions
   in place; `isa` decodes; `program` routes each instruction to one of seven instruction families,
   builds every family's decoded table — a row per halfword of code — and digests the identity
   ([program.md](spec/program.md)).
2. **Execution.** `emulator` runs the guest. A cycle is one row of the family that owns its
   instruction, recording its memory queries: timestamped reads and writes of the pc, registers and
   RAM ([execution-trace.md](spec/execution-trace.md)). A guest issues no system call but `EXIT`
   and the precompile calls, the Poseidon2 permutation, a 256-bit `mul_div`, a crit-bit trie's
   root, and Falcon-512's lattice check, decoder and sampler, each a frame of RAM a circuit of its
   own answers ([precompiles.md](spec/precompiles.md)): its input, journal and advice are regions
   of memory ([public-values.md](spec/public-values.md), [ecall-abi.md](spec/ecall-abi.md)).
3. **Shards.** A family's rows are cut into **shards** of the family's height, a power of two
   between `2^12` and `2^22`. The memory an execution touches is covered by shards of the window
   families, which give each word its initial and final tuple ([memory.md](spec/memory.md) §3). A
   shard is the unit of proving ([circuits.md](spec/circuits.md) §1).
4. **A shard's proof.** The family's GKR circuit is run backward from its outputs to its base
   columns, a sumcheck a layer ([gkr.md](spec/gkr.md)), ending on one point at which every base
   column is claimed; the shard's transcript ends in its digest, which binds the claims, and the
   proof leaves them to its opening batch ([proof.md](spec/proof.md) §4, §5).
5. **The block.** A `BlockProof` is the statement, its shard proofs and its **opening batches**:
   the runs of `K` = 32 shards in statement order, the last holding the rest, which partition them,
   each with one Akita proof opening every claim of its shards against the columns' commitments
   ([proof.md](spec/proof.md) §5.1, [pcs.md](spec/pcs.md) §7). `verify_block` runs the global
   transcript and the memory reconciliation over every shard's roots once, then batch by batch each
   shard's checks and the batch's opening, and last each batch's setup claim against the key's setup
   ([proof.md](spec/proof.md) §6).
6. **Recursion.** A **node** is a guest whose execution verifies proofs: a block's opening
   batches and lower nodes' proofs, each at a layer below its own. Its code only calls `RX_RUN`,
   and the verification is RX programs that a verifier compiler writes from one description of the
   verifier ([recursion.md](spec/recursion.md)). A node that verifies one batch lists a
   **segment**: the batch's range, the statement's global sponge and the cursor of per-family
   counts at its two ends, the key root, the products of its shards' roots, the strings' digests it
   took and the challenges it ran under ([proof.md](spec/proof.md) §10.2). A **closing** holds a
   block's merged segments to its statement's header — both ends of the statement walk, the key,
   the strings' digests, the memory reconciliation — and makes them the block's claim (§10.3). A
   leaf verifies one batch of at most `K` shards and passes its segment up open, closing no block;
   a join verifies at most `F` node proofs and closes the blocks they complete; and each opening
   merges its setup claim into its node's. The claims chain goes up the tree in block order, each
   journal holding its piece by its two ends and a count; each block's claim is stored once and
   listed only in the final proof. The top node's proof, every segment closed, is the **final
   proof**; `verify_final` checks it, the claims chain, and the one setup claim every opening below
   it merged into (§10.4). The leaves run first, then the joins of a tree fixed by the block's
   batch count and `F` ([orchestration.md](spec/orchestration.md) §3.1).
7. **The Ethereum proof.** The **wrap step** is one more join, of one child, the top node, at layer
   256, its transcript Poseidon2 over BN254's scalar field and its opening Akita-G, a profile of
   Akita for a pairing circuit ([recursion.md](spec/recursion.md) §4.8, [pcs.md](spec/pcs.md)
   §9). Its record holds the admitted list's digest, the top claim's identity, the public input
   and the journal. Its proof's verification, recorded as ops over BN254's scalar field by
   `recursion::ops`, is the **op list**, the same for every batch
   ([recursion.md](spec/recursion.md) §6.7); the Go module in `wrap/` turns it into a Groth16
   circuit on BN254 with gnark, and makes the circuit's keys and proofs. The circuit's one public
   input is `d`, the **statement digest**: SHA-256 of a domain tag, the admitted list's digest,
   the identity, the input's length, the input and the journal, its top three bits cleared. Its
   range checks and `d`'s SHA-256 are checked by lookups, whose challenges come from one
   commitment, D. Its proof, 384 bytes, is what an app's verifier contract checks, against the `d`
   it recomputes from its call's data ([proof.md](spec/proof.md) §10.5). A Prover Host makes it
   through `host::eth::prove`, which runs the Go prover, `wrap wait`, beside the wrap step
   ([tools.md](tools.md) §11).

The prover executes the guest twice: once to fix the statement and its challenges, and once to
prove each shard as it fills, opening each batch as soon as its last shard is proved, its batches
runs of `K` shards in statement order, which is execution order ([proof.md](spec/proof.md) §5.1).
Its working memory is bounded by the shards in flight and `K`, not by the execution; beside that, it
holds at most two batches' proved shards' committed columns until their batch is opened, and one
opening at a time ([streaming.md](spec/streaming.md) §1, §2).

Before proving, `host::check` runs the same execution under a cycle cap, builds every shard's
witness through the prover's own fills, and holds it natively to everything the proof would
establish: every row to its circuit, every channel, the public windows and the memory multiset,
committing nothing. A candidate batch whose proof would fail is refused before any proving starts
([streaming.md](spec/streaming.md) §7).

## 3. How soundness composes

Each shard's GKR pass ties its circuit's outputs to its base columns' claimed values, and the
opening of its batch ties those to the committed columns. On top of that, these arguments span the
execution:

| claim | carried by | |
| --- | --- | --- |
| every row obeys its instruction | the family circuit's enforcing gates, zero on every row | the family pages, [circuits.md](spec/circuits.md) |
| a row's instruction is the program's at its pc | a lookup of the row's pc and fields in the family's decoded table, which the identity commits | [lookup.md](spec/lookup.md) §10 |
| every read returns the last write | one multiset over all shards: an access reads a tuple `(space, address, timestamp, value)` and writes one with a later timestamp; the verifier multiplies every shard's read and write roots against boundary factors for the registers and the pc | [memory.md](spec/memory.md) |
| the rows are one path from the entry pc to the exit, in program order | the pc is a cell of that multiset: a row reads its pc and writes the next one exactly four timestamps later, so shard order, cycle uniqueness and continuity need no other argument | [memory.md](spec/memory.md) §5, §9 |
| a value is in range, a sign, a byte-wise AND | LogUp channels over range tables and the generic table | [lookup.md](spec/lookup.md) |
| the public input and the journal are the claimed bytes | the two public windows' initial and final columns, held to the bytes' multilinear extensions | [public-values.md](spec/public-values.md) §5 |

Challenges come from a Poseidon2 duplex transcript over A64-C5, each an element of its quadratic
extension ([transcript.md](spec/transcript.md)). The
global transcript absorbs the whole statement, every shard's memory commitment among it, before the
memory challenges exist; each shard's transcript is seeded from its final state and absorbs the
shard's witness commitment before its lookup challenges, and each opening batch's is seeded from it
too and absorbs its shards' digests before the opening's first challenge ([proof.md](spec/proof.md)
§2, §4, §5.2).

A final proof composes the same arguments over a tree: each node's execution verifies its children,
so its claims rest on theirs under the composition assumption (§4), and its error is every proof's
in the tree summed ([proof.md](spec/proof.md) §11).

## 4. What it assumes

- **Cryptography.** Poseidon2 as a random oracle for Fiat–Shamir, in the classical model: no proof
  covers a quantum prover ([transcript.md](spec/transcript.md) §5.3). Module-SIS at 128 bits of
  quantum Core-SVP security for Akita's binding ([pcs.md](spec/pcs.md) §6). The 128 bits are that
  lattice estimate's and the sponge's, not the soundness error, which is the arguments' own, the
  memory argument's and LogUp's the largest: below `2^−89.5` a statement at its row cap, and a
  tree's the sum over its proofs ([proof.md](spec/proof.md) §11). The Ethereum proof (§2, step
  7) adds Groth16's assumptions over BN254's pairing, BSB22's knowledge assumption for its
  commitment D, and SHA-256 as a random oracle for its challenges ([proof.md](spec/proof.md)
  §10.5). The pairing's assumptions are not post-quantum: the pathway that ends at the final
  proof is, and the Ethereum pathway adds Groth16 to it ([recursion.md](spec/recursion.md)).
- **Recursive composition.** A node's proof shows that its execution ran the verifier and accepted
  its advice. That the blocks below are true needs, at every layer, that whoever made the proof knew
  accepting proofs of its children, and that those are sound although their Fiat–Shamir hash is
  Poseidon2 computed in the node's execution, where the random-oracle argument has an oracle no
  execution computes. The system assumes both: each proof stays an argument of knowledge, with
  [proof.md](spec/proof.md) §11's error, when its oracle is Poseidon2 itself. No random-oracle proof
  covers this. It is the heuristic deployed recursive arguments make: composition with extractors
  is proved to constant depth (Bitansky, Canetti, Chiesa, Tromer, STOC 2013), and Fractal (Chiesa,
  Ojha, Spooner, ePrint 2019/1076) recurses random-oracle arguments by instantiating the oracle with
  a hash, as here. It rests on Poseidon2 behaving as a random oracle even to a prover that evaluates
  it inside the proved execution: for any hash, Fiat–Shamir admits false proofs of a circuit that
  computes its own verifier's challenges, which the layer rule keeps a node from doing
  ([transcript.md](spec/transcript.md) §5.3). Extraction recurses from the top, its cost multiplied
  at each layer, so the argument weakens with depth: `1 + max(1, ⌈log_F M⌉)` layers for `M` leaves
  at the join's fan-in `F` ([orchestration.md](spec/orchestration.md) §3.1), up to 255 by the
  format. If it fails, a final proof shows only that its top node accepted its advice, and a block
  claim can be false with every check passing; a block checked by `verify_block` does not rest on
  it.
- **What a verifier must obtain itself.** The program identity, and for a final proof the admitted
  list. A key loads under whatever identity its own contents give, so a key for another program is
  refused only by comparing identities: `verify_final` holds the top key's identity to the admitted
  list and the list to the top node's public input, the `verifier` CLI taking the list as a file
  of its own, and `host::verify` compares nothing ([proof.md](spec/proof.md) §1, §10.4).
- **Trusted code.** Soundness is the verifier's alone: `constants`, `field`, `transcript`, `poly`,
  `sumcheck`, `gkr-verify`, `pcs-verify`, `verifier-core`, `verifier`, and `constraints` — the circuits are part of
  the statement, and a missing gate is a soundness bug. Computing an identity from an ELF trusts
  `loader`, `isa`, `program` and `pcs`. Admitting a node program trusts `recursion`, which compiles
  it, as well: [recursion.md](spec/recursion.md) §6.6 holds its programs to `verifier-core`.
  Accepting an Ethereum proof also trusts `recursion::ops`, which writes the op list; the Go module
  in `wrap/`, which turns the list into the circuit, and gnark under it; the setup that made the
  circuit's key, since whoever knows the secret values a setup draws, its toxic waste, can forge
  proofs: every release's key so far, the Beta key among them, comes from a one-machine setup Apogee
  ran, so accepting a proof under it trusts Apogee ([tools.md](tools.md) §11, steps 3 and 4); and
  the Suite's `ApogeeVerifier`, which checks the proof on Ethereum.
  `prover`, `emulator`, `trace` and `host` are untrusted: the prover validates nothing, and a
  wrong input costs an honest prover a proof that fails.
- **Integrity, not privacy.** A proof establishes execution integrity: that the program ran as its
  statement says. It gives no witness privacy. No proof is zero-knowledge: GKR is not blinded,
  Akita's commitments do not hide, and a proof carries evaluations of the trace's columns and, in
  its openings, combinations of their digits, so it can leak the advice and the execution.
  Recursion hides nothing either: a node's proof is not zero-knowledge, over a trace that holds the
  proofs it verified. A secret has no place in a guest's input, advice or execution. Nothing is
  constant-time ([primitives.md](spec/primitives.md)).

## 5. Limits

| | |
| --- | --- |
| not zero-knowledge | integrity only, no witness privacy: no blinding in GKR, and Akita's commitments do not hide (§4) |
| advice is unbound | a guest checks it against something a proof binds ([public-values.md](spec/public-values.md) §6) |
| public values | at most 16,380 bytes each of input and journal ([public-values.md](spec/public-values.md) §9) |
| `sc` always succeeds | the one deviation from RV64IMAC's semantics; there is no reservation state ([memory-ops.md](spec/memory-ops.md) §6) |
| traps are not provable | a misaligned access, an access outside mapped memory, `ebreak` or a pc with no instruction ends an execution with no proof ([execution-trace.md](spec/execution-trace.md) §10) |
| code is static | the instruction stream is the image decoded at load; one undecodable word in an executable segment refuses the program ([program.md](spec/program.md)) |
| code size | `.text` within a decoded table's reach of its load address, 7.94 MiB at `2^22`, and the image within `bytecode_size_words`, 4 MiB by default ([program.md](spec/program.md) §5, §7) |
| execution length | timestamps are 38 bits: `2^36 − 1` cycles ([execution-trace.md](spec/execution-trace.md) §1); a caller's cap stops a run sooner, `CycleLimit` ([execution-trace.md](spec/execution-trace.md) §10) |
| statement size | at most `2^32` rows, each shard counted at its family's height: a verifier refuses more and the prover will not prove it, so every accepted statement keeps its memory argument below `2^−89.5` ([proof.md](spec/proof.md) §1.1) |
| prover memory | the shards in flight, at most two batches of `K` proved shards' held parts, each held until its batch is opened and handed over, and one opening ([streaming.md](spec/streaming.md) §2) |

## 6. How the code is checked

No component is checked against a second implementation of the whole system; each layer has its
own independent oracle.

| layer | checked against |
| --- | --- |
| the field and its extension | Rust's own `u128` arithmetic |
| multilinear polynomials | `ark-poly` over arkworks' own A64-C5 field and its extension: known-answer vectors it generates, and live |
| Poseidon2 and the transcript | the generator's own Poseidon2 in Sage ([tools.md](tools.md) §8); spongefish's duplex, transcribed |
| the decoder | every 32-bit word of the instruction space against counts from the ISA; `llvm-objdump` over the guests, built from source |
| circuits as data | `checker`: the circuit laws, the lookup rules and the padding contract re-implemented without `constraints`' code, sharing only the gate kernel ([circuits.md](spec/circuits.md) §3) |
| each family's gates | row suites that build rows with Rust's own integer arithmetic and evaluate them through the checker; the arithmetic cores exhaustively at reduced word widths; **tamper twins**, a forged witness proved as an honest prover would and refused in the expected class |
| the memory and lookup arguments | native evaluators in `checker` over executed traces |
| the executor | its own trace's self-check and the arguments above; there is no second executor |
| an execution's witness, before it is proved | `host::check`: every row through `checker::evaluate_rows`, the flat relations rather than the layered gates the prover evaluates, every channel, the windows and the multiset ([streaming.md](spec/streaming.md) §7) |
| the node programs | `verify_block`, natively, on honest blocks and the tamper twins; their RX form against the native back end, value for value; each `SHARD`'s final check against `gkr_verify::summand` ([recursion.md](spec/recursion.md) §6.6) |

The suites that prove real shards need up to 22 GB and run outside CI;
`.github/workflows/ci.yml` lists them.

## 7. Cost

[circuits.md](spec/circuits.md) §1 gives every circuit's width and proof size, which a shard's cost
follows, and [streaming.md](spec/streaming.md) §2, §5 what bounds the prover's memory.
