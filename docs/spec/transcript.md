# The transcript

Every challenge in the protocol is drawn from a Poseidon2 duplex sponge through a typed message
layer. This page specifies the permutations and where their parameters come from, the sponges, the
framing and every tag, and §5 and §6.3 state what the constructions claim. Implementation:
`crates/transcript`, `#![no_std]`, over `crates/field` ([primitives.md](primitives.md) §1).

**Suites.** A **transcript suite** fixes the permutation, its field and its `PROTOCOL_ID`, and the
sponge that absorbs lanes into it; the typed messages, their framing and the tags (§3, §4) are
every suite's, lane for lane. There are two, `transcript::Suite`, and a proof's **layer** fixes
which (`Suite::at`):

- **A64**, §1–§5, at layers 0 to 255: an app's block and every recursion node
  ([proof.md](proof.md) §2). Poseidon2-A64-C5 over `Fp`.
- **P2BN254**, §6, at layer 256, the wrap's, whose transcripts a pairing circuit over BN254
  evaluates. Poseidon2 over BN254's scalar field, three lanes packed into each element.

Under the layer's suite run every sponge of the proof's own stream: the global transcript G1–G9,
the three sponges of the `io_digest` G6 absorbs, each shard transcript and so its digest (S5), and
each batch transcript with the opening in it ([proof.md](proof.md) §2, §4, §5.2). In
`verifier_core`, `global_head` takes the layer and `shard_transcript` and `batch_transcript` its
suite, which `GlobalChallenges` carries from the global phase to every shard and batch; G6's
digest is `transcript::io_digest_in`. The two opening sites, the prover's `open_batch` and step 11,
open by the suite's scheme: Akita-R under A64, Akita-G under P2BN254 ([pcs.md](pcs.md) §9). A
key's own digests, its identity and circuit digests
([program.md](program.md) §8), are A64's at every layer: a key is built before any layer is
chosen, and G5 absorbs its identity's 8 lanes under either suite. RX runs only A64, so a node
evaluates the hash its children were proved under: no node verifies a layer-256 proof (the leaf's
`LeafBatch` refuses one), and the global sponge a node's records carry is an A64 sponge
([proof.md](proof.md) §10.1); a layer-256 proof's boundary states record a P2BN254 sponge (§6.2).
G1's message, `[PROTOCOL_VERSION, layer]`, names the format and the
layer; the `PROTOCOL_ID` separates the suites.

## 1. Poseidon2-A64-C5

### 1.1 The field

Every lane is an element of `Fp`, the base field of [primitives.md](primitives.md) §1, and a
challenge one of its quadratic extension `Fp2`. `3 ∤ p − 1`, so `x ↦ x^3` permutes the field, and
its 2-adicity is 2 (§5.2).

### 1.2 The permutation

| | |
| --- | --- |
| width | `t = 16`: rate 8, capacity 8 |
| S-box | `x^3` |
| rounds | `R_F = 12` full rounds, 6 before and 6 after `R_P = 42` partial rounds: 234 S-boxes |
| external layer | `M_E = circ(2·M4, M4, M4, M4)` over four 4-lane blocks, `M4 = [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]` |
| internal layer | `M_I = J + diag(μ − 1)`: `μ_i` on the diagonal, 1 everywhere else |
| constants | 234 round constants and the 16 `μ_i − 1`, `crates/transcript/src/params.rs` |

```text
E(s): s_b ← M4·s_b + Σ_j M4·s_j  for each 4-lane block b        = M_E · s
I(s): s_i ← (μ_i − 1)·s_i + Σ_j s_j                             = M_I · s

poseidon2_permute(s):
  s ← E(s)
  rows 0–5:    s_i ← (s_i + c_{r,i})^3, every lane;   s ← E(s)
  rows 6–47:   s_0 ← (s_0 + c_r)^3;                   s ← I(s)
  rows 48–53:  s_i ← (s_i + c_{r,i})^3, every lane;   s ← E(s)

poseidon2_permute([0, 1, …, 15])₀ = 0x59bb4dfebd9c36af
```

`M4` is MDS over `p`: each of its 69 minors is a nonzero integer of magnitude at most 64. Before
reduction a lane of `E` is below `80p` and one of `I` below `p² + 16p < 2^128`, so each lane is
reduced once.

**Every constant is generated; none is chosen.** They are the output of HorizenLabs'
`poseidon2_rust_params.sage`, the Poseidon2 authors' reference generator, at commit
`055bde3f4782731ba5f5ce5888a440a94327eaf3`, edited at three lines: `p`, `t = 16` and `R_F += 4`
(§5.2). [tools.md](../tools.md) §8 is the run. The generator seeds the Poseidon paper's Grain LFSR
with field 1, S-box 0, `n = 64`, `t = 16`, `R_F = 12`, `R_P = 42` and thirty ones, discards 160
bits, and samples each round constant as 64 bits, redrawn until it is below `p`. It then draws the
16 `μ_i` from the same stream until the minimal polynomial of `M_I^k` is irreducible of degree 16
for every `k ≤ 32`, which rules out subspace trails through arbitrarily many partial rounds
[GRS21], and runs its three subspace-trail checks on the result. PARI re-checks that condition
independently. `params.rs` holds the output value for value, in the generator's order, and
`tests/permutation.rs` holds the permutation to the generator's own Sage evaluation at
`[0, 1, …, 15]`, which every constant reaches.

## 2. The duplex sponge

```text
state [Fp; 16]: lanes 0–7 the rate, 8–15 the capacity

new():      rate ← 0; capacity ← PROTOCOL_ID, 7 bytes a lane little-endian, zero after it;
            a ← 0; s ← 8
absorb(x):  if a = 8: permute, a ← 0;   state[a] ← x; a ← a + 1;   s ← 8
squeeze():  if s = 8: permute, s ← 0;   a ← 0;   s ← s + 1; return state[s − 1]
```

`PROTOCOL_ID = "apogee-vm/transcript-a64-c5/v1"`, 30 bytes in lanes 8–12 (A64's; P2BN254's is §6.2's). This is Chiesa and
Orrù's duplex sponge [CO25, Construction 3.3], as spongefish implements it in `DuplexSponge`:

- Absorption overwrites the rate lanes in order, which the duplex makes as secure as adding into
  them [BDPV11]. The permutation runs lazily, when a ninth lane arrives or at the first squeeze
  after an absorb, so that squeeze reads a fresh permutation of everything absorbed.
- Squeezes read lanes 0 upward and permute again past lane 7. An absorb after a squeeze overwrites
  from lane 0.
- There is no padding. Domain separation is the capacity's starting value and an IO pattern the
  protocol fixes: every sponge here runs a script its statement determines and its verifier checks
  message by message, and §3's framing is prefix-free. Those are the conditions spongefish
  documents for [CO25]'s duplex.
- `PROTOCOL_ID` separates these sponges from every other use of the permutation, and it changes
  whenever this construction does.

`tests/transcript.rs` holds the transcript to a transcription of spongefish's `DuplexSponge` on
seeded scripts.

## 3. Typed messages

```text
append_scalars(tag, xs):  absorb(tag); absorb(|xs|); absorb(x) for x in xs
append_scalar(tag, x)  =  append_scalars(tag, [x])
append_ext(tag, xs)    =  append_scalars(tag, [x.c0, x.c1 for x in xs])
append_bytes(tag, b):     absorb(tag); absorb(|b|); absorb(c) for each 7-byte chunk c of b,
                          zero-padded to 8 bytes, read little-endian
challenge(tag):           absorb(tag); return Fp2 { c0: squeeze(), c1: squeeze() }
digest():                 return squeeze() eight times
```

Every lane is canonical: a tag is a small constant, a length is below `2^63` and a chunk below
`2^56 < p`. The length, the lane count or for bytes the byte count, delimits a message: `"abc"`
and `"abc\0"` are each one chunk, and differ. An `Fp2` message is a scalar message of its values'
coordinates, two lanes a value: the protocol fixes which messages carry which field, so the kind
need not be framed.

A **challenge** is one element of the quadratic extension `Fp2`: two independent uniform lanes
of a fresh permutation, `c0` then `c1` in the order they leave the rate. A protocol draws as many as it needs, each under its own tag absorb. A **digest** is the
whole rate of one more permutation, 8 lanes. Every digest (program identity and a circuit digest
([program.md](program.md) §8), a string's digest and `io_digest` of two of them
([proof.md](proof.md) §2), `sumcheck::witness_digest`, and the shard digest, which ends a shard's
transcript after its challenges ([proof.md](proof.md) §4, §5)) is a fresh sponge of typed messages
ended by `digest()`, never by a challenge under one of its message tags.

The framing carries no kind, so each tag names exactly one of scalars, bytes or a challenge (§4): a
tag of two kinds would make `append_bytes(T, b"")` and `append_scalars(T, [])` the same `T, 0`.

`snapshot()` captures the state and both positions, and `Transcript::restore` resumes the same
stream. Its serde form is `([Fp; 16], a: u8, s: u8)`, each lane in `Fp`'s 8 canonical bytes, so a
snapshot is a fixed 130 bytes under `postcard`; a P2BN254 snapshot has none, and serializing one
fails. Decoding refuses a lane at or above `p` and
the positions the duplex never reaches: `a > 8`, `s` outside `1..=8`, or `a > 0` with `s < 8`. A
shard transcript, and a batch transcript too, is no restored global sponge but a fresh one whose
first message carries the global state digest ([proof.md](proof.md) §4, §5.2).

Each typed operation appends `Absorb { tag, n }` (payload lanes: scalars, two per `Fp2` value, or
chunks) or
`Challenge { tag }` to `event_log()`. The log never feeds the sponge and a snapshot omits it;
`checker::tape` holds the global transcript's log to the order G1–G9 ([tools.md](../tools.md) §4).

## 4. Tags

`Tag = u64`: `constants::transcript_tags`, 37 tags numbered from 1 to 43 and named by
`transcript_tags::NAMES[tag − 1]`; 0 is not a tag, and 6, 13, 17, 24, 30, 37 and 42 are retired, never
to be reassigned.
Kinds: **S** scalars, `Fp` or `Fp2` (†† marks `Fp2`, two lanes a value), **B** bytes, **C**
challenge. Where: G1–G9, the shard transcript and the batch transcript are
[proof.md](proof.md) §2, §4, §5.2; identity [program.md](program.md) §8; GKR [gkr.md](gkr.md) §5;
the strings' digests and `io_digest` [proof.md](proof.md) §2; the opening [pcs.md](pcs.md) §7; the
circuit check [streaming.md](streaming.md) §7; a recursion node's lists, seals and merges
[recursion.md](recursion.md) §1, §3, §4.5; the key root, the cursor and the claims chain
[proof.md](proof.md) §10.1, §10.4. † marks a tag on no proof path.

| tag | | | where |
| --- | --- | --- | --- |
| 1 | `PROTOCOL_SUITE` | S | G1: `[PROTOCOL_VERSION, layer]` |
| 2 | `PUBLIC_INPUTS` | S | G6: `io_digest`'s 8 lanes; `io_digest`'s sponge: `[d_in, d_out]` |
| 3 | `SUMCHECK_ROUND` | S †† | a sumcheck round's coefficients |
| 4 | `SUMCHECK_CHALLENGE` | C | a sumcheck round's challenge |
| 5 | `WITNESS_DIGEST` | S | `sumcheck::witness_digest`'s sponge, and its result † |
| 6 | — | | retired with the standalone zerocheck: no message carries it |
| 7 | `PUBLIC_INPUT_STREAM` | B | the input's digest, `d_in`: the input |
| 8 | `PUBLIC_OUTPUT_STREAM` | B | the output's digest, `d_out`: the output |
| 9 | `PROGRAM_IDENTITY` | S | identity: `[code_version]`; G5: the identity's 8 lanes |
| 10 | `VM_CONFIG` | S | identity; G2 |
| 11 | `SHARD_COUNTS` | S | G3 |
| 12 | `GKR_OUTPUTS` | S †† | GKR: the outputs |
| 13 | — | | retired: no message carries it |
| 14 | `GKR_BATCH` | C | GKR: a transition's claim batch |
| 15 | `GKR_LAYER_CLAIMS` | S †† | GKR: a transition's claimed values |
| 16 | `GKR_CHILD` | C | GKR: a halving transition's line point |
| 17 | — | | retired with G4: the window ids are G6a's `SHARD_POSITION` messages |
| 18 | `MEMORY_BOUNDARY` | S | G7 |
| 19 | `PROGRAM_ENTRY` | S | identity: `[entry_pc]` |
| 20 | `LOOKUP_CHALLENGE` | C | shard: `g`, then `β` ([lookup.md](lookup.md) §2) |
| 21 | `MEMORY_CHALLENGE` | C | G8, five times |
| 22 | `GLOBAL_STATE_DIGEST` | C | G9 |
| 23 | `SHARD_SEED` | S | shard: `[digest.c0, digest.c1, family, index]` |
| 24 | — | | retired with the time windows: no message carries it |
| 25 | `SETUP_COMMITMENT` | S | identity: one family's setup commitment, its payloads |
| 26 | `MEMORY_COMMITMENT` | S | G6a: a statement position's memory commitment, after its `SHARD_POSITION` |
| 27 | `WITNESS_COMMITMENT` | S | shard, S2a: the shard's witness commitment |
| 28 | `PCS_MESSAGE` | S, S †† | the opening: every prover message |
| 29 | `PCS_CHALLENGE` | C | the opening: every challenge |
| 30 | — | | retired with the terminal's digests (Akita-R's R6, [pcs.md](pcs.md) §7.2): no message carries it |
| 31 | `FAMILY_CIRCUIT` | B | a circuit digest's sponge: one family's circuit, as a key carries it |
| 32 | `CIRCUIT_CHECK` | B, C | the circuit check's sponge: the identity, the input and the advice, then its challenges † |
| 33 | `OPENING_BATCH` | S | batch, O1: `[digest.c0, digest.c1, a, b]` |
| 34 | `SHARD_DIGEST` | S | batch, O2: one shard's digest (S5), 8 lanes |
| 35 | `CIRCUIT_DIGEST` | S | identity: one family's circuit digest, 8 lanes |
| 36 | `ADMITTED` | S | a node's admitted digest: `[count, the admitted identities' 128 lanes]` |
| 37 | — | | retired with the shard records' chain: no message carries it |
| 38 | `BLOCK_CLAIM` | S | the claims chain: `[h_j, identity, io]`, one a block claim ([proof.md](proof.md) §10.4) |
| 39 | `SEGMENT` | S | a node journal's segments chain: `[g_j, the segment]` |
| 40 | `NODE_SEAL` | S | a node's seals and chains: `[kind, lanes]` ([recursion.md](recursion.md) §3.2, its kinds §3.4); the key root's leaves and nodes, kind 7 `KEY`, and the cursor's seal, kind 9 `CURSOR` ([proof.md](proof.md) §10.1) |
| 41 | `CLAIM_MERGE` | S | a node's merge sponge: `[ρ_a, s_a, ρ_b, s_b]` ([recursion.md](recursion.md) §4.5) |
| 42 | — | | retired with the batch shapes: no message carries it |
| 43 | `SHARD_POSITION` | S | G6a: a statement position's `[family, window]`, before its memory commitment ([proof.md](proof.md) §2) |

## 5. Security

### 5.1 Claims

The target is 128 bits against a quantum adversary, from classical bounds of 256 bits that a
square-root speedup halves.

- **Sponge.** The capacity is 8 lanes, `8 · log2 p ≈ 512` bits. The cheapest generic attack on a
  sponge, an inner collision, takes about `2^256` permutation calls; quantumly about `2^170`
  queries, with as much quantum memory [BHT98]; recovering a state takes `2^256` Grover iterations.
- **Digests.** 512 bits: a collision takes about `2^256` calls classically and `2^170` quantumly.
- **Challenges.** One carries `2 · log2 p ≈ 128` bits. A prover hunting a draw in a bad set of
  density `ε` needs about `1/ε` permutation calls, and about `ε^(−1/2)` with Grover, so a soundness
  argument counts each draw at half its bits against a quantum prover. How many draws it takes is
  the protocol's to say.
- **Permutation.** The rounds meet every bound of the Poseidon2 analysis at the 256-bit level, with
  four more full rounds against round skipping (§5.2). No attack on full-round Poseidon or
  Poseidon2 is known.

### 5.2 The round numbers

The generator's analysis [GKRRS21, GKS23, ABM23] has six bounds: statistical attacks need
`R_F ≥ 6`; interpolation needs `R_F + R_P ≥ 1 + ⌈min(M, log2 p) · log_3 2⌉ + ⌈log_3 t⌉`; three
Gröbner-basis bounds; and [ABM23]'s binomial bound. Its cheapest solution at `t = 16` is
`(R_F, R_P) = (6, 39)`; its margin of two more full rounds and 7.5% more partial ones gives
`(8, 42)`. Interpolation binds at 45 rounds, and since it is capped at `log2 p = 64` the solution
is the same at `M = 128` and `M = 256`, and at every width from 12 to 24. At `M = 256` every other
bound holds with room.

The four extra full rounds answer "Skipping Class" [MR26]. `M_E` maps `(0, X, −X, 0)` to
`(0, M4·X, −M4·X, 0)`, so two opposite blocks can cross a full round as a change of variables
instead of a cubing, at the price of four linear conditions per round on the inputs the attacker
controls: about `t/4 = 4` full rounds when every lane is free. It breaks no recommended parameter
set, but it erodes the full-round margin enough that the Ethereum Foundation's Poseidon Initiative
moved from Poseidon2 to Poseidon1 [Kho26]. Twelve full rounds leave the generator's eight after a
four-round skip, in any mode of use, for 234 S-boxes instead of 170.

The rest of the 2025–26 cryptanalysis reaches reduced rounds only: Graeffe-transform root finding
[SV25, ZSVD25], which targets NTT-friendly fields, while A64-C5's `p − 1` has 2-adicity 2 and a
43-bit prime factor; bivariate resultants for CICO-2 [BH26]; subspace restriction [BTA26]; and
Gröbner bases over subspace trails [GKR25], which finds the original estimates off in both
directions, depending on the instance. `M_E` is Poseidon2's own, and `M_I` and every constant come
from the generator's stream (§1.2): MDS-ness and the subspace-trail checks alone admit a backdoored
matrix, so the generation itself has to be verifiable [JLS26].

### 5.3 What is not claimed

- No proof covers a quantum adversary. A sponge whose permutation the adversary may invert in
  superposition has no known quantum security bound, and the quantum algebraic cryptanalysis of
  Poseidon is open [Kho26]. The quantum figures in §5.1 are the best known generic attacks.
- [CO25]'s Fiat–Shamir theorem is in the classical ideal-permutation model.
- For any hash, Fiat–Shamir over GKR admits false proofs of statements whose circuit evaluates that
  hash [KRS25]. Excluding them is the protocol's concern, not the transcript's. Its part: G1
  absorbs the proof's layer, and a recursion node, which evaluates this hash, verifies only proofs
  of lower layers, so it never computes a challenge of its own proof's stream
  ([proof.md](proof.md) §2).

## 6. The suite P2BN254

The wrap's suite: §3's typed messages and §4's tags, the same lanes in the same order, absorbed into
a Poseidon2 sponge over `Fr`, BN254's scalar field, which a pairing circuit over BN254 computes in
its native field. Implementation: `crates/transcript/src/p2bn254.rs`, over `field::Fr`
([primitives.md](primitives.md) §1).

### 6.1 The permutation

| | |
| --- | --- |
| field | `Fr`: the integers mod `r = 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001`, BN254's group order, a 254-bit prime |
| width | `t = 3`: rate 2, capacity 1 |
| S-box | `x^5`, a permutation of `Fr` because `5 ∤ r − 1` |
| rounds | `R_F = 12` full rounds, 6 before and 6 after `R_P = 56` partial rounds: 92 S-boxes (§6.3) |
| external layer | `M_E = circ(2, 1, 1)` |
| internal layer | `M_I = [[2,1,1],[1,2,1],[1,1,3]] = J + diag(1, 1, 2)` |
| constants | 68 rows of 3 round constants, `RC3`: 92 of them nonzero, `crates/transcript/src/p2bn254.rs` |

```text
E(s): s_i ← s_i + (s_0 + s_1 + s_2)                              = M_E · s
I(s): s_2 ← 2·s_2, then s_i ← s_i + (s_0 + s_1 + s_2), the sum before the doubling   = M_I · s

poseidon2_bn254_permute(s):
  s ← E(s)
  rows 0–5:    s_i ← (s_i + c_{r,i})^5, every lane;   s ← E(s)
  rows 6–61:   s_0 ← (s_0 + c_{r,0})^5;               s ← I(s)
  rows 62–67:  s_i ← (s_i + c_{r,i})^5, every lane;   s ← E(s)

poseidon2_bn254_permute([0, 1, 2]) = [
  0x234cf3831d2740de99de095b41164de7e762c500bcb1816098c011148c6243f6,
  0x09309c309bc162ea4150c15a92541d0dc03616ab6977223c486ca73655435180,
  0x20c9c9015211a8c4b2f34a0047c899e827899d8a241119f65fc92381bc7150cd ]
```

**The reference's matrices; the generator's constants.** `d = 5`, `R_P = 56`, `M_E` and `M_I`
(`MAT_DIAG3_M_1 = [1, 1, 2]`) are those of the Poseidon2 authors' reference instance for BN254,
`POSEIDON2_BN256_PARAMS` in `plain_implementations/src/poseidon2/poseidon2_instance_bn256.rs` of
`github.com/HorizenLabs/poseidon2` at §1.2's commit `055bde3f4782731ba5f5ce5888a440a94327eaf3`.
It has 8 full rounds, so its `RC3` and its known answer, `kats()` of `poseidon2_tests_bn256`, do not
apply here. The round constants are §1.2's generator's, edited at the same three lines: `p = r`,
`t = 3` and `R_F += 4` (§6.3). The edited generator seeds the Grain LFSR with field 1, S-box 0,
`n = 254`, `t = 3`, `R_F = 12`, `R_P = 56` and thirty ones, discards 160 bits, and samples each
round constant as 254 bits, redrawn until it is below `r`; at `t = 3`, `M_I` is fixed and nothing
more is drawn. `c_{r,i}` is the `RC3[r][i]` it prints, zero at lanes 1 and 2 of the partial rows
6–61, and `p2bn254.rs` holds the 92 others value for value, in its order. A Python port of the
generator printed them, after reproducing the reference's `RC3` at 8 full rounds and §1.2's
constants value for value ([tools.md](../tools.md) §8). `tests/permutation.rs` holds the
permutation to our own answer above, the port's evaluation of the generator's `poseidon2()`, which
every constant reaches.

### 6.2 The sponge

```text
state [Fr; 3]: lanes 0–1 the rate, 2 the capacity; held: the lanes absorbed since the last Fr, 0 to 2

new():         rate ← 0; capacity ← PROTOCOL_ID, its 31 bytes read as one little-endian integer;
               a ← 0; s ← 2; nothing held
absorb(x):     x an Fp lane of §3. Hold it; at a third, x_2, with x_0 and x_1 held:
               absorb_fr(x_0 + x_1·2^64 + x_2·2^128), nothing held
absorb_fr(y):  if a = 2: permute, a ← 0;   state[a] ← y; a ← a + 1;   s ← 2
squeeze():     if one or two lanes are held: absorb_fr of them as above, a missing x_i 0, nothing held;
               if s = 2: permute, s ← 0;   a ← 0;   s ← s + 1;   y ← state[s − 1]
               return (y mod 2^127) mod p, then ⌊y / 2^127⌋ mod p
```

`PROTOCOL_ID = "apogee-vm/transcript-p2bn254/v1"`, `P2BN254_PROTOCOL_ID`: 31 bytes, so the capacity
starts below `2^248 < r`. `absorb_fr` and the squeeze are §2's duplex over `Fr` at rate 2. Each `x_i`
is a canonical `Fp` lane (§3), so a packed value is below `2^192 < r`, canonical; `y` is canonical,
below `r < 2^254`, so both halves are below `2^127` and a `u128` reduction takes each.

§3's typed layer runs over these unchanged: its lanes, framing, tags and order, and

```text
challenge(tag):  absorb(tag); (c0, c1) ← squeeze(); return Fp2 { c0, c1 }
digest():        the 8 lanes of four squeezes in order, squeeze i giving lanes 2i and 2i + 1
```

So a challenge is one `Fr`, its low half `c0`; a digest is four, and keeps A64's 8 lanes, so
`Digest`, G5, G6, O2 and every other digest message has one width under both suites.

**Packing** runs across message boundaries: a lane is held only until the third arrives or a
squeeze comes, and only a squeeze absorbs a partial `Fr`. Its zero lanes are never read as a
message: the last lane before a challenge's squeeze is that challenge's tag, which is not 0 (§4),
and the last before a digest's ends a framed message, past which a zero lane would have to be a
tag. So the packed stream decodes to §3's lane stream, and §2's conditions for [CO25] carry over.

`snapshot()` captures the three `Fr`, both positions and the held lanes, and `Transcript::restore`
resumes the same stream; a P2BN254 snapshot has no wire form (§3). A boundary state
([proof.md](proof.md) §10.1) records one as 16 lanes, each `Fr`'s four base-`p` digits, low
first, then the held lanes, zero past those, and two zeros; and its absorb position as `3a + h`,
the duplex's `a` and the `h` lanes held. No node resumes one.

### 6.3 Claims

- **Classical only.** The suite serves a pairing proof, which no quantum claim covers; §5.1's
  quantum figures are A64's.
- **Sponge and digests.** The capacity is one `Fr`, about 254 bits: an inner collision, and so a
  digest collision, takes about `2^127` permutation calls.
- **Challenges.** A uniform `y` gives no challenge value a probability above `(1 + 2^−63.2)/p^2`
  (each half takes every residue at most `⌈2^127/p⌉` or `⌈(r/2^127)/p⌉` times), so a draw costs a
  bad set of density `ε` at most `ε·(1 + 2^−63.2)`: every soundness term of the wrap's proof is
  A64's, to that factor.
- **Permutation.** The reference's rounds for 128 bits at `t = 3` [GKS23] are 8 full and 56
  partial. §5.2's answer to [MR26], four more full rounds, applies here too, since
  `M_E = circ(2, 1, 1)` fixes every state of zero sum: 12 full rounds, 92 S-boxes instead of 80.

### References

- [ABM23] T. Ashur, T. Buschman, M. Mahzoun. Algebraic cryptanalysis of HADES design strategy:
  application to POSEIDON and Poseidon2. ePrint 2023/537.
- [BDPV11] G. Bertoni, J. Daemen, M. Peeters, G. Van Assche. Duplexing the sponge: single-pass
  authenticated encryption and other applications. SAC 2011, ePrint 2011/499.
- [BH26] A. Bak, M. Hostettler. A better bivariate resultant attack on round-reduced Poseidon.
  ePrint 2026/1905.
- [BHT98] G. Brassard, P. Høyer, A. Tapp. Quantum cryptanalysis of hash and claw-free functions.
  LATIN 1998.
- [BTA26] A. S. Bhati, S. Tariq, T. Ashur. How to attack Poseidon via smart subspace restriction.
  ePrint 2026/1692.
- [CO25] A. Chiesa, M. Orrù. A Fiat–Shamir transformation from duplex sponges. TCC 2025, ePrint
  2025/536.
- [GKR25] L. Grassi, K. Koschatko, C. Rechberger. Poseidon and Neptune: Gröbner basis cryptanalysis
  exploiting subspace trails. ToSC 2025, ePrint 2025/954.
- [GKRRS21] L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, M. Schofnegger. Poseidon: a new hash
  function for zero-knowledge proof systems. USENIX Security 2021, ePrint 2019/458.
- [GKS23] L. Grassi, D. Khovratovich, M. Schofnegger. Poseidon2: a faster version of the Poseidon
  hash function. AFRICACRYPT 2023, ePrint 2023/323.
- [GRS21] L. Grassi, C. Rechberger, M. Schofnegger. Proving resistance against infinitely long
  subspace trails: how to choose the linear layer. ToSC 2021(2), ePrint 2020/500.
- [JLS26] H. Jeong, M. S. Leip, M. Son. Nothing up my matrix: kleptographic backdoors in ZK-friendly
  hash functions. ePrint 2026/1901.
- [Kho26] D. Khovratovich. Poseidon Cryptanalysis Initiative 2024–2026: state of the art. SPRING,
  10 May 2026.
- [KRS25] D. Khovratovich, R. D. Rothblum, L. Soukhanov. How to prove false statements: practical
  attacks on Fiat–Shamir. ePrint 2025/118.
- [MR26] S.-P. Merz, À. Rodríguez García. Skipping class: algebraic attacks exploiting weak matrices
  and operation modes of Poseidon2(b). ePrint 2026/306.
- [SV25] A. Sanso, G. Vitto. Attacking Poseidon via Graeffe-based root-finding over NTT-friendly
  fields. ePrint 2025/937.
- [ZSVD25] Z. Zhao, A. Sanso, G. Vitto, J. Ding. Graeffe-based attacks on Poseidon and NTT lower
  bounds. ePrint 2025/1916.
