# Akita

The polynomial commitment scheme: each of a shard's column groups committed once, and one opening
of every claim of an **opening batch** of shards, each shard's at its GKR pass's point
([proof.md](proof.md) §3, §5). It is Akita, the lattice scheme of Dao, Bodaghi, Khajehpour, Vitto,
Badakhshan, Georghiades, Liu, Zhang and Thaler (ePrint 2026/1983), over A64-C5 with evaluations in
`F_{p^2}`, binding under Module-SIS at 128 bits of quantum Core-SVP security. Section, equation,
figure and table numbers here are the paper's, in its revision of 2026-11.

`crates/pcs-verify` (`#![no_std]`) is the verifier half and every definition both halves read;
`crates/pcs` (`std`, rayon) is the prover half and re-exports it.

The scheme is the paper's analyzed family F1–F3 (Def. 9.2), its root one fold over a batch of
groups (Fig. 7), with four of its tail optimizations: ℓ2 response certificates at the
evaluation-trace levels, compression of commitment and opening payloads to 16 field elements while
it pays, a Rice-coded terminal response, and last-block digests at the terminal. It departs from
the analysis twice, each argued where it is used: one response folds the commitments of a shard's
column groups, formed apart under one geometry (§7); and the opening matrix is applied in
slices, as the outer matrix is (§4, §6). Not built: setup offloading, chunked folds and the
planner's search over schedules. No transcript site grinds a proof of work.

## 1. The ring

`R_d = F_q[X]/(X^d + 1)`, `q = p = 2^64 − 59`, `d` a power of two; an element is its `d`
coefficients, lowest first (`pcs_verify::ring`). `q ≡ 5 (mod 8)`, so `X^d + 1` is the product of
two irreducibles and every nonzero element of ℓ∞ norm below `√q/√2 ≈ 2^31.5` is a unit (§3.1):
every difference of two folding challenges is one.

- **Digits.** A full-field value is `⌈64/b⌉` balanced base-`2^b` digits of its centered lift
  (`full_digits`, `lift`, `digits`).
- **`E` in the ring.** `F_{p^2} = F_p[x]/(x² − 2)` ([primitives.md](primitives.md) §1) embeds as
  `x ↦ e₁ = X^{d/4} − X^{3d/4}`, `e₁² = 2` (`embed_mul`, `embed_eval`).
- **Trace packing** (§3.7): `d` base values pack into one ring element whose product with a
  partial's packing has the `E`-evaluation as its trace (`trace_pack`, `trace_weights`).

## 2. Streams

Every random value is a **stream**: Poseidon2-A64-C5 ([transcript.md](transcript.md) §1) in
counter mode, block `j` of the stream keyed `key ∈ F_p^4` in domain `δ` the rate of one permutation
of `[key, j, δ, 0, …]` (`sample::Stream`).

- **The setup** is the domain-1 stream keyed by `"apogee-vm/akita/v1"`, seven bytes to a lane;
  coefficient `i` is lane `i mod RATE` of block `⌊i/RATE⌋`. Every matrix is a prefix of it (§4.3):
  entry `(i, j)` of `M ∈ R_d^{n×m}` is the `d` coefficients from `(i·m + j)·d`
  (`relation::view`). Every view of every schedule lies in its first `SETUP_LEN = 2^22`
  coefficients (§5), a schedule's longest being `setup_need`, so a key carries exactly that
  prefix, whatever its families and however a block's shards are batched ([proof.md](proof.md)
  §7.1).
- **Folding challenges** (§3.2, §10.1): a fold draws one a block, at the root one a block of the
  batch in the batch's order (§7). Coordinate `i` is one member of the fold's family, drawn from the
  domain-2 stream keyed `[root.c0, root.c1, nonce, i]`, `root` the fold's transcript challenge and
  `nonce` the prover's (§7). A member has `ones` coefficients `±1` and `twos` `±2` on a uniform
  support, each sign uniform: `FAMILY_128` (in `R_128`, 31 ones, `log₂|C| = 129.6`) at the packing
  levels, `FAMILY_64` (in `R_64`, 31 ones and 10 twos, `128.1`) at every trace level and the
  terminal.

## 3. Commitments

A commitment's source is base-field entries — at the root one of a shard's column groups, `M`, `W`
or `S` ([proof.md](proof.md) §3), a fold's successor witness after it — cut into **blocks** of `m`
elements of `R_{d_A}`, at the root within one column. It is two-tier (§4.5):

```text
s_λ = G⁻¹(f_λ)                      block λ's source digits; a witness is its own
t_λ = A·s_λ ∈ R_{d_A}^{n_A}         the inner image
u_σ = B·t̂_σ ∈ R_64^{n_B}           per outer slice σ of at most 32 blocks, t̂ the images' base-b⋆ digits
payload_σ = F₂·bits(F₁·bits(u_σ))   compressed, in R_16: 16 lanes; uncompressed u_σ, n_B·64
```

`bits` is a coefficient's 64 negative-binary digits in `{−1, 0}`, and `F₁`, `F₂` are Table 6's
rank-one maps over `R_32` and `R_16`. A `Commitment` is the payloads, one per slice, in order
(`pcs::commit`); an `Opener` keeps the inner images and each slice's image, quotient and chain. A
root commitment is formed under its shard's **root level** (§5), a function of the shard's shape
alone, before the batch that opens it is known (§4.6); its shape, the slice count and payload
length, is that level's (`Shape::commitment_shape`).

## 4. A fold's relation

A fold reduces the claims on its input — at the root every claim of the batch's groups (§7), after
it the one claim on the previous successor — to one claim on a **successor witness** of small digits
(`relation::Layout`), in segments, each from a 64-entry chunk:

```text
z        per group, its response z_g = Σ_{λ ∈ g} c_λ·s_λ in base-b⋆ digits; groups in order
e        every block's partial evaluation's digits, blocks in order: the vector ê
t        every block's inner image's digits, blocks in order
q_fold   per group, its fold row's quotient digits
q_inner  per group, its n_A inner rows'
q_outer  per outer slice, its n_B outer rows'
q_open   per opening slice, its n_D opening rows'
c1 q1    with compression, per chain: the image's binary digits, the first map's quotient
c2 q2    the first image's binary digits, the second map's quotient; chains are the outer
         slices', then the opening slices', each segment in that order
```

**Opening slices.** One opening matrix `D` binds every group's partials, applied in slices as `B`
is: `ê` is cut into runs of at most 256 blocks, in block order whatever their groups; run `σ` has
its own image `v_σ = D·ê_σ ∈ R_64^{n_D}` — one view of one run's width, the last run zero-padded —
and its own payload, compressed as an outer slice's is at a compressed level. A fold of `B` blocks
has `⌈B/256⌉` opening slices.

Each ring row — per group its fold row and its `n_A` inner rows, groups in order; per outer slice
its `n_B` outer rows; per opening slice its `n_D` opening rows; with compression a first-map row per
chain, then a second-map row per chain — is checked at one random `α` by **quotient lifting**
((143)–(147)): the unreduced product's high half is witnessed in digits, so the row holds over the
integers modulo `X^d + 1`. Last is the scalar row ((84), (98)): every claim's partials contracted at
its group's point, under the claims' weights, against their weighted values. `relation::relation`
gives every row's terms as `(row, chunk, pattern, weight)`, a 64-entry chunk of the witness weighed
by a scalar times one of a few fixed patterns, a group's own point fixing its own; the prover
expands them into the fused sumcheck's dense weights, the verifier contracts them against
`eq(r₂, ·)`. It forms that value run by run (`contract::contract`), never chunk by chunk: a row's
terms on consecutive chunks are one scalar times a fixed vector, and a chunk's `eq` is the table of
its index's low six bits times that of the rest, so a vector's sums against the first are formed
once for each offset its runs start at, and a run then costs a product a 64 chunks. The chunk by
chunk contraction (`verify::Contraction`) is its reference.

A fold sends, in transcript order (Fig. 7, Fig. 9):

1. at a trace level, the tensor reduction of the incoming `E` claim (§3.7, §5.2): the column
   partials `S₀, S₁`, then a degree-2 sumcheck;
2. the opening payloads, one per opening slice, in order;
3. at a packing level the batching weights, `ζ^a` over its claims (97), drawn only for more than one
   claim; the nonce; then the fold challenges;
4. the successor's payloads — at the final fold, the terminal's inner images but the last, and the
   last's digest;
5. `α`, `τ₀`, `τ₁`, then the **range** proof: every witness digit in `b⋆`'s balanced interval, by a
   product tree over `s(s + 1)` (§6.1); on the Euclidean route the response's squared norm, at most
   `S_max` (114), joins the last stage with `z̃_int(r_virt)` (122);
6. the **fused sumcheck** (156), `Σ_x m̃(x)·w̃(x) + κ̃(x)·w̃(x)(w̃(x) + 1)` over the witness, `m`
   the rows' weights at `τ₁` and `κ` the restricted-eq binariness term on the binary segments
   (Remark 6.2); its `w̃(r₂)` is the next fold's claim.

## 5. Schedules

A shard's **shape** (`params::Shape`) is its columns' variable count, at least 12, and the column
count of each of its nonempty column groups, in layout order. Its **root level** (`Shape::root`) is
what every commitment of the shard is formed under (§3): packing at `d_A = 2048` with `FAMILY_128`,
source digits base `2^16`, four a value, `b⋆ = 2^3`, compressed, its block length chosen as below
against the successor of the shape's own batch, the one shard alone under `Grouping::Shard` (§7).
Every root level has the same `b⋆`, so one range alphabet certifies every group of a batch, and
every root commitment is sized for it (§4.6).

A **schedule**, `Schedule::new(shapes, grouping)`, is a deterministic integer-only function of a
batch's shapes, in order, and its grouping — the canonical `Plan` of the batch's declared shape
(§10.3, Thm. 10.36 (ii)), which the batch's transcript binds before its first challenge (§7) — so
the prover and the verifier derive the same one:

- **level 0**, the root: each group (§7) under its shard's root level, folding its own blocks;
  one `D` over the batch's opening slices, `n_D` at one slice's width;
- **level 1**: packing at `d_A = 256` with `FAMILY_128`, `b⋆ ∈ {2^3, 2^4}`;
- **every later level**: evaluation trace at `d_A = 64` with `FAMILY_64`, `b⋆ ∈ {2^4, 2^5, 2^6}`,
  on the Euclidean route, `S_max = ⌈1.1·Σc²·len·src²⌉`;
- a level is compressed while its predecessor was and its input is above `2^19` entries, so
  compression runs from the root and stops at most once;
- another fold is taken while its bytes, counting one opening payload a slice, and the next
  terminal's are fewer than this terminal's;
- **the terminal** (§8.2): evaluation trace at `d_A = 64`, the response revealed.

Everything after the root is a function of the root's successor length alone. A candidate is
admitted only if its every view — `A`, an outer slice's `B`, an opening slice's `D`, the compression
maps — lies in the first `SETUP_LEN` coefficients. A root level's block length, and at each later
level the block length `m` and `b⋆`, are the admitted candidates' with the shortest successor, a
tie going to the smaller `m`, then the smaller `b⋆`; the terminal's block length is the admitted
one with the fewest bytes, a tie going to the smaller. Every candidate's ranks are fixed by §6, so
the choice trades proof bytes against prover work and never security. A shape list with a rank no
table row covers is refused (§7).

## 6. Module-SIS ranks

Every rank — `n_A`, `n_B`, `n_D`, the terminal's — is the least whose instance at its ring
dimension, collision bound and width sits at or above 128 bits of quantum Core-SVP (ADPS16,
`0.265·β`) under the LGSA basis shape: coefficient-ℓ∞ for the packing levels' `A`,
`η = 4·‖c‖₁·(b⋆^{δ_f} − 1)`, and every digit map, `η = b⋆ − 1`; Euclidean for the trace levels'
and the terminal's `A`, `η² = 64·‖c‖₁²·S_max` (Cor. 10.24). A root group's `n_A` and `n_B` are its
root level's, fixed when its commitments were formed.

`n_B` and `n_D` are at one slice's width. A slice and its payload are one instance of Lemma 4.3,
its map the one view: two openings with the same payloads either agree on every slice's digits or
give a collision for the view, or for a compression map, at one slice's width. The paper applies
the lemma to a sliced `B` and an unsliced `D`; here `D` is sliced as `B` is, each opening slice its
own chain. The ranks are `pcs-verify/src/table.rs`, generated offline by an estimator of that
model, which reproduces the reference implementation's 169-bit table and Table 6's 147.34 and
153.17 bits: per instance, the widest at the floor for each rank, up to `2^26` columns.

## 7. The opening batch

`pcs::open(t, setup, shards)` proves, and `pcs_verify::verify(t, setup, shards, proof)` checks,
that every shard of a batch takes its values at its point, in the caller's live transcript `t`,
which has absorbed, before the batch's first message here, everything that fixes the batch: every
shard's commitments, point and claims, and so its shape ([proof.md](proof.md) §5.2). A **shard** is
its nonempty column groups' commitments in layout order, each with its column count; its point,
whose length is every column's variable count, at least 12; and one value per column, group-major.
A batch is one or more shards, in order, under `params::GROUPING`; `open_grouped` and
`verify_grouped` are the same two under a grouping given.

### 7.1 Groups

An **opening group** is commitments formed under one root level, opened at one point and folded by
one response ((99)). A grouping, a constant of the batch's shape, says which:

- `Grouping::Shard`, **one group a shard**: its column groups' slice lists in order, one response.
  It is `GROUPING`, the protocol's, and how v2.0.0 opened a shard. The commitments are formed
  apart — the key's at setup, the statement's as the shard fills, the proof's after it — under one
  root level, and to the fold they are one commitment: binding of a sliced commitment is per slice
  (Lemma 4.3), which nothing ties to when a slice was formed, and extraction (Thm. 10.21) forks one
  block's challenge without asking which commitment holds the block.
- `Grouping::Commitment`, **one group a column group**, the paper's wording: a response each, under
  its shard's root level and so with its shard's digit count.

A batch's groups follow its shards, a shard's in layout order. Its **blocks** are numbered group by
group, a group's commitments in order, a commitment's columns in order, a column's blocks in order,
and its outer slices with them; its **claims** group by group, a group's columns in order, from 0.
Both numberings are the same under either grouping: the two differ only in the responses and the
fold and inner rows that read them. A commitment in two shards — a family's `S` — is in two groups,
at two points, as the paper's §5.1 allows.

### 7.2 The proof

Every fold of the schedule runs (§4), then the terminal (§8.2). The root is the batched fold of
Fig. 7:

- each group's partials are formed at its own point under its own root level, and every group's are
  bound by the opening payloads before any challenge;
- with more than one claim `ζ_batch` is drawn, claim `a` weighs `ζ_batch^a` (97), and the scalar
  row's target is `Σ_a ζ_batch^a·v_a` (98);
- one nonce draws every block's challenge, and each group's response `z_g` (99) folds its own
  blocks under its own geometry, in base-`b⋆` digits of its root level's count (100);
- one range argument and one relation argument run over the one successor witness (101), on which
  alone the fold chain continues to the terminal.

The terminal sends:

1. the tensor reduction;
2. every partial but the last, then the last's digest; the nonce; the challenges;
3. the response, Rice-coded with parameter `⌊log₂ σ⌋`, `σ² = S_max/N_z`.

The verifier decodes the response under a unary cap, holds `‖z‖² ≤ S_max`, recovers the last inner
image and the last partial through the last challenge's inverse, holds each to its digest, and
checks (159)–(161).

**Nonces.** A fold's or the terminal's challenges follow a nonce below `NONCES = 256`: the prover
takes the first at which every response meets its bounds — each group's within the balanced
interval of its digit count, on the Euclidean route the squared norm at most `S_max`, at the
terminal `‖z‖² ≤ S_max` — and the verifier checks the bounds itself. A root level's digit count
covers a Hoeffding bound at failure `2^−40` a group (`params::hoeffding_sq`), so for `G` groups
the honest first nonce fails with probability at most `G·2^−40`.

**Refusals.** Before it reads a message, the verifier refuses a batch of no shard; a shard whose
point has fewer than 12 variables, a column group of no column, or values not one per column; a
commitment not of its root level's shape (§3); a shape list no table plans (§5); a proof of another
fold count; and a setup shorter than the schedule's `setup_need`. Every message's length but the
Rice-coded response's is the schedule's, and is held to it before the message is read.

**Tags.** Every message is absorbed under `PCS_MESSAGE`, every challenge drawn under
`PCS_CHALLENGE`, a digest is the digest of a fresh sponge over its coefficients under `PCS_DIGEST`
([transcript.md](transcript.md) §4), and every round polynomial is sent at `0, 2, …, degree`. A
batch adds no tag: its messages are an opening's, of the same three kinds in the same place.

`proof::Proof` is the messages in order: per fold, as `proof::Fold` lists them, `tensor`, `opening`
(one payload an opening slice), `nonce`, `successor`, `digest`, `norm`, `range`, `fused`, `value`;
then the terminal's. Its wire form is [proof.md](proof.md) §9's `Opening`, one a batch.

## 8. The prover's arithmetic

`q ≡ 5 (mod 8)` has no deep roots of unity, so `A·s` is computed exactly: a CRT-NTT over two
62-bit primes `k·2^20 + 1`, whose product, about `2^124`, exceeds every such integer product, lifted
and reduced mod `q` (`pcs::ntt`). The outer and compression maps' products, over digits, are
schoolbook in `i128`, their high halves the quotients of §4. A root column's source digits are
read by its backing, a bit or a byte one digit and a word split by masks, and the inner images and
the root response skip every zero digit plane; a challenge term rotates a plane as two runs, cut
at the negacyclic wrap. At the root each group's partials, response and quotients are formed over
its own blocks, and the opening slices' images and chains each on its own. The sumcheck prover
(`pcs::sumcheck`) keeps a table in small integers until its first binding and `eq(τ, ·)` as two
half tables. A one-stage range tree's sumcheck runs its first four rounds on the digits' 2-bit
letters: rounds 0 to 2 evaluate the leaf product once per class of pair, weighted by the class's
summed `eq`, round 3 binds each octet by lookup, and only then is a table built, one entry per
sixteen digits.
