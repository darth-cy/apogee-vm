# Akita

The polynomial commitment scheme: each of a shard's column groups committed once, and one opening
of every claim of an **opening batch** of shards, each shard's at its GKR pass's point
([proof.md](proof.md) §3, §5). It is Akita, the lattice scheme of Dao, Bodaghi, Khajehpour, Vitto,
Badakhshan, Georghiades, Liu, Zhang and Thaler (ePrint 2026/1983), over A64-C5 with evaluations in
`F_{p^2}`, binding under Module-SIS at 128 bits of quantum Core-SVP security. Section, equation,
figure and table numbers here are the paper's, in its revision of 2026-11.

`crates/pcs-verify` (`#![no_std]`) is the verifier half and every definition both halves read;
`crates/pcs` (`std`, rayon) is the prover half and re-exports it.

The scheme is **Akita-R**: the paper's analyzed family F1–F3 (Def. 9.2), its root one fold over a
batch of groups (Fig. 7), with ℓ2 response certificates at the evaluation-trace levels and
compression of commitment and opening payloads to 16 field elements while it pays, changed so that
a verifier small enough to run inside the VM checks it: the verifier reads no setup coefficient,
forms no ring product and inverts nothing. Each change is inside the paper's analysis (**in**), an
encoding the analysis does not see (**enc**), or a statement argued in the review packet (**new**;
`reports/2026-11-30-apogee-recursion-review-packet/REPORT.md`, "the packet", approved by the
owner):

| # | change | | here | argued |
| --- | --- | --- | --- | --- |
| R1 | one batched root fold over the batch's groups | in | §7 | Fig. 7, Lemma 10.22 |
| R2 | a shard's `M`, `W`, `S` commitments one group, one response | new | §7.1 | packet C1, §7; v2.0.0's opening |
| R3 | the opening matrix applied in slices | new | §4 | packet C2, §2 |
| R4 | every setup read proved by a setup sumcheck to a claim, none computed | new | §4.1 | packet C3, §3 |
| — | a proof's setup claims merged to one, returned unchecked | new | §7.3 | packet C4, §5 |
| R5 | the evaluated terminal | new | §7.2 | packet C5, §4 |
| R6 | every terminal image and partial sent, no digest | enc | §7.2 | packet §4d item 7 |
| R7 | the terminal response Rice-coded on the wire | enc | §7.2 | |
| R8 | a folding challenge the unranking of a uniform index into the whole shell | in | §2 | p. 86, Lemmas 10.1–10.2 |
| R9 | every public weight evaluated from its factors | in | §4.2 | App. A, B |
| R10 | the successor's runs aligned at powers of two; the tail planned from its class | in | §4, §5 | App. A, Remark A.5 |

Two departures of v2.0.0 stay, both covered by the packet's Lemma 2.1: a commitment's outer slices
are runs of 32 blocks from its first block, not the dyadic ranges (66), and each slice's image is
compressed on its own, not the stacked image once (§3). Not built: the paper's setup offloading
(§9.2), which R4 replaces — it would need a registry of prefix commitments and a second group at
every receiver, lose the squared-norm route there, and leave the last fold's and the terminal's
scans in the verifier (packet §3e); chunked folds; and the planner's search over schedules. No
transcript site grinds a proof of work. Every schedule is held, as it is planned, to Def. 9.2's
Fiat–Shamir budget, (219) and (172) (§5.1).

At layer 256 the opening is **Akita-G** (§9), a profile of this scheme for the wrap's pairing
circuit: it reads the setup, checks its terminal exactly, and leaves no setup claim.

## 1. The ring

`R_d = F_q[X]/(X^d + 1)`, `q = p = 2^64 − 59`, `d` a power of two; an element is its `d`
coefficients, lowest first (`pcs_verify::ring`). `q ≡ 5 (mod 8)`, so `X^d + 1` is the product of
two irreducibles and every nonzero element of ℓ∞ norm below `√q/√2 ≈ 2^31.5` is a unit (§3.1):
every difference of two folding challenges is one.

- **Digits.** A full-field value is `⌈64/b⌉` balanced base-`2^b` digits of its centered lift
  (`full_digits`, `lift`, `digits`).
- **`E` in the ring.** `F_{p^2} = F_p[x]/(x² − 2)` ([primitives.md](primitives.md) §1) embeds as
  `x ↦ e₁ = X^{d/4} − X^{3d/4}`, `e₁² = 2` (`psi`, `embed_eval`).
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
  §7.1). Its multilinear extension over 22 variables, variable `j` bit `j` of the coefficient's
  index ([primitives.md](primitives.md) §2), is `S̃`: the one polynomial every setup claim is on
  (§7.3). The verifier of an opening never reads the prefix; the check of a claim does.
- **Folding challenges** (§3.2, §10.1): a fold draws one a block, at the root one a block of the
  batch in the batch's order (§7). Coordinate `i` is one member of the fold's family, a **raw
  shell** `C_0`: `s` positions of `R_d`, `twos` of them of magnitude 2 and the rest 1, each with
  either sign — `FAMILY_128` (`R_128`, `s = 31`, no twos, `|C_0| = 2^31·C(128, 31) = 2^129.6`) at
  the packing levels, `FAMILY_64` (`R_64`, `s = 41`, 10 twos, `|C_0| = 2^41·C(64, 41)·C(41, 10) =
  2^128.1`) at every trace level and the terminal. It is the paper's own sampler (p. 86): a uniform
  index into the whole shell, unranked (R8, `sample::Shell`):

  ```text
  L0, L1, L2   lanes 0, 1, 2 of block 0 of the domain-2 stream keyed [root.c0, root.c1, nonce, i],
               root the fold's transcript challenge, nonce the prover's (§7.2); integers below p
  N            L0 + p·L1 + p²·L2, uniform below p³
  accept       N < K·|C_0|, K = ⌊p³/|C_0|⌋: 5995609810320491768 (FAMILY_128) or
               17353683722789471267 (FAMILY_64); otherwise the coordinate refuses the nonce
  index        N mod |C_0| = 2^s·rank + signs
  support      c_1 < … < c_s < d with Σ_k C(c_k, k) = rank, the combinatorial number system;
               FAMILY_64: rank = C(41, 10)·r_S + r_T with r_T < C(41, 10), the support from r_S
               and the twos e_1 < … < e_10 < 41 with Σ_j C(e_j, j) = r_T: position k has
               magnitude 2 where k − 1 is an e_j, 1 elsewhere
  member       Σ_k (−1)^{b_k}·m_k·X^{c_k}, b_k bit k − 1 of signs, m_k position k's magnitude
  ```

  Each index below `|C_0|` names one member and each member one index, and the accepted `N` are
  `K` whole multiples of `|C_0|`: an accepted coordinate is uniform on the whole shell, every sign
  pattern of every support, and the fold's error keeps the paper's denominators `|C_0|` (Lemmas
  10.1, 10.2). A coordinate refuses its nonce with probability `(p³ mod |C_0|)/p³`: `2^−62.9`
  (`FAMILY_128`) or `2^−65.3` (`FAMILY_64`), below `|C_0|/p³`, `2^−62.38` or `2^−63.91`. The
  arithmetic is exact: `N` has 192 bits and is reduced by one division by the constant `|C_0|`, the
  binomials are constants, and the unranking is greedy from `c_s` down; [rx.md](rx.md) §2.4 holds a
  node's check of the same unranking to the integers. One permutation a coordinate, where v2.0.0's
  partial Fisher–Yates shuffle took 8 or 11.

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
rank-one maps over `R_32` and `R_16`. A commitment's slices are runs of 32 blocks from its first,
the last possibly shorter, each image stacked with its own rows and compressed by its own chain:
the paper's canonical dyadic ranges and one chain over the stacked image are v2.0.0's departures,
which the packet's Lemma 2.1 covers. A `Commitment` is the payloads, one per slice, in order
(`pcs::commit`); an `Opener` keeps the inner images and each slice's image, quotient and chain. A
root commitment is formed under its shard's **root level** (§5), a function of the shard's shape
alone, before the batch that opens it is known (§4.6); its shape, the slice count and payload
length, is that level's (`Shape::commitment_shape`).

## 4. A fold's relation

A fold reduces the claims on its input — at the root every claim of the batch's groups (§7), after
it the one claim on the previous successor — to one claim on a **successor witness** of small digits
(`relation::Layout`), in segments, each from a 64-entry chunk:

```text
z        per group, its response z_g = Σ_{λ ∈ g} c_λ·s_λ in base-b⋆ digits, digit plane by digit
         plane: entry ((u·m + x)·δ_com + l)·d_A + k, plane u < δ_f, ring element x < m, source
         digit l < δ_com, coefficient k < d_A; groups in order
e        every block's partial evaluation's digits, blocks in order, the vector ê:
         ((λ·s + y)·δ̂ + u)·64 + k, s = d_op/64
t        every block's inner image's digits, blocks in order: (((λ·n_A + a)·s + y)·δ̂ + u)·64 + k,
         s = d_A/64, a < n_A its row
q_fold   per group, its fold row's quotient digits, (y·δ̂ + u)·64 + k
q_inner  per group, its n_A inner rows', a row after a row
q_outer  per outer slice, its n_B outer rows'
q_open   per opening slice, its n_D opening rows'
c1 q1    with compression, per chain: the image's binary digits, the first map's quotient
c2 q2    the first image's binary digits, the second map's quotient; chains are the outer
         slices', then the opening slices', each segment in that order
```

**Alignment** (R10). A full-field value's `δ = ⌈64/log₂ b⋆⌉` digits take `δ̂ = 2^⌈log₂ δ⌉`
places, the last `δ̂ − δ` **padding**: 22 digits in 32 places at `b⋆ = 2^3`. A **run** is the
entries a **local** row — one whose weight reads no setup coefficient (§4.1): a fold row, an inner
row's challenge side, a quotient's lifting, a chain's gadget side, the scalar row, the norm binding
— weighs by one scalar times one fixed vector: a block's in `e` or `t` for one row, a digit plane of
a response, a row's quotient, a chain row's digits. Every axis inside a run is a power of two (`m`,
`δ_com`, `d_A`, `s`, `δ̂`, 64), and the axes that are not — a response's `δ_f` planes, `n_A`, the
blocks, the rows, the slices, the groups — lie outside every run. Every run starts at a multiple of
its length: a segment starts at a multiple of its longest run, and a group's response at a multiple
of its plane, `m·δ_com·d_A`, after the group before it. The witness is `2^μ` entries,
`μ = ⌈log₂ len⌉`, `len` the layout's end. A run's vector is zero on its padding, which, like every
entry past the layout's end, is range-checked as every digit is and read by no row: each row binds
exactly the digits its commitment or claim names, and the honest prover writes zeros there.
Setup-weighted rows — `B` on `t`, `D` on `e`, `A` on `z`, `F₁` and `F₂` on the chains — read
windows a commitment's slicing places, which R10 does not align (§4.2).

**Opening slices** (R3). One opening matrix `D` binds every group's partials, applied in slices of
the width `B` has: `ê` is cut into runs of at most 256 blocks, in block order whatever their groups,
a partition that covers it and whose count, `⌈B/256⌉` for a fold of `B` blocks, the batch's shape
fixes; run `σ` has its own rows and image `v_σ = D·ê_σ ∈ R_64^{n_D}` — one view of one run's width,
the last run zero-padded — and its own payload and chain, compressed as an outer slice's is at a
compressed level. Images are never added: a sum of two slices' images binds only their sum (packet
§2d). At the root a 256-block `D` slice and a 32-block `B` slice are one view, `(2, 22,528, 64)`.

Each ring row — per group its fold row and its `n_A` inner rows, groups in order; per outer slice
its `n_B` outer rows; per opening slice its `n_D` opening rows; with compression a first-map row per
chain, then a second-map row per chain — is checked at one random `α` by **quotient lifting**
((143)–(147)): the unreduced product's high half is witnessed in digits, so the row holds over the
integers modulo `X^d + 1`. Last is the scalar row ((84), (98)): every claim's partials contracted at
its group's point, under the claims' weights, against their weighted values. `relation::relation`
gives every row's terms as `(row, chunk, pattern, weight)`, a 64-entry chunk of the witness weighed
by a scalar times one of a few fixed patterns, a group's own point fixing its own; the prover
expands them into the fused sumcheck's dense weights. `relation::terms` gives the same terms, each
tagged local or the setup's, a setup term's weight as its view entry and the scalar that entry
multiplies, and reads no setup (§4.1). The verifier needs their contraction against
`eq(r₂, ·)` at the fused sumcheck's end, `m_{τ₁}(r₂)`; it takes the setup's part from the prover
and proves it (§4.1) and evaluates the rest, and the setup's weight, from their factors (§4.2).
The chunk by chunk contraction (`verify::Contraction`) is the reference of both, and stage A's run
by run contraction (`contract::contract`) the reference of §4.2's.

A fold sends, in transcript order (Fig. 7, Fig. 9):

1. at a trace level, the tensor reduction of the incoming `E` claim (§3.7, §5.2): the column
   partials `S₀, S₁`, then a degree-2 sumcheck;
2. the opening payloads, one per opening slice, in order;
3. at a packing level the batching weights, `ζ^a` over its claims (97), drawn only for more than one
   claim; the nonce; then the fold challenges;
4. the successor's payloads — at the final fold, every one of the terminal's inner images (R6);
5. `α`, `τ₀`, `τ₁`, then the **range** proof: every witness digit in `b⋆`'s balanced interval, by a
   product tree over `s(s + 1)` (§6.1); on the Euclidean route the response's squared norm, at most
   `S_max` (114), joins the last stage with `z̃_int(r_virt)` (122); after it `η_norm` on the
   Euclidean route, `ζ_bin` with compression, and `γ`;
6. the **fused sumcheck** (156), `Σ_x m̃(x)·w̃(x) + κ̃(x)·w̃(x)(w̃(x) + 1)` over the witness, `m`
   the rows' weights at `τ₁` and `κ` the restricted-eq binariness term on the binary segments
   (Remark 6.2); then `w̃(r₂)`, absorbed after its rounds, the next fold's claim;
7. `σ_S`, the setup's part of `m_{τ₁}(r₂)`, and its **setup sumcheck** (§4.1).

The verifier holds the fused sumcheck's last value to `v·(m_local(r₂) + σ_S) + κ̃(r₂)·v·(v + 1)`,
`v = w̃(r₂)` (§4.1, (162)).

### 4.1 The setup's part (R4)

At `r₂` the rows' weight splits as `m_{τ₁}(r₂) = m_local(r₂) + σ_S` (162). `σ_S` is everything the
rows read from the setup: each group's `A` view on its response, each outer slice's `B` view on its
blocks' images, each opening slice's `D` view on its partials and, with compression, the `F₁` and
`F₂` views on every chain. The paper computes `F` and `H` locally; here every setup read is proved.
`m_local` is the rest. As a sum over the first `2^22` setup coefficients:

```text
σ_S = Σ_{p<2^22} S[p]·ω(p)     ω(p) = Σ over every view I and use of p in it, at row i, column j,
                                       coefficient ℓ: the row's τ₁-weight · α^ℓ · column j's
                                       witness weight at r₂, Σ_{ℓ'} α^{ℓ'}·eq(r₂, its entry ℓ')
```

the quotient-lift weight (291): overlapping views add, one physical `B` or `D` adds the uses of
its every slice (293), and `ω` is zero past the longest view. In transcript order:

1. the prover sends `σ_S`, absorbed: the fused check above uses it;
2. the **setup sumcheck** (164): 22 rounds of degree 2 for `σ_S = Σ_{x∈{0,1}^22} S̃(x)·ω̃(x)`,
   round `j` binding variable `j`, each round's message absorbed before its challenge;
3. the prover sends `s`, absorbed;
4. the verifier holds the last round's value to `s·ω̃(ρ)`, `ρ` the rounds' challenges and `ω̃(ρ)`
   evaluated from its factors (§4.2), and records the **setup claim** `(ρ, s)`: `S̃(ρ) = s`
   (§7.3). It checks no claim.

Three conditions make the substitution sound (packet (H1)–(H3), (C3.1)): `ω` is fixed by `τ₁`,
`α`, `r₂` and the layout before `σ_S` is absorbed, and `σ_S` before the first round's challenge —
the other sumchecks here absorb only their rounds, which is sound only for a claim the verifier
computed itself; `ω̃` is exactly the weight a direct scan would apply, every view, every slice and
every compression map, in the bit order of the sumcheck and of the claim's check, so that a weight
evaluator that drops a slice is a relation that drops its rows; and every view lies in the first
`2^22` coefficients (§5). A false `σ_S` then passes its sumcheck with a true claim with probability
at most `2·22/|E|`. Without the claim's check `σ_S` is free, and the fused check binds nothing
(§7.3).

### 4.2 Evaluating the weights (R9)

The verifier never visits a chunk of the witness or a coefficient of the setup.

- **`m_local(r₂)`** (`local::local`) is a sum of run families (§4, `local::Run`): a family's runs
  share one fixed vector, each with a scalar of the axes outside it — a block's challenge `c_λ(α)`,
  a group's point, a row's `τ₁`-weight, a plane's `b⋆^u`. A run of length `2^j` at a multiple of
  `2^j` has `eq(r₂, start + w) = eq(r₂_{<j}, w)·eq(r₂_{≥j}, start/2^j)`, so the family's sum is the
  vector's sum against `eq(r₂_{<j}, ·)` — a product of per-bit factors, or for a padded digit axis a
  sum over `[0, δ)`, `popcount(δ)` aligned windows (App. A, Remark A.5) — times the scalars' sum
  against `eq(r₂_{≥j}, ·)` over the family's runs (App. B.1–B.3). A group's offset enters as a
  value. The outer and opening rows' images, recomposed from their chains' first binary digits in
  `c1`, are aligned only at a chunk — a chain's `n_B` or `n_D` rows lie inside its bit axis — so
  their runs are chunks, `64·rank` a chain. The binariness term `κ̃(r₂)` is a range sum of per-bit
  products, as at stage A.
- **`ω̃(ρ)`** is the paper's paired affine contraction (App. A.4, B.4): each view's flat index
  `(i·m_I + j)·d_I + ℓ` and its column's witness entry, read together. The views keep their
  commitments' geometry (§3) — at the root a column index has the commitment's radix, `δ` digits a
  coefficient — so the setup side's mixed radix enters as carries, or by enumerating a view's rows,
  a slice's blocks and a block's pieces with each run of `δ` digits summed at its offset; a slice's
  offset in the witness enters as a value. At the terminal `ω̃_T(ρ)` is a product over the
  `A_term` view's three axes, its middle factor the `m` values `z̃_j(α_T)` (§7.2).

Both are exact: field arithmetic over the same terms in another order, never an approximation.

## 5. Schedules

A shard's **shape** (`params::Shape`) is its columns' variable count, at least 12, and the column
count of each of its nonempty column groups, in layout order. Its **root level** (`Shape::root`) is
what every commitment of the shard is formed under (§3): packing at `d_A = 2048` with `FAMILY_128`,
source digits base `2^16`, four a value, `b⋆ = 2^3`, compressed, its block length chosen as below
against the successor of the shape's own batch, the one shard alone (§7) —
the successor as v2.0.0 laid it out: `δ` digits a value, a response's digits innermost, no
alignment (§4). So R10 moves no root level and no commitment, and every key's setup commitments are
v2.0.0's (`crates/verifier-core/tests/vectors/root-geometry.txt`). Every root level has the same
`b⋆`, so one range alphabet certifies every group of a batch, and every root commitment is sized
for it (§4.6).

A **schedule**, `Schedule::new(shapes)`, is a deterministic integer-only function of a batch's
shapes, in order — the canonical `Plan` of the batch's declared shape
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

Everything after the root is a function of the root successor's class `2^μ` alone (R10): each
later level's input is its predecessor's whole witness, padding included, so a node verifies one of
a few fixed tails. A candidate is admitted only if its every view — `A`, an outer slice's `B`, an
opening slice's `D`, the compression maps, the terminal's `A` — lies in the first `SETUP_LEN`
coefficients: every scan's weight then lies in `S̃`'s domain (§4.1), by construction on both sides.
A root level's block length, and at each later level the block length `m` and `b⋆`, are the
admitted candidates' with the shortest successor, a tie going to the smaller `m`, then the smaller
`b⋆`; the terminal's block length is the admitted one with the fewest bytes — every inner image and
partial (R6), the quotients (R5), the response in lanes (R7) — a tie going to the smaller. Every
`m` is a power of two. Every candidate's ranks are fixed by §6, so the choice trades proof bytes
against prover work and never security. A shape list with a rank no table row covers is refused
(§7).

### 5.1 The Fiat–Shamir budget

Def. 9.2 admits a schedule only with a recorded **Fiat–Shamir profile** `(λ_FS, Q_max)` its exact
error meets, (219), and an extraction tree within a fixed polynomial, (172) (p. 84). Here the
profile and the polynomial are constants of the protocol, as the families are
(`params::LAMBDA_FS`, `Q_MAX`, `TREE_DEGREE`): one for every schedule, which every transcript binds
as it binds the families, absorbing nothing. [transcript.md](transcript.md) §5 bounds the sponge, not a prover's queries, and no page
fixed a profile before this one. The owner fixed these values (2026-12-01):

- `λ_FS = 40`, `Q_max = 2^64`: the claim covers a classical prover making at most `2^64` calls to
  the permutation in the Fiat–Shamir namespace — the transcript's sponge and the challenge streams
  (§2), every nonce probe counted — but not the setup's stream, which anyone may recompute (p. 47).
  (219) then asks `ε_int ≤ 2^−40/(2^64 + 1)`, about `2^−104`, of every schedule. Any pair with
  `λ_FS + log₂(Q_max + 1)` at most a schedule's `−log₂ ε_int` would serve: 112.74 over the
  format's batches (its worst, `K` shards of 372 columns at `2^22`), 107.9 over every batch the
  tables plan.
- `T_poly(λ, N) = N^128`: the paper fixes no polynomial, any fixed one is the condition, and 128
  is twice the largest `log₂ Tree / log₂ N_exp` of any batch the tables plan, about 64.

**(219)**, `(Q_max + 1)·ε_int ≤ 2^−λ_FS`. `ε_int` is (218) over the schedule's rounds in the
verifier's order (`budget::Ledger`). At each fold (213): its blocks over its family's `|C_0|`
(212) and, over `|E|`, the root's claim batching `Λ − 1` (217), the ring reduction
`2·max(d_A, 64)` (210), the row batching `⌈log₂ rows⌉`, the range anchor `μ`, each range stage
`μ·(fan + 1)` and each frontier `m − 1` (211), `γ`, 1, `ν = 2` on the Euclidean route, `1 + μ`
with compression (the binary batching and the binary support's anchor), the relation's `3μ` and the
scan's `2·22` (§4.1); at an evaluation-trace receiver its tensor reduction, `1 + 2(μ_in − 1)`
(215), with one claim and so no `ε_grp` (216). At the terminal: its blocks over `|C_0|` (206), its
tensor reduction, `2d + ⌈log₂ n_A⌉` (§7.2), its scan, and the merge's `J + 43` (§7.3). The check
is in integers: `ε_int` in units of `2^−191`, every reciprocal rounded up, against the threshold
rounded down.

**(172)**, `Tree(sch) ≤ T_poly(λ, N_exp)`. `Tree` is (220) over the same rounds: a round needing
`k` values of a coordinate multiplies it by `k` — a sumcheck round of degree `D` by `D + 1`, a
batch of `Λ` claims by `Λ`, `α` by `ξ_ring` — a fold's challenges by `1 + B` (Cor. 3.17), and an
`eq` point of `b` coordinates, `τ₀`, `τ₁` or `τ_T`, by `2^b`, each coordinate its own round: a
zero test over `eq` is not coordinate-wise special sound. `N_exp` is the explicit length in
base-field coordinates: the setup prefix, the root's committed entries and every fold's successor,
padding included, so at least `2^µ_max`; the instance's points, values and payloads are left out,
a lower bound. The check is to 64 bits, `Tree` rounded up and `N_exp^128` down.

**The honest queries** (p. 84) need no check: `NONCES = 2^8` probes a response stage at most, each
the stage's challenge and a permutation a coordinate, under `2^20` coordinates over a batch's
stages, and the transcript's own permutations: below `2^29` a batch, far inside `Q_max`.

`Schedule::plan` refuses a schedule past either inequality with its ledger, and the verifier its
batch (§7.2); `Schedule::new` is the same without the reason. No schedule the tables plan has been
found past either: their limits bound a root successor's class, and with it a batch's blocks,
claims and folds — at most seven, `Tree` at most `2^2307.1`, and `ε_int` at most `2^−107.96`, 512
shards of 1,536 columns at `2^12`, over every batch probed. The margins
(`crates/verifier-core/tests/budget.rs`; a node's own batch, its class's whole statement,
[orchestration.md](orchestration.md) §1.1):

| schedules | folds | `ε_int` at most | (219) margin | (172) margin |
| --- | --- | --- | --- | --- |
| a node's own batch, the one class's statement (once `N22`) | 5 | `2^−114.87` | | |
| every registered family at each height of the menu, alone | 1–5 | `2^−115.03`, `POSEIDON2` at `2^22` | 11.03 | 2,045 |
| `K` shards of one family at one height | | `2^−113.05`, `POSEIDON2` at `2^22` | 9.05 | |
| the format's worst: `K` kinds of 372 columns, `2^12` to `2^22` | 6 at `2^22` | `2^−112.74`, at `2^22` | 8.74 | 2,452 |
| past the format: 512 shards of 1,536 columns at `2^12` | 7 | `2^−107.96` | 3.96 | 2,315 |

Of these the setup's opening — every scan and the merge (R4, C4) — is `45F + 88` over `|E|` for
`F` folds, `313/|E| = 2^−119.7` at five and `403/|E| = 2^−119.3` at seven, and multiplies `Tree` by
`3^{22(F+2)}·(F + 1)`, `2^246.7` and `2^316.8`.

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
own chain; unsliced, `n_D` would reach rank 3 past 5,720 root blocks (packet §2e). The ranks are
`pcs-verify/src/table.rs`, generated offline by an estimator of that model, which reproduces the
reference implementation's 169-bit table and Table 6's 147.34 and 153.17 bits: per instance, the
widest at the floor for each rank, up to `2^26` columns.

## 7. The opening batch

`pcs::open(t, setup, shards)` proves, and `pcs_verify::verify(t, shards, proof)` checks, that
every shard of a batch takes its values at its point given the **setup claim** `verify` returns
(§7.3), in the caller's live transcript `t`, which has absorbed, before the batch's first message
here, everything that fixes the batch: every shard's commitments, point and claims, and so its
shape ([proof.md](proof.md) §5.2). The verifier takes no setup: only a claim's check reads it.
A **shard** is its nonempty column groups' commitments in layout order, each with its column
count; its point, whose length is every column's variable count, at least 12; and one value per
column, group-major. A batch is one or more shards, in order.

### 7.1 Groups

An **opening group** is commitments formed under one root level, opened at one point and folded by
one response ((99)): **one group a shard**, its column groups' slice lists in order, one response,
as v2.0.0 opened a shard (R2, packet C1). The commitments are formed apart — the key's at setup, the
statement's as the shard fills, the proof's after it — under one root level, and to the fold they
are one commitment: binding of a sliced commitment is per slice (Lemma 4.3), which nothing ties to
when a slice was formed, and extraction (Thm. 10.21) forks one block's challenge without asking
which commitment holds the block, given every component's payloads before the batch's first
challenge and one `A` and one contraction a group. A group reuses its shard's root level exactly —
`δ_f` is the level's, never re-derived from the group's blocks — so every component's frozen `n_A`
covers the composite response's radius (packet (C1.1)–(C1.4)); binding, and the uniqueness of a
commitment in several groups, are per component.

A batch's groups follow its shards, a shard's in layout order. Its **blocks** are numbered group by
group, a group's commitments in order, a commitment's columns in order, a column's blocks in order,
and its outer slices with them; its **claims** group by group, a group's columns in order, from 0. A
commitment in two shards — a family's `S` — is in two groups, at two points, as the paper's §5.1
allows.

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

The **terminal** (§8.2), over `R_64` with `d = 64`, its `B_term` blocks each with inner image
`t_i = A_term·s_i`, every one sent by the final fold (R6), sends:

1. the tensor reduction, to `(θ_term, v_tensor)` at the point `(ρ_blk, ρ_pos, ρ_pack)`;
2. every partial `e_i`, `i < B_term` (R6);
3. the nonce; the challenges `c_i` (§2);
4. the response `z = Σ_i c_i·s_i`, absorbed as lanes (R7, below);
5. for each row `k < n_A` of (159) a quotient `r_k`, then for (160) a quotient `r_e`: each `d − 1`
   coefficients of `F_p`, the exact quotient of the row's unreduced product by `X^64 + 1`
   (Lemma 3.8), absorbed in that order;
6. `α_T`, then `⌈log₂ n_A⌉` challenges `τ_T`, the row weights `w_k = eq(τ_T, k)` (R5);
7. `σ_T`, the `A_term` part of (159) at `α_T` under `w`, and its setup sumcheck (§4.1), its weight
   `ω_T((k·m + j)·64 + ℓ) = w_k·α_T^ℓ·z̃_j(α_T)` on the `A_term` view of shape `(n_A, m, 64)` and
   zero elsewhere: the claim `(ρ_T, s_T)`;
8. `ζ` and the merge of the proof's claims (§7.3).

The verifier holds `‖z‖² ≤ S_max` on the integers, then (159) and (160) as polynomial identities at
`α_T`, tildes the coefficient lifts to `F_p[X]` of degree below `d`:

```text
σ_T = Σ_k w_k·( Σ_i c̃_i(α_T)·t̃_{i,k}(α_T) + (α_T^64 + 1)·r_k(α_T) )                   (159) at α_T
Σ_i c̃_i(α_T)·ẽ_i(α_T) = Σ_x ψ̃(a_x)(α_T)·(G̃z)_x(α_T) + (α_T^64 + 1)·r_e(α_T)         (160) at α_T
```

with `a_x = eq(ρ_pos, x) ∈ E` entering as the ring element `ψ(a_x)` (§1, `ring::embed_eval`):
`ψ̃(a_x)(α_T) = a_{x,0} + a_{x,1}·(α_T^16 − α_T^48)`, never the scalar `a_x`, which would test an
identity honest partials fail. Then (161) directly. Every input of a row's residual is absorbed
before `α_T`, which follows the last quotient coefficient and is not the final fold's `α`, drawn
before `z`: a row false in `R_64` passes with probability at most `(2d − 1 + ⌈log₂ n_A⌉)/|E|`, for
every row together (packet (C5.1)). The terminal therefore carries field error, `(2d +
⌈log₂ n_A⌉)/|E|` in place of the paper's "no field error" (p. 100), and its extraction (Prop. 10.18)
stands (C5.2)–(C5.3). R6 is R5's precondition: v2.0.0 recovered the last image and partial through
the last challenge's inverse, from exact ring values an evaluated check never forms.

**The response** (R7). The transcript absorbs `z` as **lanes**: with `Z = ⌊√S_max⌋` and `w` the bit
length of `2Z`, each coefficient is the field `z + Z ∈ [0, 2Z]`, a lane holds `k = ⌊63/w⌋` fields,
`Σ_{i<k} f_i·2^{w·i}`, coefficients in order and the last lane's tail zero. The native verifier
packs the lanes from the decoded `z`, which `‖z‖² ≤ S_max` keeps in `[−Z, Z]`, so they hold this by
construction; the recursion node, which reads the lanes, refuses a field above `2Z`, a lane with a
bit at or above `k·w` and a nonzero field past the last coefficient
(`recursion::programs::response`, [recursion.md](recursion.md) §6.4). Either way every lane is
below `2^63 < p` and the absorbed lanes are the one encoding of `z`. On the wire the response is
v2.0.0's Rice code with parameter `⌊log₂ σ⌋`, `σ² = S_max/N_z`, decoded under a unary cap, its one
encoding ([proof.md](proof.md) §9).

**Nonces.** A fold's or the terminal's challenges follow a nonce below `NONCES = 256`: the prover
takes the first at which every coordinate is accepted (§2) and every response meets its bounds —
each group's within the balanced interval of its digit count, on the Euclidean route the squared
norm at most `S_max`, at the terminal `‖z‖² ≤ S_max` — and the verifier refuses a coordinate not
accepted and checks the bounds itself. A root level's digit count covers a Hoeffding bound at
failure `2^−40` a group (`params::hoeffding_sq`), so for `G` groups the honest first nonce fails
with probability at most `G·2^−40`, plus below `2^−62` for each of its coordinates (§2).

**Refusals.** Before it reads a message, the verifier refuses a batch of no shard; a shard whose
point has fewer than 12 variables, a column group of no column, or values not one per column; a
commitment not of its root level's shape (§3); a shape list no table plans (§5), which includes
one whose views pass `SETUP_LEN`, and one whose schedule is past the Fiat–Shamir budget (§5.1),
each refused as such; and a proof of another fold count. Every message's length but the
Rice-coded response's is the schedule's, and is held to it before the message is read.

**Tags.** Every message is absorbed under `PCS_MESSAGE`, every challenge drawn under
`PCS_CHALLENGE` ([transcript.md](transcript.md) §4), and every round polynomial is sent at
`0, 2, …, degree`. A batch adds no tag, and Akita-R none: `σ_S`, the setup and merge sumchecks'
rounds, `s`, the quotients and the lanes are an opening's messages, `α_T`, `τ_T` and `ζ` its
challenges. `PCS_DIGEST` is retired with the digests (R6).

`proof::Proof` is the messages in order: per fold, as `proof::Fold` lists them, `tensor`, `opening`
(one payload an opening slice), `nonce`, `successor`, `norm`, `range`, `fused`, `value`, `setup`
(`σ_S`, its rounds, `s`); then the terminal's, as `proof::Terminal` lists them, `tensor`,
`partials`, `nonce`, `response`, `quotients`, `setup` (`σ_T`, its rounds, `s_T`), `merge` (its
rounds, `s*`). Its wire form is [proof.md](proof.md) §9's `Opening`, one a batch.

### 7.3 The setup claim

A **setup claim** `(ρ, s)`, `ρ ∈ E^22`, `s ∈ E`, says `S̃(ρ) = s` (§2). Every claim of every proof
is on that one polynomial, over a domain fixed at `2^22` whatever the batch, so claims merge with
no embedding. A proof of `F` folds makes `n_sc = F + 1`: one a fold (§4.1), one at the terminal.

**The merge** (C4), at the terminal's end:

1. `ζ` is drawn after every claim's `s` is absorbed: a claim fixed after `ζ` could cancel another;
2. the target `T* = Σ_{j<J} ζ^j·s_j`, `J = n_sc`, claims in transcript order;
3. 22 rounds of degree 2 for `T* = Σ_{x∈{0,1}^22} S̃(x)·W̃_ζ(x)`, `W̃_ζ(x) = Σ_j ζ^j·eq(ρ_j, x)`
   (the sum is `Σ_j ζ^j·S̃(ρ_j)`); then the prover sends `s*`, absorbed;
4. the verifier holds the last round's value to `s*·W̃_ζ(ρ*)`, with
   `W̃_ζ(ρ*) = Σ_j ζ^j·Π_{i<22}(ρ_{j,i}·ρ*_i + (1 − ρ_{j,i})·(1 − ρ*_i))`, and returns
   `(ρ*, s*)` with its verdict, unchecked.

If any merged claim is false, the merge ends in a true one with probability at most
`(J + 43)/|E|` (packet (C4.1)). Merges nest, each `ζ` drawn after its inputs (C4.3): a node merges
the claims of the proofs it verifies the same way ([recursion.md](recursion.md) §4.5).

**The check.** `S̃(ρ*) = s*` (`pcs_verify::setup_eval`: `2^22` multiply-adds over the expanded
prefix) reads only the fixed setup and the claim and draws no challenge, so any party holding the
prefix may make it at any time after the claim is fixed. But a proof is sound only with it: without
it each fold's `σ_S` is free and its rows are unchecked. It belongs to the **acceptance predicate
of whoever acts on the proof**: nothing resting on a proof is accepted until every claim no later
proof merged holds, the last proof's own included (packet (C3.4); [proof.md](proof.md) §6). With
it, the Fiat–Shamir proof is knowledge-sound with error `(Q + 1)·ε_int` plus the setup's distance
from uniform and the Module-SIS advantages of the schedule's views (Thm. 10.31), `ε_int` the
paper's (218) with the terminal's term of §7.2 and, over `|E|`, `44` a scan and `n_sc + 43` for the
merge (packet (C3.3)): `313/|E| ≈ 2^−119.7` at `n_sc = 6`, below the root fold's ring reduction,
`4096/|E| = 2^−116`. For `Q ≤ Q_max` the first term is at most `2^−λ_FS`, which every schedule
meets (§5.1). [proof.md](proof.md) §11 sets the ledger's `ε_int` beside the rest of a proof's
error: `2^−113.05` for `K` `POSEIDON2` shards at `2^22`, the largest batch a registered family
makes, and `2^−112.74` for the format's worst (§5.1). `pcs_verify::check_claim` refuses a prefix of
any length but `SETUP_LEN`: `setup_eval` reads a coefficient past a short one as zero.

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

The prover holds the expanded prefix (R4). At a scan it forms `ω` densely, one pass over the views'
entries with each column's witness weight from `eq(r₂, ·)`'s half tables, and sends
`σ_S = Σ_p S[p]·ω(p)`; its setup sumcheck is the ordinary degree-2 prover over two tables of
`2^22`, and the merge's over `S` and `W̃_ζ`, `J` eq tables summed: about 0.1 s a proof (design
§4.4). The terminal's quotients are the high halves of exact products, as a fold's are, and its
response is packed and Rice-coded from one vector of coefficients.

## 9. Akita-G

**Akita-G** opens every batch at layer 256, the wrap's, whose proof a pairing circuit over BN254
verifies ([transcript.md](transcript.md) §6; design §4.5). It is a profile of this scheme
(`params::Profile::G`), not a second one: R1–R3 and R6–R10 stand. Its verifier runs natively and
in the circuit, never in the VM, so it reads the setup and forms ring products, which Akita-R's
may not. `pcs::open_g(t, setup, shards, prefix)` proves and `pcs_verify::verify_g(t, setup,
shards, prefix, proof)` checks, `setup` the key's prefix (§2) and `t` the batch's transcript,
P2BN254's at 256. No setup claim leaves it. Step 11 and the prover's `open_batch` pick it by the
suite ([proof.md](proof.md) §6).

### 9.1 Its departures from Akita-R

| # | change | | argued |
| --- | --- | --- | --- |
| G1 | **direct mode**: a fold's `σ_S = Σ_p S[p]·ω(p)` computed by the verifier from the setup (`setup::sigma_direct`); no setup sumcheck, scan claim or merge (R4 and C4 do not apply) | in | the paper's verifier (§4.1, Def. 9.2) |
| G2 | the **exact terminal**: (159) `A_term·z = Σ_i c_i·t_i` in `R_64^{n_A}` and (160) `Σ_i c_i·e_i = Σ_x ψ(a_x)·(Gz)_x` in `R_64`, both linear in `z`, `A_term` read from the setup; `‖z‖² ≤ S_max`; (161) as §7.2; no quotient, `α_T` or `τ_T` (R5 does not apply) | in | §8.2, no field error (p. 100); packet C5's fallback |
| G3 | slices of 4 blocks: a later level's outer and opening slices and the root's opening slices; the root's outer slices stay its commitments' (§3) | new | R3's argument, packet C2 and Lemma 2.1, which fix no width |
| G4 | the terminal, and when to stop folding, chosen by the circuit's cost (§9.3), not bytes; each level's block length still the shortest successor's | in | §5: a choice among admitted candidates, ranks fixed by §6 |
| G5 | challenges from P2BN254 (two halves of one `Fr`); coordinate `i` from lane 0, `y`, of one permutation of `[c₀ + 2^64·c₁ + 2^128·nonce, i, CHALLENGE_DOMAIN]`: accepted if `⌊y/\|C_0\|⌋ < ⌊r/\|C_0\|⌋`, index `y mod \|C_0\|` | in | coordinates exactly uniform, refused with probability `(r mod \|C_0\|)/r`, `2^−126.1` or `2^−126.6`; a challenge at most `1 + 2^−63.2` times uniform (transcript.md §6.3), every term over `\|E\|` charged at `1 + 2^−63` |
| G6 | W's setup prefix as two fixed `2^21` columns (W5), one more group, opened at `ρ*`'s first 21 coordinates; the verifier holds `(1 − ρ*_21)·v₀ + ρ*_21·v₁ = s*` | in | R1 (Lemma 10.22); `S̃` is multilinear in its last variable |
| G7 | the prefix values `v₀, v₁` sent first, absorbed under `PCS_MESSAGE` | enc | |

G3 is new only as R3 is: its argument holds at any width. With a prefix group the opening checks
`S̃(ρ*) = s*` itself, discharging the claim it is given, and it makes none.

**The proof.** `Proof.prefix` holds `v₀, v₁`, empty without a prefix group and under Akita-R. A
fold's `setup` and the terminal's `quotients`, `setup` and `merge` are empty, and the verifier
refuses them otherwise.

### 9.2 Soundness at W's size

W's batch, at the heights DA1 measured: 10 shards, 724 columns and `2^28.1` entries, then the
prefix group. `Schedule::plan_in(Profile::G, …)` plans three folds (the root over 11 groups and
1,117 blocks, a packing level at `d = 256`, a trace level) and the exact terminal at `2^21`. Its
ledger, the bias included: `ε_int = 2^−115.22`. (219) holds with 11.22 bits to spare, so
`(Q_max + 1)·ε_int = 2^−51.2`, and (172) with 3,038. Direct mode and the exact terminal add no
setup term, merge or terminal field error. The knowledge error is `(Q + 1)·ε_int`, the setup's
distance from uniform, and the Module-SIS advantages of the views, whose ranks are §6's at 128
bits of quantum Core-SVP. DA1 estimated `2^−112.7`, Akita-R's format worst; Akita-R's ledger on
the same batch gives `2^−114.96`.

### 9.3 The circuit's counts at W's size

The planner weighs a fold and the terminal by `params::Work`. Each setup ring element a fold's rows
scan is one reduced product: per ring dimension, the most entries of a view of it, since every view
is a prefix of the setup. Then come its coordinates, sumcheck rounds, payload lanes and challenges,
and at the terminal its range-checked response coefficients. At W's size:

| | scanned ring elements | sumcheck rounds | coordinates |
| --- | --- | --- | --- |
| root: 11 groups, `d_A = 2048`, `m = 16` | 46,464 | 56 | 1,117 |
| fold 1: packing, `d_A = 256`, `m = 4096` | 14,208 | 72 | 256 |
| fold 2: trace, `d_A = 64`, `m = 4096`, `n_A = 10` | 41,344 | 86 | 64 |
| terminal: `m = 1024`, `n_A = 10`, 65,536 coefficients | — | 20 | 32 |
| **total** | **102,016** | **234** | **1,469** |

The prices are DA2 §3's plain figures, from before the circuit checked its ranges by lookup: a
reduced `F_{p²}` product 270; a proof lane absorbed canonical 176 (130, and a sixth of a
276-constraint permutation); a challenge 900; a coordinate 5,784 (a permutation, the 254-bit split's
508, and DA1's 5,000 for the unranking); a `w`-bit range check `w + 1`, bit by bit. At those prices
the planner estimates:

| part | constraints, est. |
| --- | --- |
| scans, 102,016 × 270 | 27.5M |
| coordinates, 1,469 × 5,784 | 8.5M |
| terminal: 22,528 image and 21,846 response lanes absorbed | 7.8M |
| terminal: 65,536 coefficients at 20 bits; 352 images times their challenges | 2.8M |
| sumcheck rounds, fold payloads and challenges | 2.2M |
| **the opening** | **48.8M** |

This replaces the design's estimate of 27–36M. The root's outer slices stay 32 blocks wide, since
the shards' and the key's commitments fix them. They are 46,320 of the root's scanned elements,
est. 12.5M; slices of 4 blocks would cut est. 10.9M, but they need commitments shaped for layer
256. The coordinates cost 5,784 here against the design's 4,500. The design also left the
terminal's lanes uncounted. Akita-R's schedule on the same batch costs est. 56.7M under the same
prices.

**Estimated, not measured.** The planner's figures above are estimates at those bit-by-bit
prices, not counts of the circuit as built, and even bit by bit they fell far short: at bbcf4d0,
when every range check was bit by bit, the whole circuit measured 260,986,266 constraints on the
dev server, est. 237.2M of them the opening's, about five times the 48.8M above (basis: a count of
bbcf4d0's op list, each op priced as the compile prices it; its opening's ops, its other ops and
d's SHA-256 sum to the measured total). The circuit as built checks its ranges by lookup
([proof.md](proof.md) §10.5), and measured 14,618,544 constraints in all on the dev server at
e2ccee2, in a domain of `2^24` = 16,777,216 with 2,158,672 to spare ([tools.md](../tools.md) §11);
its opening's share of them was not counted apart. Re-price the planner against the circuit's count
at full size before any change to the shape it picks for the wrap step's opening (G4).

