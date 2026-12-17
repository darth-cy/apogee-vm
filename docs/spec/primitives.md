# Primitives: the field, polynomials, sumcheck

The A64-C5 field, its quadratic extension and BN254's scalar field, multilinear polynomials and
the sumcheck's rounds.
The byte encoding of a field element (§1) and the polynomial index convention (§2) are defined
here.

- All of it is this repository's code: concrete types, no field trait, no `unsafe`, assembly or
  intrinsics. `field`, `poly` and `sumcheck` are `#![no_std]` and build for the guest
  target.
- The field is tested against Rust's own `u128` arithmetic; `poly` against arkworks over the same
  two fields, live and through vectors `tools/kat-gen` generates. arkworks is a test oracle only.
- Nothing is constant-time: reductions branch on their operands, and an inverse takes as many
  Euclidean steps as its operand needs. No proof is zero-knowledge, so no witness is secret.

## 1. The field and its extension

```text
p = 2^64 − 59 = 0xFFFFFFFFFFFFFFC5 = 18446744073709551557,   the A64-C5 prime
p − 1 = 2^2 · 11 · 137 · 547 · 5594472617641
```

Two types, never mixed implicitly:

- **`Fp`**, the integers mod `p`, the **base field**: every committed column, every gate literal,
  every statement scalar and every transcript lane. An element is held as its canonical
  representative below `p`, so equal values are equal words. `from_u64` reduces the 59 words at
  and above `p`; since `2^64 ≡ 59`, `from_u128` reduces any `x < 2^128`, a product or a lane of a
  linear layer, by folding its high word down twice, which leaves less than `2^64 + 3481 < 2p`, and
  subtracting `p` at most once. `Fp::inverse` is the extended Euclidean algorithm on `(p, x)`,
  `None` at 0.
- **`Fp2`**, `F_p[x]/(x^2 − 2)`, the **challenge field**: every transcript challenge and every
  value a challenge reaches — the GKR layers above the base, every claim, round and output, the
  memory roots. `p ≡ 5 (mod 8)` makes 2 a non-square, so `x^2 − 2` is irreducible and this is a
  field of `p^2 ≈ 2^128` elements. An element `c0 + c1·x` multiplies as
  `(a0·b0 + 2·a1·b1) + (a0·b1 + a1·b0)·x`, each coordinate's products summed in 128 bits, a carry
  folding back as `2^128 ≡ 3481`, and reduced once; `Fp2Sum` adds many products the same way,
  counting the carries, and reduces once when read. `Fp2::inverse` is
  `(c0 − c1·x)/(c0^2 − 2·c1^2)`, the norm lying in `Fp`. `From<Fp>` is the embedding, and `Fp2`
  with an `Fp` on either side is the embedding's arithmetic in two base products where a full
  product takes four.
- **`Fr`**, the integers mod `r`, BN254's group order
  (`0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001`, 254 bits): the lanes of
  the wrap's transcript suite, P2BN254 ([transcript.md](transcript.md) §6), and nothing else. An
  element is held in Montgomery form, `x·2^256 mod r` in four 64-bit limbs below `r`, so equal
  values are equal words; a product is one coarsely integrated Montgomery multiplication, which
  `r < 2^254` keeps below `2r` until one subtraction. `Fr::from_canonical` takes four
  little-endian limbs and `Fr::from_hex` a reference's `0x` and 64 hex digits, each `None` at or
  above `r`; `to_canonical` gives the limbs back. No inverse: nothing divides in `Fr`.

| byte form | | used in |
| --- | --- | --- |
| `Fp` | the canonical value as 8 little-endian bytes: `Fp::to_bytes`. `Fp::from_bytes` is `None` for a value `≥ p` and never reduces; serde goes through both | artifacts, statements, keys |
| `Fp2` | `c0` then `c1`, each as `Fp`'s 8 bytes: 16 bytes, `Fp2::to_bytes` and `Fp2::from_bytes` | proofs, statements |
| `Fr` | the canonical value as 32 little-endian bytes: `Fr::to_bytes`. `Fr::from_bytes` is `None` for a value `≥ r` and never reduces | P2BN254's capacity (§6.2 of transcript.md) |

`crates/field`'s `tests/arithmetic.rs` holds `+`, `−`, `×`, negation, inversion and both
reductions to Rust's own `u128` remainder, `F_{p^2}`'s product to the schoolbook rule mod `p`, and
2 to a non-square by Euler's criterion; `tests/fr.rs` holds `Fr`'s `+`, `−`, `×` and negation to
arkworks' Montgomery field over `r`, and its byte form and constructors to refusing every value
`≥ r`. A64's permutation is over `Fp` ([transcript.md](transcript.md) §1), P2BN254's over `Fr`
(§6).

## 2. Multilinear polynomials

`poly::MultilinearPoly` is a table of `2^n` evaluations over `{0,1}^n`, the type of every column.

**Index convention.** Variable `j` is bit `j` of the index: the evaluation at
`y = (y_0, …, y_{n−1})` is entry `Σ_j y_j·2^j`. `bind(r)` fixes variable 0, the low bit,

```text
f′(i) = f(2i) + r·(f(2i + 1) − f(2i))
```

and the old variable 1 becomes variable 0. So binding `r_0, r_1, …` in order leaves
`evaluate(&[r_0, r_1, …])`, whose `point[j]` is variable `j`. Sumcheck round `i` binds variable
`i` (§3), so a claim's point lists its challenges in variable order, the order `evaluate` takes.

**Backing.** `PolyBacking` holds a **base** table as a bitset (`U1`), `u8`, `u16`, `u32` or `Fp`,
and a bound or derived one as `Fp2`. A trace column is filled at its integer width, or as `Fp` where
none holds it. `get` and `evaluate` embed an entry in `Fp2` as they read it and leave the table
alone; `get_base` reads a base table's entry as `Fp` and panics on an `Fp2` one. The first `bind`,
at a challenge in `Fp2`, folds the base table straight into an `Fp2` table of half the length, each
`r·(f(2i + 1) − f(2i))` a product by a base difference, and the backing is `Fp2` from then on.

**`eq`.** `eq_table(r)` tabulates `eq(r, ·)` over the cube in the same index order; `eq_eval(r, y)`
is its closed form, for any `r` and `y`.

`new`, `get`, `bind`, `evaluate` and `eq_eval` panic on a table, index or point of the wrong size
rather than return an error.

## 3. The sumcheck

`crates/sumcheck` holds one type the proving stack uses: `SumcheckProof { rounds: Vec<[Fp2; 4]>,
final_evals: Vec<Fp2> }`, the proof of each layer transition in a `gkr_verify::GkrProof`. GKR's
layer sumcheck ([gkr.md](gkr.md) §5) runs it, in `gkr::prove_sumcheck` and
`gkr_verify::verify_sumcheck`.

Each round polynomial is a cubic, sent as its four `Fp2` coefficients `[c0, c1, c2, c3]`,
ascending: four whatever the layer, so a proof's shape depends on its variables and inputs alone.
Round `i` absorbs `g_i` as one `SUMCHECK_ROUND` message ([transcript.md](transcript.md) §4) and
draws one `SUMCHECK_CHALLENGE`, `ρ_i`, which binds variable `i`. Before absorbing `g_i` the
verifier checks `g_i(0) + g_i(1)` against the claim it inherits: for `g_0` the claim the sumcheck
starts from, after it `g_{i−1}(ρ_{i−1})`. The last, `g_{n−1}(ρ_{n−1})`, is the caller's to check,
and `final_evals` are the values it checks it with.

The crate also holds `witness_digest`, with which tests that run GKR directly bind their columns
to the transcript before any challenge: a hash and not a commitment. A sponge of its own absorbs
`[column count, n]` and each column's base cells under `WITNESS_DIGEST`, ends in `digest()`, and
its 8 lanes enter the transcript under the same tag. No proof path uses it.
