//! The permutation, against an implementation that shares nothing with this
//! crate.

use field::Fp;
use transcript::{poseidon2_permute, WIDTH};

/// The generator's own Poseidon2 at `[0, 1, …, 15]`: `poseidon2()` in
/// `poseidon2_rust_params.sage`, explicit matrices over Sage's `GF(p)`, printed
/// by the run that printed the constants (`docs/tools.md` §8). Every round
/// constant and diagonal entry reaches every output lane, so this one vector
/// holds the whole table as well as the round structure.
#[rustfmt::skip]
const GENERATOR_KAT: [u64; WIDTH] = [
    0x59bb4dfebd9c36af, 0x04ef6d6db08fe0c3, 0x58712eed1ea7dab3, 0x6fdcdfd2cac82706,
    0xc28b6eb60e8cc108, 0x2dceea61d9b39cdc, 0x38a3f5e89590b70b, 0x8eaf1d087cb5fd81,
    0x461e234d53d95651, 0x3b06fe7980170f39, 0x3f92a9c75ed65822, 0x652f6a10605b537d,
    0x11f277067885fa72, 0x744edcd6a289fcb0, 0xde10fc99342e7e2b, 0x189b9d1e6db72de6,
];

#[test]
fn the_permutation_is_the_generators() {
    let mut state: [Fp; WIDTH] = core::array::from_fn(|i| Fp::from_u64(i as u64));
    poseidon2_permute(&mut state);
    assert_eq!(state.map(Fp::to_u64), GENERATOR_KAT);
}

/// HorizenLabs' own Poseidon2-BN254 at `[0, 1, 2]`: `kats()` of
/// `poseidon2_tests_bn256` in its `poseidon2.rs`, the reference the instance's
/// constants are copied from. Every constant reaches every output lane.
#[test]
fn the_bn254_permutation_is_horizenlabs() {
    let mut state = [0, 1, 2].map(|i| field::Fr::from_canonical([i, 0, 0, 0]).unwrap());
    transcript::poseidon2_bn254_permute(&mut state);
    let kat = [
        "0x0bb61d24daca55eebcb1929a82650f328134334da98ea4f847f760054f4a3033",
        "0x303b6f7c86d043bfcbcc80214f26a30277a15d3f74ca654992defe7ff8d03570",
        "0x1ed25194542b12eef8617361c3ba7c52e660b145994427cc86296242cf766ec8",
    ];
    assert_eq!(state, kat.map(|h| field::Fr::from_hex(h).unwrap()));
}
