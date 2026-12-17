//! `Fr` against arkworks' Montgomery field over BN254's scalar modulus,
//! which shares nothing with this crate but the number.

// `MontConfig`'s expansion names arkworks' own `asm` feature, which this crate
// does not have.
#![allow(unexpected_cfgs)]

use ark_ff::{BigInt, Fp256, MontBackend, MontConfig, PrimeField};
use field::Fr;
use test_support::Rng;

#[derive(MontConfig)]
#[modulus = "21888242871839275222246405745257275088548364400416034343698204186575808495617"]
#[generator = "7"]
struct FrConfig;

type Ark = Fp256<MontBackend<FrConfig, 4>>;

const R: [u64; 4] = <Ark as PrimeField>::MODULUS.0;

fn ark(x: Fr) -> Ark {
    Ark::from_bigint(BigInt(x.to_canonical())).expect("a canonical value is below r")
}

/// The values a 4-limb Montgomery reduction gets wrong first — 0, 1, each
/// limb's carry, `r − 1` and `r − 2` — then a seeded random set below `r`.
fn values() -> Vec<Fr> {
    let [r0, r1, r2, r3] = R;
    let edges = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [u64::MAX, 0, 0, 0],
        [0, 1, 0, 0],
        [u64::MAX, u64::MAX, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [u64::MAX, u64::MAX, u64::MAX, r3 - 1],
        [r0 - 1, r1, r2, r3],
        [r0 - 2, r1, r2, r3],
    ];
    let mut rng = Rng::new(0xb254);
    let random =
        core::iter::repeat_with(|| core::array::from_fn(|i| rng.next_u64() >> (2 * (i / 3))));
    edges
        .into_iter()
        .chain(random.take(80))
        .filter_map(Fr::from_canonical)
        .collect()
}

/// `+`, `−` and `×` in every pairing of [`values`], and negation, against
/// arkworks; the 32-byte form and the limbs round-trip; and the values at and
/// above `r` are refused, never reduced, by every constructor.
#[test]
fn fr_is_arkworks_bn254_scalar_field() {
    let values = values();
    assert!(values.len() > 60, "most random draws are below r");
    for &x in &values {
        let a = ark(x);
        assert_eq!(Fr::from_bytes(&x.to_bytes()), Some(x));
        assert_eq!(x.to_bytes()[..8], x.to_canonical()[0].to_le_bytes());
        assert_eq!(ark(-x), -a);
        assert_eq!(x + Fr::ZERO, x);
        for &y in &values {
            let b = ark(y);
            assert_eq!(ark(x + y), a + b);
            assert_eq!(ark(x - y), a - b);
            assert_eq!(ark(x * y), a * b);
        }
    }

    let above = [
        R,
        [R[0] + 1, R[1], R[2], R[3]],
        [0, 0, 0, R[3] + 1],
        [u64::MAX; 4],
    ];
    for x in above {
        assert_eq!(Fr::from_canonical(x), None);
        let mut bytes = [0u8; 32];
        for (chunk, limb) in bytes.chunks_exact_mut(8).zip(x) {
            chunk.copy_from_slice(&limb.to_le_bytes());
        }
        assert_eq!(Fr::from_bytes(&bytes), None);
    }

    let r = "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001";
    let minus_one = "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000";
    assert_eq!(Fr::from_hex(r), None);
    assert_eq!(Fr::from_hex(minus_one).map(ark), Some(-Ark::from(1u64)));
    assert_eq!(Fr::from_hex(&minus_one.to_uppercase()), None);
    assert_eq!(Fr::from_hex(&minus_one[..65]), None);
}
