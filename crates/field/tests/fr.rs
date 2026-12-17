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

fn ark(x: Fr) -> Ark {
    Ark::from_bigint(BigInt(x.to_canonical())).expect("a canonical value is below r")
}

/// The limbs a 4-limb Montgomery field gets wrong first — 0, 1, each limb's
/// carry, `r − 2` to `r + 1`, all ones — then seeded random ones, about a
/// quarter of them at or above `r`: each an `Fr` where below `r`, and where
/// not refused, never reduced, by both constructors.
fn values() -> Vec<Fr> {
    let r @ [r0, r1, r2, r3] = <Ark as PrimeField>::MODULUS.0;
    let edges = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [u64::MAX, 0, 0, 0],
        [0, 1, 0, 0],
        [u64::MAX, u64::MAX, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [u64::MAX, u64::MAX, u64::MAX, r3 - 1],
        [r0 - 2, r1, r2, r3],
        [r0 - 1, r1, r2, r3],
        r,
        [r0 + 1, r1, r2, r3],
        [u64::MAX; 4],
    ];
    let mut rng = Rng::new(0xb254);
    let random =
        core::iter::repeat_with(|| core::array::from_fn(|i| rng.next_u64() >> (2 * (i / 3))));
    let values: Vec<Fr> = edges
        .into_iter()
        .chain(random.take(80))
        .filter_map(|x: [u64; 4]| {
            let bytes: Vec<u8> = x.iter().flat_map(|limb| limb.to_le_bytes()).collect();
            let fr = Fr::from_canonical(x);
            assert_eq!(fr.is_some(), x.iter().rev().lt(r.iter().rev()), "{x:x?}");
            assert_eq!(Fr::from_bytes(&bytes.try_into().unwrap()), fr, "{x:x?}");
            fr
        })
        .collect();
    assert!(values.len() > 60, "most random draws are below r");
    values
}

/// `+`, `−` and `×` in every pairing of [`values`], and negation, against
/// arkworks; the 32-byte form round-trips; `from_hex` refuses `r`, and
/// anything but `0x` and 64 lowercase hex digits.
#[test]
fn fr_is_arkworks_bn254_scalar_field() {
    let values = values();
    for &x in &values {
        let a = ark(x);
        assert_eq!(Fr::from_bytes(&x.to_bytes()), Some(x));
        assert_eq!(ark(-x), -a);
        assert_eq!(x + Fr::ZERO, x);
        for &y in &values {
            let b = ark(y);
            assert_eq!(ark(x + y), a + b);
            assert_eq!(ark(x - y), a - b);
            assert_eq!(ark(x * y), a * b);
        }
    }

    let r = "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001";
    let minus_one = "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000000";
    assert_eq!(Fr::from_hex(r), None);
    assert_eq!(Fr::from_hex(minus_one).map(ark), Some(-Ark::from(1u64)));
    assert_eq!(Fr::from_hex(&minus_one.to_uppercase()), None);
    assert_eq!(Fr::from_hex(&minus_one[..65]), None);
}
