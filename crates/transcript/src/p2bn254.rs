//! The P2BN254 suite (`docs/spec/transcript.md` §6): Poseidon2 over
//! BN254's scalar field `Fr`, `t = 3`, `x^5`, 12 full rounds around 56
//! partial ones, HorizenLabs' matrices and its generator's constants; and its
//! sponge, the duplex of §2 over `Fr` at rate 2, which packs the typed layer's
//! `Fp` lanes three to an `Fr` and splits each `Fr` it squeezes into two lanes.

use field::{Fp, Fr, A64_C5};

use crate::Duplex;

/// P2BN254's protocol identifier, its 31 bytes little-endian in the capacity
/// of every fresh sponge. It names the construction, and changes whenever
/// the construction does.
pub const P2BN254_PROTOCOL_ID: &[u8] = b"apogee-vm/transcript-p2bn254/v1";

/// `x^5`, a permutation of `Fr` because `5 ∤ r − 1`.
fn sbox(x: Fr) -> Fr {
    let x2 = x * x;
    x2 * x2 * x
}

/// The external layer `M_E = circ(2, 1, 1)`: every lane plus the lanes' sum.
fn external(s: &mut [Fr; 3]) {
    let sum = s[0] + s[1] + s[2];
    s.iter_mut().for_each(|x| *x = *x + sum);
}

/// The internal layer `M_I = J + diag(1, 1, 2)`: every lane plus the sum,
/// lane 2 doubled first.
fn internal(s: &mut [Fr; 3]) {
    let sum = s[0] + s[1] + s[2];
    s[2] = s[2] + s[2];
    s.iter_mut().for_each(|x| *x = *x + sum);
}

/// The Poseidon2-BN254 permutation, in place: `M_E`, then rounds 0–5 full,
/// 6–61 partial, 62–67 full, each round's constants the next of [`RC`].
pub fn poseidon2_bn254_permute(s: &mut [Fr; 3]) {
    external(s);
    let mut rc = RC.iter();
    let mut next = || *rc.next().expect("92 constants, one a lane a round");
    for round in 0..68 {
        if (6..62).contains(&round) {
            s[0] = sbox(s[0] + next());
            internal(s);
        } else {
            s.iter_mut().for_each(|x| *x = sbox(*x + next()));
            external(s);
        }
    }
}

/// The P2BN254 sponge: the duplex over `Fr`, rate 2 and capacity 1, and the
/// typed layer's lanes held until three make an `Fr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Packed {
    duplex: Duplex<Fr, 3, 2>,
    /// The lanes absorbed since the last `Fr`, `held` of them, zero past
    /// those.
    pending: [Fp; 2],
    held: u8,
}

impl Packed {
    /// A fresh sponge: the rate zero, [`P2BN254_PROTOCOL_ID`] in the
    /// capacity, nothing held.
    pub(crate) fn new() -> Packed {
        let mut id = [0u8; 32];
        id[..P2BN254_PROTOCOL_ID.len()].copy_from_slice(P2BN254_PROTOCOL_ID);
        let capacity = Fr::from_bytes(&id).expect("31 bytes are below r");
        Packed {
            duplex: Duplex::new([Fr::ZERO, Fr::ZERO, capacity]),
            pending: [Fp::ZERO; 2],
            held: 0,
        }
    }

    /// Hold `x`, or absorb it with the two held lanes as one `Fr`.
    pub(crate) fn absorb(&mut self, x: Fp) {
        if self.held == 2 {
            self.push(x);
        } else {
            self.pending[self.held as usize] = x;
            self.held += 1;
        }
    }

    /// Absorb `x_0 + x_1·2^64 + x_2·2^128`, the held lanes then `third`:
    /// below `2^192 < r`, so canonical.
    fn push(&mut self, third: Fp) {
        let [x0, x1] = self.pending.map(Fp::to_u64);
        let x = Fr::from_canonical([x0, x1, third.to_u64(), 0]).expect("below 2^192 < r");
        self.duplex.absorb(x, poseidon2_bn254_permute);
        (self.pending, self.held) = ([Fp::ZERO; 2], 0);
    }

    /// Its 16 lanes as a boundary state records them: each `Fr`'s four
    /// base-`p` digits, low first (`r < p^4`), then the held lanes and two
    /// zeros.
    pub(crate) fn lanes(&self) -> [Fp; 16] {
        let mut out = [Fp::ZERO; 16];
        for (digits, x) in out.chunks_mut(4).zip(self.duplex.state) {
            let mut limbs = x.to_canonical();
            for digit in digits {
                // One long division by `p`, high limb first: each remainder
                // is below `p`, so `rem·2^64 + limb` fits a `u128`.
                let mut rem = 0u128;
                for limb in limbs.iter_mut().rev() {
                    let n = rem << 64 | u128::from(*limb);
                    (*limb, rem) = ((n / u128::from(A64_C5)) as u64, n % u128::from(A64_C5));
                }
                *digit = Fp::from_u128(rem);
            }
        }
        out[12..14].copy_from_slice(&self.pending);
        out
    }

    /// Its absorb position, `3a + h`: the duplex's `a`, and the `h` lanes
    /// held.
    pub(crate) fn absorbed(&self) -> usize {
        3 * usize::from(self.duplex.absorbed) + usize::from(self.held)
    }

    /// The next `Fr`'s two halves, `y mod 2^127` and `⌊y / 2^127⌋`, each
    /// reduced mod `p`: any lanes held absorbed first as one `Fr`, the
    /// missing ones zero.
    pub(crate) fn squeeze_pair(&mut self) -> [Fp; 2] {
        if self.held > 0 {
            self.push(Fp::ZERO);
        }
        let [y0, y1, y2, y3] = self.duplex.squeeze(poseidon2_bn254_permute).to_canonical();
        let lo = y0 as u128 | (y1 as u128) << 64;
        let hi = y2 as u128 | (y3 as u128) << 64;
        [
            Fp::from_u128(lo & (u128::MAX >> 1)),
            Fp::from_u128(hi << 1 | lo >> 127),
        ]
    }
}

/// `RC3` as HorizenLabs' generator prints it at `R_F = 12`, `R_P = 56`
/// (`docs/tools.md` §8), value for value and in its order, the zero lanes 1
/// and 2 of its partial rounds left out: rows 0–5 three constants each, rows
/// 6–61 one, rows 62–67 three. Generated, never edited: `tests/permutation.rs`
/// holds the permutation to our own answer at `[0, 1, 2]`.
const RC: [Fr; 92] = constants([
    "0x2fc6156cc0a39770d8810ff54bde9e3d48b1aa6a7c75fccc593dfb89101a8d3e",
    "0x0409d8cdfab870e5a5203759070ac3652e1a963443ff558695570cd99221d9ba",
    "0x00c72b294af919f045244009a6c1710b91561003bff225c2bb30c177892f5cfd",
    "0x094c6f3394ce9a24749e28c9a97ddcb145ea2bb2926aaa88e3e2c783c837c45b",
    "0x25ffb1ce8fb75eb0ca7f2478be04aec691468c439cc7e5c78a2a1b7b28afbe00",
    "0x08b6342f8c95a13a2cf10fc6ab8d690acc4acf803f704920878f126fdd087d64",
    "0x2f99ba632bf96d77e3facb74fe713a511d4052caf7c02373476a287d27facb48",
    "0x0215eca464717a4c7c8630202e9cb9557d2b2fdf41b12de239f02e7af67a4bc0",
    "0x252c5910a08ade5164461f7251290c1e76d933ee59064470e0b12aaa6f0965e8",
    "0x01e81c4ee7f76e9de5c440413b43c8def966964e4b18c7ae3761dcd8c2b24fdd",
    "0x030c89871c3909d9db5476be210a11fec3b1f8b5b3518d99fb70763162f60be7",
    "0x0165015b6405bb6ef7d75a5f792b09dca7ca95dd85a0e7e462508f69328a603b",
    "0x2ceb2f9f172164b71848b19f863aee7e4d05d819571bbad41108bc331ad1fc0d",
    "0x012d10f8e75e5c7794d4c5ef6c5c082efd8c51c74f7abdc8fb8c50f7e695840e",
    "0x074e844923dc2358d90ac0d7e36c052cb41c9a831d01b675fa6e10ec12c9f009",
    "0x227d4a5ae9f28ee7405822457a2d786b5b9358c9596880158fc92c5bf494e32d",
    "0x09c81305c145012d003539c7df16525eeb3ea64b538510ebf8438efd88653ab3",
    "0x236881c7307a4239c0e0dfd77eb4453b980afd8251085a7eac16f2d2d189aa4e",
    "0x1413e0d15cc0df6f1b762c675f8712f12f5f014080a91e7e38c0c82c9e1eb4a4",
    "0x0ad6e14af8bfef9ea0f110b78482df925d135bb6cae27ea9d7065b272ea9aa5d",
    "0x26cfb86acc0af5afd1c2be4518d5cb1497f38731cbb1c1227581c58d314d84f9",
    "0x2acb4a10ed7068880e6117fb2ab9fb3deefe9e77b0e5c8e389ebd6b5004836e3",
    "0x01a08e194220ee299960fe9abb154c4c83bc61b7ac60fa4743f977793d8f61d5",
    "0x0933d2a17335dc2650d7ac7357e1f8ef0bf163367a21e865f308b77bb1efec33",
    "0x0adc36bb6341f767657d7e86c6fb60eae5e32fc8629cbff6d734201af52a1d9c",
    "0x13d57d87d1617d5bf449f133ec2072fd115e9a7bb29011bae54a72041ca405a9",
    "0x20c7f10e16860f6bb560ae6fb390eb86ad8b313f89dc6dc1388511b015d54ca6",
    "0x2afcbb7fbac7f3284461577534cdac3df87ec1a4ba653da2de3ec6adc12ca80c",
    "0x286666741611ebe483d5b9110a367a74cbe8669c1d286cc34df901ecbdb53ef2",
    "0x00506c741fea3a0be8f6b51ed4cd70a3ac60443d63c88dd757ecf9311cd7189a",
    "0x2c4f4970330fec6e8225842f35d77193b9f8a2afdd3710a12ed217b695d7e287",
    "0x0f986b05b9711eaeca03e902b08eeae5d36b15d8a710b6856d1af353cc699047",
    "0x129a9d36a81244968a380af1e02219934aa94426d1872527d274bb9bd4de4130",
    "0x1b2b98b7a1ea292347d36cf21df3f5d7b0162479bf6b30ce98d897b783bf96d8",
    "0x02b2e81e9fcfddd0a6de75de626f2c98a5272d6e8f94267f0ea5c118add0e3b2",
    "0x0b0a4a4c8b36ab20e1618253a58643e27f747fad705b794c804aa5d9ed3e1069",
    "0x1dc3f966452cd1315b72325d0ed884830a87ba21bde291653e40fdb1b2c49dcd",
    "0x22583e3376c7aaf5936aa2e25ff656230154229627dd91e7bc1fb2f656bf7cd6",
    "0x1519cef5c3ce3eac525864a24518e99aea8cabfee0beb53090b6c87653d78e14",
    "0x220cf1a0747d59b82fd1255df4edd661e181e6669326ec7f2f943f4da8aa5cd2",
    "0x050c9735669ca2a65a95a7577a5a533a2699852d8eb14abb3aae5e9b0c1d5100",
    "0x059b1c6c9139b68512379ea6cdad6808762a7e8abe54ed04a0ad0784fcae4ac5",
    "0x28cd5d11348ed6947c7448a04ee7a8f79c37827f8a90c9c8ae59d8edbe728c63",
    "0x0069c46f8636ebc9cfca60be705030d51cb731d7ef885e6ae3279c97f3ded9b3",
    "0x12b9d00e39dd23111525c7dd4a48986894d6b03403766770698a99279ff8644b",
    "0x0443cd39b907465768e65b300e7407a983fe49a435bda96b1d4df1d9e53c0c59",
    "0x03ea1b6918bfacff6528a14ac527fb35d1d714b91638f783179f28e99d020c18",
    "0x2e9409a142d8df870af17f7f74306c21da06ec6102f7b4e04d064eb4b7cdf081",
    "0x2d76773e6a08690d32ddd8ad01a0583500a7fc38f4a8cfad856e5e363bf57f9d",
    "0x281d5b619d7ab0b8273273c4e2c817c85c7a77e2c746be92c8addc6afea9f19a",
    "0x1e0b2b7799f866a374024dc09fc8908a2b21ef0bb75add17e42b40f9f1d8f488",
    "0x225360ae393b13711c5de88e9af5355a7b4f66fb4c26d0250b79e3245b61d2bb",
    "0x2f6520c2be70d95d0c04d9d3dd42f53e6f4db7b40beb4f73eaef569c8212b0b4",
    "0x1ba08f3135ee0afc62e7f8951d43fe5c472b9a3dc19507927d6231592273d4c5",
    "0x25f94e8961f6cb4cff958cbfabb7e78d1f7a4c567d0dc9be008cffc9bda6f05a",
    "0x2307e4077cc45a8b30830d5522faa6273c21b69e6369b9a3c638b3a85d8ef997",
    "0x21b778993d2c58ebfa005f22128d86d4acc7b66a0ebd5a7a7795284b08d82865",
    "0x2ad0ebffa33506ee05143ca3a4e1c56341e33e3e9ea371d9b4544f4f97d17082",
    "0x29a14ab29ce9d8e32aae626f4710e9119129e61bde430751e65e60b04a3bc60e",
    "0x0c229415cfc04732f7023cbdc8ead6aab2146a7706d4bbe49a9c0d27935268ea",
    "0x251d83353c5dfd129edbd87bf15cc54277a8c38d97f9404507b426074d570f34",
    "0x2d1371da300ed016bf1a4f99fb3925a45a24d82bcd8be809584c8ac7fcdd8871",
    "0x0250d4eaa1dcc4dedf3066cf32429687d7f2f5448e63a6cbab420e7dec5c0016",
    "0x0e36e91b0d7abd402ab00730f70820767612460da42b397cb6b0dc0e2eec7620",
    "0x0281db5b6ef2f7607dcffec8349e645c62c5d462d7143b44a236aee1447136f1",
    "0x278ef42ef55d49c5cd0dc288641b9a86c6d2b3ea52a4987408ea695850d01116",
    "0x1fbd86887e4c39a73a7a5328ab77a1dbcb9c632bd62a3950216bb810b587d54e",
    "0x0875cb79c9f9693d2d3118a8aa99deae6a0ca2fd0b1fd2ff837187d505dc08c9",
    "0x1382be3aadb8244c69f5df703658811046d199b852cfa6a97ef5c8fbf71e4bbd",
    "0x27fdf6b3acc2d53d9659fdd772b5bc1da719cfe13c7ec37d825fa3df9a32f4cf",
    "0x02677a7f95e27d97c8bd28daf7860b9e680e781a287db59a8e325e1967605bf8",
    "0x23fc522be4d39913add27407e120a881b158fe3208b66203677a751b27e8eb86",
    "0x0efb64065e2c698fa19cb942d09482265a996b90a5f5353cd7e643f16ff92647",
    "0x1eacf7d0537849dea864fca9e86d505041157bce01d44eae9885a3635b05ec00",
    "0x1f32be2891db5d5f8d1f13525890d3d744000a9edab2577212585f43d55e4f9d",
    "0x07808a3f4327f9ad107c1aa54abbb45eff6fe559feb1c11b2479aece16c306a1",
    "0x081b0e2f486c52af11bba27a312c4e189e488555904bd58cf384bcdaab7bc102",
    "0x10b6fcfcad3aee5af96febfe00ca117e7c71095a27240c5b0666b67c67990136",
    "0x0d3b00f1ec24b4dd742901eb0eed680cfde3e0fdbb46b34918dc99587fdf07e0",
    "0x12ec99d32becee6b146c8975984bf3d7883d38efdf4b5faa85e43977884579c0",
    "0x171fe6585d904686815cc062306900f3ad886c31ee0ecabad172a22f250a3aef",
    "0x1acaddae817a8b5b8454b50dd599cb2a881ef43543b76350732b9bac5c3be8a7",
    "0x0ed45266eb98053a2e581195f7d3a3d89802b2ec62e12302597c45c5aa2c01f6",
    "0x19cd8b59278d9664e7d0531236b04216181d1a0a32a0b92c3abe079142d6e0db",
    "0x23f520e0e906e4dc5db1ff4e56c40bc0bae75a0edfd437d60fbd934ae87469f4",
    "0x0e92002019ccae78bba7fedb2699d0bc66d598ba34bc913bdfa20c7af6b47e0b",
    "0x0ee91e795c912fa6228046d4e7560d72ef43661715c7b0b02034789504b3500f",
    "0x1dba2a4b29ce2aa7b9ed19cd1cca9eae9dad25284b6c8b4b13e84371ede78646",
    "0x08da82668477c96b19d11e13f18d41e561004a3ad5874ea4140682c4b897b8a4",
    "0x026b577365e00cd1021d6c7c7652f46788f90781871d9438dd9c17aaad7049b8",
    "0x25bdd45c3a67b00b061ff2f07b176d87794a2f57535776a8bb13255e308e3186",
    "0x2deb8d73ade93cbe6c45d784891a4db4c60f66ff36bdde77d1f3d1eacdcd5398",
]);

const fn constants<const N: usize>(hex: [&str; N]) -> [Fr; N] {
    let mut out = [Fr::ZERO; N];
    let mut i = 0;
    while i < N {
        out[i] = Fr::from_hex(hex[i]).expect("0x and 64 hex digits, below r");
        i += 1;
    }
    out
}
