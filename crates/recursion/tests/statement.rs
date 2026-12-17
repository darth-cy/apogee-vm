//! W's statement check as an op list (`docs/spec/recursion.md` §6.7,
//! `recursion::ops::statement`): the node programs it runs under `Ops` are
//! the VM's unchanged, so the leaf's and the join's images, and so their
//! identities and `fam`, are main's.

use constants::K;
use recursion::class;
use recursion::classes::standard_pairs;
use recursion::programs::frame::{BASE, NODE};
use recursion::table::{join_table, Leaf};

/// FNV-1a over `bytes`: the images' fingerprint.
fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
    })
}

/// **The leaf's and the join's images are main's.** Each image's length and
/// FNV-1a, as main (`222b04c`) builds them: what the RX back end emits of
/// every program W's statement check shares is unchanged.
#[test]
fn the_leaf_and_join_images_are_mains() {
    let pairs = standard_pairs();
    let leaf = Leaf::new(&pairs, K as usize).and_then(|l| recursion::table::table(&l));
    let nodes = Leaf::new(&class::config(), class::shape().unwrap().len()).unwrap();
    let mut configs: Vec<(u64, usize)> = (5..=pairs.len()).map(|m| (BASE, m)).collect();
    configs.push((NODE, class::config().len()));
    let join = join_table(&nodes, &pairs, &configs);
    for (t, want) in [
        (leaf.unwrap(), (166_820_672, 0xf8e8_9c98_0151_996d)),
        (join.unwrap(), (155_969_736, 0x27a3_7caf_3756_7411)),
    ] {
        let image = recursion::image(&t);
        assert_eq!((image.len(), fnv(&image)), want);
    }
}
