//! The fixed tree (`docs/spec/orchestration.md` §3.1): its shape, its join
//! counts level by level, its layers and its closings, over hand-made and
//! random workloads.

use super::{FixedError, FixedTree, Proof, F};

impl FixedTree {
    /// Leaf `j` of block `b`: its place among the workload's leaves.
    fn leaf(&self, block: u64, batch: u64) -> Option<u64> {
        let b = usize::try_from(block).ok()?;
        let first = *self.first.get(b)?;
        let end = *self.first.get(b + 1)?;
        (first + batch < end).then_some(first + batch)
    }

    /// The workload's leaves.
    fn leaves(&self) -> u64 {
        *self.first.last().expect("a tree has a block")
    }

    /// The top: the last join, which covers every leaf.
    fn top(&self) -> usize {
        self.joins.len() - 1
    }

    /// The joins each level makes, from level 1.
    fn joins_by_level(&self) -> Vec<u64> {
        let mut out: Vec<u64> = Vec::new();
        for j in &self.joins {
            let l = j.level as usize;
            if out.len() < l {
                out.resize(l, 0);
            }
            out[l - 1] += 1;
        }
        out
    }
}

/// The joins a level of `n > 1` proofs makes at fan-in [`F`], and the proofs
/// it passes up (`docs/spec/orchestration.md` §3.1): `n = qF + r`,
/// `q + [r ≥ 2]` joins and `q + [r > 0]` proofs up. The count
/// `docs/spec/proof.md` §11.2's error takes, and `FixedTree::new`'s.
fn level_counts(n: u64) -> (u64, u64) {
    let f = u64::from(F);
    let (q, r) = (n / f, n % f);
    (q + u64::from(r >= 2), q + u64::from(r > 0))
}

/// The joins a tree of `leaves` leaves makes at fan-in [`F`], counted level
/// by level ([`level_counts`]); a tree of one leaf makes one.
fn join_count(leaves: u64) -> u64 {
    if leaves == 1 {
        return 1;
    }
    let (mut n, mut joins) = (leaves, 0u64);
    while n > 1 {
        let (j, up) = level_counts(n);
        joins += j;
        n = up;
    }
    joins
}

/// A tiny deterministic generator: the tests' randomness, seeded.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// **Five leaves at fan-in three make three joins** (§3.1; `proof.md`
/// §11.2): a join of three and a join of two at level 1, then the top over
/// those two. The count `⌈(L − 1)/(F − 1)⌉` gives two and bounds nothing.
#[test]
fn five_leaves_at_fan_in_three_make_three_joins() {
    let tree = FixedTree::new(&[1, 1, 1, 1, 1]).unwrap();
    assert_eq!(tree.joins().len(), 3);
    assert_eq!(tree.joins_by_level(), vec![2, 1]);
    assert_eq!(join_count(5), 3);
    let j = tree.joins();
    assert_eq!(
        j[0].children,
        vec![Proof::Leaf(0), Proof::Leaf(1), Proof::Leaf(2)]
    );
    assert_eq!(j[1].children, vec![Proof::Leaf(3), Proof::Leaf(4)]);
    assert_eq!(j[2].children, vec![Proof::Join(0), Proof::Join(1)]);
    assert_eq!(tree.top(), 2);
    assert_eq!(j[2].covers, [0, 5]);
    assert_eq!(j[2].layer, 3);
    // Each one-batch block closes in its leaf's join.
    assert_eq!(j[0].closes, vec![0, 1, 2]);
    assert_eq!(j[1].closes, vec![3, 4]);
    assert!(j[2].closes.is_empty());
}

/// **A workload of one leaf makes one join**, of that leaf alone, since
/// every block closes in a join (§3.1).
#[test]
fn one_leaf_makes_one_join_of_it_alone() {
    let tree = FixedTree::new(&[1]).unwrap();
    assert_eq!(tree.joins().len(), 1);
    let top = &tree.joins()[tree.top()];
    assert_eq!(top.children, vec![Proof::Leaf(0)]);
    assert_eq!(top.closes, vec![0]);
    assert_eq!(top.layer, 2);
    assert_eq!(join_count(1), 1);
}

/// **A lone last proof is passed up unjoined** (§3.1): four leaves at fan-in
/// three make a join of three, pass the fourth up, and join the two above.
#[test]
fn a_lone_last_proof_is_passed_up_unjoined() {
    let tree = FixedTree::new(&[4]).unwrap();
    let j = tree.joins();
    assert_eq!(j.len(), 2);
    assert_eq!(j[1].children, vec![Proof::Join(0), Proof::Leaf(3)]);
    // The block of four batches closes in the top, the lowest covering it.
    assert!(j[0].closes.is_empty());
    assert_eq!(j[1].closes, vec![0]);
    assert_eq!(level_counts(4), (1, 2));
}

/// **The count, level by level** (§3.1): `n = qF + r` makes `q + [r ≥ 2]`
/// joins and passes `q + [r > 0]` up.
#[test]
fn level_counts_follow_the_rule() {
    assert_eq!(level_counts(9), (3, 3));
    assert_eq!(level_counts(10), (3, 4));
    assert_eq!(level_counts(11), (4, 4));
    assert_eq!(level_counts(2), (1, 1));
}

/// **Refusals**: no block, a block of no batch.
#[test]
fn a_tree_that_cannot_form_is_refused() {
    assert_eq!(FixedTree::new(&[]), Err(FixedError::NoLeaf));
    assert_eq!(FixedTree::new(&[2, 0, 1]), Err(FixedError::NoLeaf));
}

/// **Random workloads**: for blocks of random batch counts the tree's joins match the count level by level and stay within `L − 1`;
/// every join but the one-leaf tree's has two children or more, consecutive,
/// its run their union and its layer one above its highest child's; the top
/// covers every leaf; every block is closed exactly once, in the lowest join
/// covering it — one whose run covers its leaves and none of whose join
/// children does — and no join closes more than `F` blocks.
#[test]
fn random_trees_hold_every_rule() {
    let mut rng = Rng(7);
    for _ in 0..400 {
        let blocks = 1 + rng.below(40) as usize;
        let batches: Vec<u64> = (0..blocks)
            .map(|_| match rng.below(4) {
                0 => 1 + rng.below(20),
                _ => 1 + rng.below(3),
            })
            .collect();
        let tree = FixedTree::new(&batches).unwrap();
        let leaves: u64 = batches.iter().sum();
        assert_eq!(tree.leaves(), leaves);
        let joins = tree.joins();
        assert_eq!(joins.len() as u64, join_count(leaves));
        if leaves >= 2 {
            assert!((joins.len() as u64) < leaves, "at most L − 1 joins");
        }
        let cover = |p: Proof| match p {
            Proof::Leaf(l) => ([l, l + 1], 1),
            Proof::Join(j) => (joins[j].covers, joins[j].layer),
        };
        for (i, j) in joins.iter().enumerate() {
            if leaves > 1 {
                assert!(j.children.len() >= 2, "join {i} has one child");
            }
            assert!(j.children.len() <= F as usize);
            let mut at = j.covers[0];
            let mut top = 0;
            for &c in &j.children {
                if let Proof::Join(k) = c {
                    assert!(k < i, "a join comes after its join children");
                }
                let (cv, layer) = cover(c);
                assert_eq!(cv[0], at);
                at = cv[1];
                top = top.max(layer);
            }
            assert_eq!(at, j.covers[1]);
            assert_eq!(j.layer, top + 1);
            assert!(j.closes.len() <= F as usize);
        }
        assert_eq!(joins[tree.top()].covers, [0, leaves]);
        // Every block closed exactly once, in the lowest join covering it.
        let mut closed = vec![0u32; blocks];
        let mut first = 0u64;
        let firsts: Vec<u64> = batches
            .iter()
            .map(|&n| {
                let at = first;
                first += n;
                at
            })
            .collect();
        for j in joins {
            for &b in &j.closes {
                closed[b as usize] += 1;
                let (lo, hi) = (firsts[b as usize], firsts[b as usize] + batches[b as usize]);
                assert!(j.covers[0] <= lo && hi <= j.covers[1]);
                for &c in &j.children {
                    if let Proof::Join(k) = c {
                        let cv = joins[k].covers;
                        assert!(
                            !(cv[0] <= lo && hi <= cv[1]),
                            "closed above its lowest join"
                        );
                    }
                }
            }
        }
        assert!(closed.iter().all(|&n| n == 1), "{closed:?}");
        // The leaf of each batch is where its block's leaves say.
        for (b, &n) in batches.iter().enumerate() {
            for j in 0..n {
                let leaf = tree.leaf(b as u64, j).unwrap();
                assert_eq!(tree.block_of(leaf), b);
            }
            assert_eq!(tree.leaf(b as u64, n), None);
        }
    }
}

/// **The tree is a function of the batch counts alone** (§3.1, §6):
/// built twice, it is the same.
#[test]
fn the_tree_is_a_function_of_its_counts() {
    let batches = [3, 1, 7, 2, 2, 9, 1];
    assert_eq!(
        FixedTree::new(&batches).unwrap(),
        FixedTree::new(&batches).unwrap()
    );
}
