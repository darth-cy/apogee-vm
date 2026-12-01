//! `plan_shards` at its edges, and the whole-call families' plan and cut
//! (`docs/spec/rx.md` §7).

use constants::family;
use program::VmConfig;
use trace::{plan_shards, whole_call_shards, CycleProfile, DelegationTrace, FrameSlice, ShardPlan};

fn config(height: u32) -> VmConfig {
    VmConfig {
        families: vec![
            (family::ADD_SUB_LUI_AUIPC, height),
            (family::JUMP_BRANCH_SLT, 1 << 18),
            (family::INIT_TEARDOWN, 1 << 20),
            (family::ZERO_WINDOWS, 1 << 20),
        ],
        bytecode_size_words: family::DEFAULT_BYTECODE_SIZE_WORDS,
    }
}

fn profile(occupancy: u64) -> CycleProfile {
    CycleProfile {
        counts: vec![
            (family::ADD_SUB_LUI_AUIPC, occupancy),
            (family::JUMP_BRANCH_SLT, 0),
            (family::INIT_TEARDOWN, 0),
            (family::ZERO_WINDOWS, 0),
        ],
        whole_calls: Vec::new(),
    }
}

/// Occupancy 0, 1, exactly the height and one past it: 0, 1, 1 and 2
/// shards, at every height on the menu — and the families that never ran
/// plan zero.
#[test]
fn shard_counts_at_the_edges() {
    for height in family::HEIGHT_MENU {
        let h = height as u64;
        for (occupancy, want) in [(0, 0), (1, 1), (h, 1), (h + 1, 2), (3 * h + 1, 4)] {
            let plan = plan_shards(&profile(occupancy), &config(height));
            assert_eq!(
                plan,
                ShardPlan {
                    shards: vec![
                        (family::ADD_SUB_LUI_AUIPC, want),
                        (family::JUMP_BRANCH_SLT, 0),
                        (family::INIT_TEARDOWN, 0),
                        (family::ZERO_WINDOWS, 0),
                    ]
                },
                "occupancy {occupancy} at height {height}"
            );
        }
    }
}

/// The largest occupancy the 38-bit clock allows, at the smallest height,
/// still fits a `u32` count.
#[test]
fn the_whole_clock_at_the_smallest_height() {
    let plan = plan_shards(&profile(1 << 36), &config(1 << 16));
    assert_eq!(plan.shards[0], (family::ADD_SUB_LUI_AUIPC, 1 << 20));
}

#[test]
#[should_panic(expected = "not the config's families")]
fn a_profile_of_other_families_is_refused() {
    let mut p = profile(1);
    p.counts.remove(1);
    plan_shards(&p, &config(1 << 16));
}

// ---------------------------------------------------------------------------
// Whole calls: `RX_ARITH` and `RX_CHAL`
// ---------------------------------------------------------------------------

/// `RX_RUN`'s four families, `RX_ARITH` and `RX_CHAL` at `height`.
fn rx_config(height: u32) -> VmConfig {
    VmConfig {
        families: vec![
            (family::RX_IO, 1 << 16),
            (family::RX_ARITH, height),
            (family::RX_CHAL, height),
            (family::RX_ROUNDS, 1 << 16),
        ],
        bytecode_size_words: family::DEFAULT_BYTECODE_SIZE_WORDS,
    }
}

/// A profile of [`rx_config`]'s families whose `RX_ARITH` and `RX_CHAL`
/// calls are `calls`, each family's count their sum.
fn rx_profile(calls: &[u64]) -> CycleProfile {
    let rows = calls.iter().sum();
    CycleProfile {
        counts: vec![
            (family::RX_IO, 0),
            (family::RX_ARITH, rows),
            (family::RX_CHAL, rows),
            (family::RX_ROUNDS, 0),
        ],
        whole_calls: vec![
            (family::RX_ARITH, calls.to_vec()),
            (family::RX_CHAL, calls.to_vec()),
        ],
    }
}

/// A whole-call family plans the shards its calls fill, each pushed whole
/// after a short flush where it would not fit, not `⌈rows/h⌉`, which it never
/// falls below and passes where the short flushes leave room no later call
/// takes. A call of exactly `h` fits, and after a short flush fills a shard
/// itself: two shards from one call. A call with no entries moves nothing.
#[test]
fn whole_calls_plan_by_their_flushes_not_by_rows() {
    for height in [1u32 << 16, 1 << 18, 1 << 20] {
        let h = height as u64;
        let over = h / 2 + 1;
        // Each call list, the shards it is cut into, and `⌈rows/h⌉`.
        let cases: [(Vec<u64>, Vec<u64>, u64); 11] = [
            (vec![], vec![], 0),
            (vec![0], vec![], 0),
            (vec![1], vec![1], 1),
            (vec![h], vec![h], 1),
            (vec![h - 1, 1], vec![h], 1),
            (vec![2, 0, 3, h - 5, 1], vec![h, 1], 2),
            (vec![h - 1, 2], vec![h - 1, 2], 2),
            (vec![1, h], vec![1, h], 2),
            (vec![h, 1], vec![h, 1], 2),
            (vec![over, over, over], vec![over, over, over], 2),
            (vec![3, h, 5, h - 5, 1], vec![3, h, h, 1], 3),
        ];
        for (calls, shards, rows) in cases {
            let cut = whole_call_shards(calls.iter().copied(), h);
            assert_eq!(cut, shards, "{calls:?} at {h}");
            assert_eq!(
                calls.iter().sum::<u64>().div_ceil(h),
                rows,
                "{calls:?} at {h}"
            );
            let n = shards.len() as u32;
            assert_eq!(
                plan_shards(&rx_profile(&calls), &rx_config(height)),
                ShardPlan {
                    shards: vec![
                        (family::RX_IO, 0),
                        (family::RX_ARITH, n),
                        (family::RX_CHAL, n),
                        (family::RX_ROUNDS, 0),
                    ]
                },
                "{calls:?} at {h}"
            );
        }
    }
}

/// A call above a shard has no plan: the executor refuses it, so a profile
/// holding one is a caller error.
#[test]
#[should_panic(expected = "a call of 65537 entries, above the 65536 a shard holds")]
fn a_call_above_a_shard_has_no_plan() {
    let h = 1u64 << 16;
    plan_shards(&rx_profile(&[1, h + 1]), &rx_config(1 << 16));
}

/// A profile whose calls are not its whole-call family's count, or which
/// keeps no calls for such a family of the config, is another execution's.
#[test]
fn a_profile_whose_calls_are_not_its_counts_is_refused() {
    let refused = |profile: CycleProfile, want: &str| {
        let e = std::panic::catch_unwind(|| plan_shards(&profile, &rx_config(1 << 16)))
            .expect_err("plan_shards refuses the profile");
        let e = e
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_else(|| e.downcast_ref::<&str>().expect("a message").to_string());
        assert!(e.contains(want), "expected '{want}': {e}");
    };
    let mut p = rx_profile(&[3, 4]);
    p.counts[1].1 += 1;
    refused(p, "calls are not its count");
    let mut p = rx_profile(&[3, 4]);
    p.whole_calls.pop();
    refused(p, "not the config's whole-call families");
    // No whole-call family in the config: no calls may be kept.
    let mut p = profile(1);
    p.whole_calls = vec![(family::RX_ARITH, vec![1])];
    let e = std::panic::catch_unwind(|| plan_shards(&p, &config(1 << 16)));
    assert!(
        e.is_err(),
        "a profile keeping calls of a family the config lacks"
    );
}

/// An archived whole-call buffer is cut where the executor flushed: shard
/// `i` is the calls the plan puts in it, an entry's cycle naming its call,
/// never `[i·h, (i + 1)·h)`; past the last shard the cut is empty. A family
/// that may straddle, `RX_ROUNDS`, is still cut at `h` over its rows an
/// entry.
#[test]
fn an_archived_whole_call_buffer_is_cut_by_its_calls() {
    let height = 1u32 << 16;
    let h = height as u64;
    // Calls at cycles 10 to 14 of 3, h, 5, h − 5 and 1 entries; each entry
    // carries its place in the buffer.
    let calls: [(u64, u64); 5] = [(10, 3), (11, h), (12, 5), (13, h - 5), (14, 1)];
    let buffer = |family| {
        let mut t = DelegationTrace::new(family, height, 0);
        let width = program::delegation_carry(family);
        let mut e = 0u64;
        for (cycle, n) in calls {
            for _ in 0..n {
                let mut carry = vec![0; width];
                carry[0] = e;
                t.push(cycle, 0, &[], &carry);
                e += 1;
            }
        }
        t
    };
    let arith = buffer(family::RX_ARITH);
    assert_eq!(
        arith.calls().collect::<Vec<_>>(),
        calls.map(|(_, n)| n).to_vec()
    );
    // Shard by shard: its first entry, its length and the cycles it holds.
    let want: [(u64, u64, Vec<u64>); 5] = [
        (0, 3, vec![10]),
        (3, h, vec![11]),
        (3 + h, h, vec![12, 13]),
        (3 + 2 * h, 1, vec![14]),
        (3 + 2 * h + 1, 0, vec![]),
    ];
    for (index, (first, len, cycles)) in want.into_iter().enumerate() {
        let shard = FrameSlice::shard(&arith, index as u32, height as usize);
        assert_eq!(shard.len() as u64, len, "shard {index}");
        let mut held = shard.cycles().to_vec();
        held.dedup();
        assert_eq!(held, cycles, "shard {index}");
        if len > 0 {
            assert_eq!(shard.carry(0)[0], first, "shard {index}");
        }
    }
    assert_eq!(whole_call_shards(arith.calls(), h).len(), 4);

    // `RX_ROUNDS`, 16 rows an entry: `h/16` entries a shard, calls or not.
    let rounds = buffer(family::RX_ROUNDS);
    let per = h / 16;
    for index in 0..3 {
        let shard = FrameSlice::shard(&rounds, index, height as usize);
        assert_eq!(shard.len() as u64, per, "RX_ROUNDS shard {index}");
        assert_eq!(
            shard.carry(0)[0],
            index as u64 * per,
            "RX_ROUNDS shard {index}"
        );
    }
}
