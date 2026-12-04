//! The proving debug log, `docs/tools.md` §3. The whole file is behind
//! the feature, so a default `cargo test --workspace` compiles none of it; CI
//! runs it a second time with `--features debug-info`.
//!
//! The log's own unit tests — the level parser, the family filter, the report
//! builders — live in `src/debug.rs` beside what they test, and CI runs
//! `--features debug-info --lib` for them. What belongs *here* is the property
//! no unit test can reach: the feature **changes no proof byte**, which is
//! `#[ignore]`d with the other proving suites because the only honest way to
//! show it is to prove one statement twice.
#![cfg(feature = "debug-info")]

use prover::debug::{circuit, Level};

mod common;

/// The levels are ordered, and `off` is below everything: the one property every
/// `dlog!` site depends on.
#[test]
fn the_levels_are_ordered_with_off_at_the_bottom() {
    assert!(Level::Off < Level::Phase);
    assert!(Level::Phase < Level::Detail);
    assert!(Level::Detail < Level::Deep);
}

/// A registered family's circuit inventory is the line every later `layer=` is
/// read against, so it has to carry the layer count and the channels. Built from
/// the registry rather than a fixture, because the numbers only mean anything if
/// they are the real circuit's.
#[test]
fn a_circuit_inventory_carries_what_a_later_failure_is_read_against() {
    let height: u32 = 1 << 20;
    // MUL_DIV reads all four channels, a range table and the generic one among
    // them.
    let c = constraints::family_circuit(constants::family::MUL_DIV, height.trailing_zeros())
        .expect("MUL_DIV is registered at 2^20");
    let text = circuit(&c, height);
    assert!(text.contains("h=2^20"), "{text}");
    assert!(
        text.contains(&format!("layers={}", c.artifact.depth())),
        "{text}"
    );
    assert!(
        text.contains("range16(16)"),
        "MUL_DIV carries RANGE16: {text}"
    );
    assert!(text.contains("generic=true"), "{text}");
    // Widths, so a shard whose fill wrote nothing is legible against them.
    for key in ["M=", "W=", "S=", "V=", "committed=", "gates=", "outputs="] {
        assert!(text.contains(key), "{key} missing from {text}");
    }
}

/// **The feature changes no proof byte.** The add/sub statement proved twice in
/// the one build, once with `APOGEE_DEBUG=off` and once at `deep` — which runs
/// `gkr::self_check` over every shard and scans every frame — and the two blocks
/// compared on the wire. This is the property that makes it safe to build the
/// prover with the feature on and believe the result.
///
/// `set_var` is sound here on edition 2021 and this is the only test in the
/// binary that touches the environment, so the two runs cannot race a reader.
///
/// `#[ignore]`d: it proves the add/sub statement twice, about 3.9 GB a time,
/// and the `deep` run adds a self-check pass per shard.
#[test]
#[ignore]
fn a_logged_block_is_the_block_the_prover_makes() {
    let setup = common::setup();
    let io = common::empty_io();

    let block = || {
        let mut batches = prover::Collect::default();
        let summary =
            prover::prove_block_streaming(&setup, &io, 1, common::IN_FLIGHT, &mut batches, 0)
                .expect("the block");
        batches.into_block(&summary)
    };
    std::env::set_var(prover::debug::VAR, "off");
    let silent = block();

    std::env::set_var(prover::debug::VAR, "deep");
    let logged = block();
    std::env::remove_var(prover::debug::VAR);

    assert_eq!(
        silent.to_bytes(),
        logged.to_bytes(),
        "the logged block is the silent one, byte for byte: the log reads and never writes"
    );
}
