//! The transcript-tape validator: the global commit phase's absorb sequence,
//! rendered, and the pre-fork order it must be.
//!
//! [`tape`] turns a `Transcript`'s event log into one line per message. The log
//! records a message's **tag and payload length**, never its values
//! (`crates/transcript`), so a tape is a statement about the *script* a
//! transcript ran, which is exactly what the order is about.
//!
//! [`expected_global_tape`] writes that order out from the statement's shape
//! alone — the family count and the window list — **sharing no code with
//! `verifier_core::global_commit`**, which is the point: the laws are enforced
//! twice by independent code, and so is this order. Every message's position
//! and length is written out here.
//!
//! [`check_global_tape`] runs the real phase and diffs the two, naming the
//! first line that differs.
//!
//! The order is `docs/spec/proof.md` §2's, G1 to G9, with every statement
//! shard's memory commitment between G6 and G7.

use constants::transcript_tags as tags;
use transcript::TranscriptEvent;
use verifier_core::{global_commit, opening_shape, statement_shards, PublicInputs, VerifyingKey};

/// `tag`'s name, or `"?"` for a number no tag has. `constants` holds the
/// table and no logic, so the lookup is here.
fn tag_name(tag: u64) -> &'static str {
    match tag.checked_sub(1).and_then(|i| tags::NAMES.get(i as usize)) {
        Some(name) => name,
        None => "?",
    }
}

/// One line per event, in order: `absorb <TAG> <n>` for a message of `n`
/// payload lanes — the scalar count, two per `Fp2` element, or the 7-byte
/// chunk count of a bytes message — and `squeeze <TAG>` for a challenge.
pub fn tape(events: &[TranscriptEvent]) -> Vec<String> {
    events
        .iter()
        .map(|e| match e {
            TranscriptEvent::Absorb { tag, n } => {
                format!("absorb {} {n}", tag_name(*tag))
            }
            TranscriptEvent::Challenge { tag } => format!("squeeze {}", tag_name(*tag)),
        })
        .collect()
}

/// The tape the global commit phase actually runs over `vk` and `statement`
/// at `layer`: the same at every layer, whose value G1 carries and the log
/// does not.
///
/// `statement` must be one `vk` describes — one shard count per config family
/// — and `layer` at most 256, as `global_commit`'s contract requires; anything
/// else panics there.
pub fn global_tape(vk: &VerifyingKey, statement: &PublicInputs, layer: u32) -> Vec<String> {
    let global = global_commit(vk, statement, layer);
    tape(global.transcript.event_log())
}

/// The tape the pre-fork order requires, written from the statement's
/// shape: G1 to G9 of `docs/spec/proof.md` §2.
///
/// | # | line |
/// | --- | --- |
/// | G1 | `absorb PROTOCOL_SUITE 2` — the suite tag, the version and the layer its payload |
/// | G2 | `absorb VM_CONFIG 2k+1` — `k` family ids, `k` heights, the bytecode ceiling |
/// | G3 | `absorb SHARD_COUNTS k` — one per family, a detached-in-this-run family's 0 included |
/// | G4 | retired: the window ids are G6a's |
/// | G5 | `absorb PROGRAM_IDENTITY 8` — the identity, a digest of 8 lanes |
/// | G6 | `absorb PUBLIC_INPUTS 8` — the I/O digest's 8 lanes |
/// | G6a | per statement position, in statement order: `absorb SHARD_POSITION 2` — its family and its window — then `absorb MEMORY_COMMITMENT n`, `n` its family's `M` commitment's lanes |
/// | G7 | `absorb MEMORY_BOUNDARY 95` |
/// | G8 | `squeeze MEMORY_CHALLENGE` ×5 |
/// | G9 | `squeeze GLOBAL_STATE_DIGEST` |
pub fn expected_global_tape(vk: &VerifyingKey, statement: &PublicInputs) -> Vec<String> {
    let name = |tag: u64| tag_name(tag);
    let mut lines = Vec::new();
    let mut absorb = |tag: u64, n: usize| lines.push(format!("absorb {} {n}", name(tag)));
    let k = vk.config.families.len();
    // `[PROTOCOL_VERSION, layer]`: two lanes, whatever the layer.
    absorb(tags::PROTOCOL_SUITE, 2);
    absorb(tags::VM_CONFIG, 2 * k + 1);
    absorb(tags::SHARD_COUNTS, k);
    // A digest is the sponge's whole rate, 8 lanes.
    absorb(tags::PROGRAM_IDENTITY, 8);
    absorb(tags::PUBLIC_INPUTS, 8);
    // A commitment's lanes are its shape's: one payload per slice, each of its
    // root level's length. The root level is a search over block lengths, so
    // it is found once a family, at the family's first shard.
    let mut lanes: Vec<(u32, usize)> = Vec::new();
    for (family, _) in statement_shards(&vk.config, statement) {
        let at = match lanes.iter().position(|(f, _)| *f == family) {
            Some(at) => at,
            None => {
                let artifact = &vk
                    .circuit(family)
                    .expect("a config family's circuit")
                    .artifact;
                let (slices, len) = opening_shape(artifact).commitment_shape(artifact.memory.len());
                lanes.push((family, slices * len));
                lanes.len() - 1
            }
        };
        absorb(tags::SHARD_POSITION, 2);
        absorb(tags::MEMORY_COMMITMENT, lanes[at].1);
    }
    // `docs/spec/memory.md` §4.1's 95 scalars, then §1's five challenges.
    absorb(tags::MEMORY_BOUNDARY, 95);
    for _ in 0..5 {
        lines.push(format!("squeeze {}", name(tags::MEMORY_CHALLENGE)));
    }
    lines.push(format!("squeeze {}", name(tags::GLOBAL_STATE_DIGEST)));
    lines
}

/// The global commit phase's tape at `layer`, or the first line at which it
/// leaves the pre-fork order.
///
/// This does **not** check the values absorbed — the event log carries none —
/// so it is a check on the script, not on the statement, and is the same at
/// every layer. What binds the values is that the same `global_commit`
/// produces the digest every shard is seeded with (`docs/spec/proof.md` §2).
pub fn check_global_tape(
    vk: &VerifyingKey,
    statement: &PublicInputs,
    layer: u32,
) -> Result<Vec<String>, String> {
    let actual = global_tape(vk, statement, layer);
    let expected = expected_global_tape(vk, statement);
    for (i, (got, want)) in actual.iter().zip(&expected).enumerate() {
        if got != want {
            return Err(format!(
                "the global commit phase's tape leaves the pre-fork order at line \
                 {}: `{got}`, where the order has `{want}`",
                i + 1
            ));
        }
    }
    if actual.len() != expected.len() {
        return Err(format!(
            "the global commit phase's tape is {} lines, where the pre-fork order \
             has {}",
            actual.len(),
            expected.len()
        ));
    }
    Ok(actual)
}
