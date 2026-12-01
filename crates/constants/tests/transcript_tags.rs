//! The transcript tags (`docs/spec/transcript.md` §4) against `NAMES`, the
//! table that names them, because each entry is a claim about a constant.

use constants::transcript_tags as tags;

/// Every tag by its constant, with its name, in number order.
const TAGS: [(u64, &str); 40] = [
    (tags::PROTOCOL_SUITE, "PROTOCOL_SUITE"),
    (tags::PUBLIC_INPUTS, "PUBLIC_INPUTS"),
    (tags::SUMCHECK_ROUND, "SUMCHECK_ROUND"),
    (tags::SUMCHECK_CHALLENGE, "SUMCHECK_CHALLENGE"),
    (tags::WITNESS_DIGEST, "WITNESS_DIGEST"),
    (tags::SUMCHECK_FINAL_EVALS, "SUMCHECK_FINAL_EVALS"),
    (tags::PUBLIC_INPUT_STREAM, "PUBLIC_INPUT_STREAM"),
    (tags::PUBLIC_OUTPUT_STREAM, "PUBLIC_OUTPUT_STREAM"),
    (tags::PROGRAM_IDENTITY, "PROGRAM_IDENTITY"),
    (tags::VM_CONFIG, "VM_CONFIG"),
    (tags::SHARD_COUNTS, "SHARD_COUNTS"),
    (tags::GKR_OUTPUTS, "GKR_OUTPUTS"),
    (tags::GKR_BATCH, "GKR_BATCH"),
    (tags::GKR_LAYER_CLAIMS, "GKR_LAYER_CLAIMS"),
    (tags::GKR_CHILD, "GKR_CHILD"),
    (tags::MEMORY_WINDOWS, "MEMORY_WINDOWS"),
    (tags::MEMORY_BOUNDARY, "MEMORY_BOUNDARY"),
    (tags::PROGRAM_ENTRY, "PROGRAM_ENTRY"),
    (tags::LOOKUP_CHALLENGE, "LOOKUP_CHALLENGE"),
    (tags::MEMORY_CHALLENGE, "MEMORY_CHALLENGE"),
    (tags::GLOBAL_STATE_DIGEST, "GLOBAL_STATE_DIGEST"),
    (tags::SHARD_SEED, "SHARD_SEED"),
    (tags::SHARD_TS_WINDOW, "SHARD_TS_WINDOW"),
    (tags::SETUP_COMMITMENT, "SETUP_COMMITMENT"),
    (tags::MEMORY_COMMITMENT, "MEMORY_COMMITMENT"),
    (tags::WITNESS_COMMITMENT, "WITNESS_COMMITMENT"),
    (tags::PCS_MESSAGE, "PCS_MESSAGE"),
    (tags::PCS_CHALLENGE, "PCS_CHALLENGE"),
    (tags::FAMILY_CIRCUIT, "FAMILY_CIRCUIT"),
    (tags::CIRCUIT_CHECK, "CIRCUIT_CHECK"),
    (tags::OPENING_BATCH, "OPENING_BATCH"),
    (tags::SHARD_DIGEST, "SHARD_DIGEST"),
    (tags::CIRCUIT_DIGEST, "CIRCUIT_DIGEST"),
    (tags::ADMITTED, "ADMITTED"),
    (tags::SHARD_RECORD, "SHARD_RECORD"),
    (tags::BLOCK_CLAIM, "BLOCK_CLAIM"),
    (tags::SEGMENT, "SEGMENT"),
    (tags::NODE_SEAL, "NODE_SEAL"),
    (tags::CLAIM_MERGE, "CLAIM_MERGE"),
    (tags::BATCH_SHAPE, "BATCH_SHAPE"),
];

/// The retired numbers: no message carries them, and none is reassigned.
const RETIRED: [u64; 2] = [13, 30];

/// `NAMES` has one entry per number from 1 to 42, the batch shape's
/// `BATCH_SHAPE` the last: each tag's own name at `tag − 1`, and `"RETIRED"`
/// at the retired numbers alone. Every number is a tag or retired, once.
#[test]
fn every_number_is_a_named_tag_or_retired() {
    assert_eq!(tags::CIRCUIT_DIGEST, 35);
    assert_eq!(tags::CLAIM_MERGE, 41);
    assert_eq!(tags::BATCH_SHAPE, 42);
    assert_eq!(tags::NAMES.len(), 42);
    assert_eq!(tags::NAMES[41], "BATCH_SHAPE");
    assert_eq!(tags::NAMES[34], "CIRCUIT_DIGEST");
    for (tag, name) in TAGS {
        assert_eq!(tags::NAMES[tag as usize - 1], name, "tag {tag}");
    }
    let retired: Vec<u64> = (1..=tags::NAMES.len() as u64)
        .filter(|t| tags::NAMES[*t as usize - 1] == "RETIRED")
        .collect();
    assert_eq!(retired, RETIRED);

    let mut numbers: Vec<u64> = TAGS.iter().map(|(t, _)| *t).chain(RETIRED).collect();
    numbers.sort_unstable();
    assert_eq!(numbers, (1..=42).collect::<Vec<u64>>());
}

/// The node's six tags, `docs/spec/transcript.md` §4: 36 to 41, after stage
/// B's `CIRCUIT_DIGEST`, in the order the page lists them.
#[test]
fn the_node_tags_are_36_to_41() {
    assert_eq!(
        [
            tags::ADMITTED,
            tags::SHARD_RECORD,
            tags::BLOCK_CLAIM,
            tags::SEGMENT,
            tags::NODE_SEAL,
            tags::CLAIM_MERGE,
        ],
        [36, 37, 38, 39, 40, 41]
    );
    assert_eq!(
        tags::NAMES[35..41],
        [
            "ADMITTED",
            "SHARD_RECORD",
            "BLOCK_CLAIM",
            "SEGMENT",
            "NODE_SEAL",
            "CLAIM_MERGE"
        ]
    );
}
