//! A synthetic statement for the core's own suites: a key whose circuits are
//! the protocol's and whose identity is consistent, a statement shaped to it,
//! and blocks of shell proofs over it, cut into any batches. Nothing here is
//! proved: the suites that use it test what the core decides before and
//! around a proof. Every commitment is of its columns' shape and commits
//! nothing — all lanes zero — and every opening is empty.

#![allow(dead_code)]

use constants::family;
use constraints::family_circuit;
use field::{Fp, Fp2};
use gkr_verify::{BoundaryFinals, GkrProof};
use verifier_core::{
    global_commit, identity_digest, opening_shape, BlockProof, Commitment, OpeningBatch,
    PublicInputs, Setup, ShardProof, VerifyingKey, VmConfig, TRIVIAL_TS_WINDOW,
};

pub const ADD: u32 = family::ADD_SUB_LUI_AUIPC;
pub const JBS: u32 = family::JUMP_BRANCH_SLT;
pub const INIT: u32 = family::INIT_TEARDOWN;
pub const ZERO: u32 = family::ZERO_WINDOWS;
pub const PIN: u32 = family::PUBLIC_INPUT;
pub const POUT: u32 = family::PUBLIC_OUTPUT;
pub const ADV: u32 = family::ADVICE_WINDOWS;
/// The two public value families' pinned height, and the vars of their
/// circuits (`docs/spec/public-values.md` §2).
pub const PUB_VARS: u32 = family::PUBLIC_WINDOW_HEIGHT.trailing_zeros();

/// The public and advice window families, which are in **every** `VmConfig`
/// (`docs/spec/public-values.md` §4), at the heights the window rules require.
pub fn window_families(height: u32) -> Vec<(u32, u32)> {
    vec![
        (PIN, family::PUBLIC_WINDOW_HEIGHT),
        (POUT, family::PUBLIC_WINDOW_HEIGHT),
        (ADV, height),
    ]
}

/// Their circuits, in the same order.
pub fn window_circuits(height: u32) -> Vec<constraints::FamilyCircuit> {
    vec![
        family_circuit(PIN, PUB_VARS).unwrap(),
        family_circuit(POUT, PUB_VARS).unwrap(),
        family_circuit(ADV, height.trailing_zeros()).unwrap(),
    ]
}

pub fn config() -> VmConfig {
    let mut families = vec![(ADD, 1 << 20), (INIT, 1 << 16), (ZERO, 1 << 16)];
    families.extend(window_families(1 << 16));
    VmConfig {
        families,
        bytecode_size_words: 1 << 20,
    }
}

/// A commitment of group `g` — 0, 1, 2 for `M`, `W`, `S` — of `circuit`'s
/// columns' shape, every lane zero.
pub fn zeros(circuit: &constraints::FamilyCircuit, g: usize) -> Commitment {
    let columns = verifier_core::committed_groups(&circuit.artifact)[g];
    let (slices, len) = opening_shape(&circuit.artifact).commitment_shape(columns);
    Commitment(vec![vec![Fp::ZERO; len]; slices])
}

/// A memory commitment of `family`'s shape at `2^vars` rows.
pub fn memory_zeros(family: u32, vars: u32) -> Commitment {
    zeros(&family_circuit(family, vars).unwrap(), 0)
}

/// The key over `config`, its circuits the registry's at those heights. Its
/// setup is empty: no shard here reaches an opening.
fn key_over(config: VmConfig) -> VerifyingKey {
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|(f, h)| family_circuit(*f, h.trailing_zeros()).unwrap())
        .collect();
    let setup_commitments: Vec<Commitment> = circuits.iter().map(|c| zeros(c, 2)).collect();
    VerifyingKey {
        code_version: family::CODE_VERSION,
        entry_pc: 0x1_0000,
        identity: identity_digest(
            family::CODE_VERSION,
            &config,
            0x1_0000,
            &setup_commitments,
            &circuits,
        ),
        config,
        setup_commitments,
        circuits,
        pcs: Setup::default(),
    }
}

pub fn vk() -> VerifyingKey {
    key_over(config())
}

/// `vk`'s shape with `JUMP_BRANCH_SLT` beside add/sub.
pub fn jbs_vk() -> VerifyingKey {
    let mut families = vec![
        (ADD, 1 << 20),
        (JBS, 1 << 20),
        (INIT, 1 << 16),
        (ZERO, 1 << 16),
    ];
    families.extend(window_families(1 << 16));
    key_over(VmConfig {
        families,
        bytecode_size_words: 1 << 20,
    })
}

/// A statement shaped to [`jbs_vk`]: one shard of each of its three families
/// that run.
pub fn jbs_statement() -> PublicInputs {
    let mut s = statement();
    // One add/sub, one jump, one init, no zero window, then the public pair
    // and advice.
    s.shard_counts = vec![1, 1, 1, 0, 1, 1, 0];
    // The jump shard after the add/sub one, before the public pair.
    s.order = vec![INIT, ADD, JBS, PIN, POUT];
    let commitments = s.memory_commitments.split_off(2);
    s.memory_commitments.push(memory_zeros(JBS, 20));
    s.memory_commitments.extend(commitments);
    s
}

/// The finals of a run that exits with `status`: x10 last written with it.
pub fn finals(status: u32) -> BoundaryFinals {
    let mut b = BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 4 * 30,
        reg_values: [0; 31],
    };
    b.reg_ts[10] = 4 * 30 + 3;
    b.reg_values[9] = status.into();
    b
}

/// One `INIT_TEARDOWN` shard, one `ADD_SUB_LUI_AUIPC` shard and the two public
/// windows', in statement order. Its run exits 0, the only status a statement
/// can have past step 0. Any interleaving is a statement
/// (`docs/spec/proof.md` §1.2): this one leads with the init window's.
pub fn statement() -> PublicInputs {
    PublicInputs {
        input: vec![1, 2, 3],
        output: vec![],
        exit_status: 0,
        // One add/sub shard, one init shard, no zero window, then the window
        // families: one public input, one journal, no advice window.
        shard_counts: vec![1, 1, 0, 1, 1, 0],
        order: vec![INIT, ADD, PIN, POUT],
        windows: vec![],
        boundary: finals(0),
        memory_commitments: vec![
            memory_zeros(INIT, 16),
            memory_zeros(ADD, 20),
            memory_zeros(PIN, PUB_VARS),
            memory_zeros(POUT, PUB_VARS),
        ],
    }
}

/// Position `i`'s root pair in the synthetic blocks: `[2i + 1, 2i + 2]`.
pub fn root(i: u64) -> [Fp2; 2] {
    [
        Fp2::from(Fp::from_u64(2 * i + 1)),
        Fp2::from(Fp::from_u64(2 * i + 2)),
    ]
}

/// `proof` with its two root outputs, its first two, set to `roots`.
pub fn with_roots(mut proof: ShardProof, roots: [Fp2; 2]) -> ShardProof {
    proof.outputs[0] = roots[0];
    proof.outputs[1] = roots[1];
    proof
}

/// A proof of the `ADD_SUB_LUI_AUIPC` shard with the right digest and the
/// right output width, and no transitions at all. The width is read off the
/// key's own circuit, not written down here, so an honest shell keeps the
/// circuit's shape whatever the family's layout.
pub fn shell(vk: &VerifyingKey, public: &PublicInputs) -> ShardProof {
    let circuit = vk.circuit(ADD).expect("the add/sub circuit");
    let outputs = circuit.artifact.outputs.len();
    ShardProof {
        family: ADD,
        shard_index: 0,
        ts_window: TRIVIAL_TS_WINDOW,
        global_digest: global_commit(vk, public, 0).digest,
        witness_commitment: zeros(circuit, 1),
        outputs: vec![Fp2::ZERO; outputs],
        gkr: GkrProof { layers: vec![] },
    }
}

/// The batch `[start, end)` with an empty opening.
pub fn batch(start: u32, end: u32) -> OpeningBatch {
    OpeningBatch {
        start,
        end,
        opening: Default::default(),
    }
}

/// One batch per range, in order, each with an empty opening.
pub fn batches(ranges: &[[u32; 2]]) -> Vec<OpeningBatch> {
    ranges.iter().map(|&[a, b]| batch(a, b)).collect()
}

/// A block of [`statement`]: its four shards' shells in statement order —
/// `INIT_TEARDOWN`'s, `ADD_SUB_LUI_AUIPC`'s with a plausible window, and the
/// two public windows' — position `i`'s roots [`root`]`(i)` save the public
/// pair's, `root(3)` and `root(4)`, cut into the batches `ranges`, whether or
/// not they partition the shards.
pub fn block(ranges: &[[u32; 2]]) -> BlockProof {
    let vk = vk();
    let public = statement();
    let mut init = shell(&vk, &public);
    init.family = INIT;
    init.outputs = vec![Fp2::ZERO; 2];
    let mut add = shell(&vk, &public);
    add.ts_window = [4, 400];
    // The two public value shards, which every statement has
    // (`docs/spec/public-values.md` §4). Neither is cycle-owning, so each
    // carries the trivial window like the init family's.
    let mut input = shell(&vk, &public);
    input.family = PIN;
    input.outputs = vec![Fp2::ZERO; 2];
    let mut journal = input.clone();
    journal.family = POUT;
    BlockProof {
        config: vk.config.clone(),
        statement: public,
        shards: vec![
            with_roots(init, root(0)),
            with_roots(add, root(1)),
            with_roots(input, root(3)),
            with_roots(journal, root(4)),
        ],
        openings: batches(ranges),
    }
}

/// [`block`] with every count 0, so of no shard, cut into `ranges`: a block
/// no statement the window rules admit has, which only its shape reads.
pub fn shardless_block(ranges: &[[u32; 2]]) -> BlockProof {
    let mut b = block(ranges);
    b.statement.shard_counts = vec![0; b.config.families.len()];
    b.statement.order.clear();
    b.statement.memory_commitments.clear();
    b.shards.clear();
    b
}

/// A statement of [`vk`]'s shape with `adds` add/sub shards, the init window's
/// and the two public windows' — `adds + 3` shards — and a block of their
/// shells cut into `ranges`. The add/sub shards' windows are consecutive, so
/// the block keeps the window rule.
pub fn wide_block(adds: u32, ranges: &[[u32; 2]]) -> BlockProof {
    let vk = vk();
    let mut public = statement();
    public.shard_counts[0] = adds;
    public.order = [INIT]
        .into_iter()
        .chain((0..adds).map(|_| ADD))
        .chain([PIN, POUT])
        .collect();
    public.memory_commitments = [memory_zeros(INIT, 16)]
        .into_iter()
        .chain((0..adds).map(|_| memory_zeros(ADD, 20)))
        .chain([memory_zeros(PIN, PUB_VARS), memory_zeros(POUT, PUB_VARS)])
        .collect();
    let digest = global_commit(&vk, &public, 0).digest;
    let shards = verifier_core::statement_shards(&vk.config, &public)
        .into_iter()
        .enumerate()
        .map(|(i, (family, shard_index))| {
            let circuit = vk.circuit(family).expect("a config family's circuit");
            let mut outputs = vec![Fp2::ZERO; circuit.artifact.outputs.len()];
            outputs[..2].copy_from_slice(&root(i as u64));
            ShardProof {
                family,
                shard_index,
                ts_window: if family == ADD {
                    [8 * shard_index as u64 + 4, 8 * shard_index as u64 + 8]
                } else {
                    TRIVIAL_TS_WINDOW
                },
                global_digest: digest,
                witness_commitment: zeros(circuit, 1),
                outputs,
                gkr: GkrProof { layers: vec![] },
            }
        })
        .collect();
    BlockProof {
        config: vk.config.clone(),
        statement: public,
        shards,
        openings: batches(ranges),
    }
}

/// [`vk`]'s families with add/sub at `2^22`: a key whose statements reach the
/// row cap (`docs/spec/proof.md` §1.1) at about a thousand shards.
pub fn tall_vk() -> VerifyingKey {
    let mut config = config();
    assert_eq!(config.families[0].0, ADD);
    config.families[0].1 = 1 << 22;
    key_over(config)
}

/// A block under [`tall_vk`]: 1,023 add/sub shards at `2^22`, the init
/// window's, the two public windows' and `advice` advice windows at `2^16`,
/// their shells cut into batches of at most `MAX_BATCH_SHARDS`.
///
/// The window rules hold every statement to `2^13` rows past a multiple of
/// `2^16`: its two public shards are at `2^12` and every other shard at
/// `2^16` or more. So 62 advice windows give `2^32 − 2^16 + 2^13` rows, the
/// most below the cap such a statement can have, and 63 give `2^32 + 2^13`,
/// the least above it.
pub fn tall_block(advice: u32) -> BlockProof {
    let vk = tall_vk();
    let adds = 1023u32;
    let mut public = statement();
    // Config order: add/sub, init, zero windows, the public pair, advice.
    public.shard_counts = vec![adds, 1, 0, 1, 1, advice];
    public.order = [INIT]
        .into_iter()
        .chain((0..adds).map(|_| ADD))
        .chain([PIN, POUT])
        .chain((0..advice).map(|_| ADV))
        .collect();
    let add = memory_zeros(ADD, 22);
    let adv = memory_zeros(ADV, 16);
    public.memory_commitments = [memory_zeros(INIT, 16)]
        .into_iter()
        .chain((0..adds).map(|_| add.clone()))
        .chain([memory_zeros(PIN, PUB_VARS), memory_zeros(POUT, PUB_VARS)])
        .chain((0..advice).map(|_| adv.clone()))
        .collect();
    let n = public.memory_commitments.len() as u32;
    let digest = global_commit(&vk, &public, 0).digest;
    let shards = verifier_core::statement_shards(&vk.config, &public)
        .into_iter()
        .enumerate()
        .map(|(i, (family, shard_index))| {
            let circuit = vk.circuit(family).expect("a config family's circuit");
            let mut outputs = vec![Fp2::ZERO; circuit.artifact.outputs.len()];
            outputs[..2].copy_from_slice(&root(i as u64));
            ShardProof {
                family,
                shard_index,
                ts_window: TRIVIAL_TS_WINDOW,
                global_digest: digest,
                witness_commitment: zeros(circuit, 1),
                outputs,
                gkr: GkrProof { layers: vec![] },
            }
        })
        .collect();
    let most = verifier_core::MAX_BATCH_SHARDS;
    let ranges: Vec<[u32; 2]> = (0..n)
        .step_by(most as usize)
        .map(|a| [a, (a + most).min(n)])
        .collect();
    BlockProof {
        config: vk.config.clone(),
        statement: public,
        shards,
        openings: batches(&ranges),
    }
}
