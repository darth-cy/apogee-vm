//! The boundary states (`docs/spec/proof.md` §10.1, `docs/spec/streaming.md`
//! §2): the global sponge and the cursor at each batch's first position and
//! at the statement's end, recorded in the one pass the global transcript
//! makes over the positions. Each is held here to a recomputation from
//! scratch — the transcript replayed by hand to the position, the cursor
//! counted off the order — at a batch that is not the first, under an order
//! that interleaves the families. Light: no proof.

mod common;

use common::{memory_zeros, vk, ADD, INIT, PIN, POUT, PUB_VARS, ZERO};
use constants::recursion::seal as kind;
use constants::{family, transcript_tags as tags};
use field::Fp;
use transcript::{io_digest_in, Suite, Transcript};
use verifier_core::{
    absorb_commitment, absorb_statement_descriptor, check_memory_windows, check_order,
    global_commit, global_commit_bounded, position_window, runs_of, seal, statement_shards,
    BoundaryState, Cursor, GlobalSponge, PublicInputs, VerifyingKey,
};

/// The synthetic key's statement with three add/sub shards and two zero
/// windows, 5 and 9, interleaved with the window shards: execution order is
/// any order the occurrence rule admits (`docs/spec/proof.md` §1.2).
fn interleaved() -> PublicInputs {
    let mut s = common::statement();
    // Config order: ADD, INIT, ZERO, PIN, POUT, ADV.
    s.shard_counts = vec![3, 1, 2, 1, 1, 0];
    s.windows = vec![5, 9];
    s.order = vec![ADD, ZERO, ADD, INIT, ZERO, PIN, ADD, POUT];
    s.memory_commitments = s
        .order
        .iter()
        .map(|&f| match f {
            ADD => memory_zeros(ADD, 20),
            PIN | POUT => memory_zeros(f, PUB_VARS),
            _ => memory_zeros(f, 16),
        })
        .collect();
    s
}

/// `g_p`, replayed by hand from a fresh sponge under the layer's suite: G1,
/// G2–G3, G5, G6, then G6a for positions `0 … p − 1` — and nothing of the
/// statement's after.
fn sponge_at(vk: &VerifyingKey, public: &PublicInputs, layer: u32, p: usize) -> GlobalSponge {
    let mut t = Transcript::of(Suite::at(layer));
    t.append_scalars(
        tags::PROTOCOL_SUITE,
        &[
            Fp::from_u64(constants::PROTOCOL_VERSION.into()),
            Fp::from_u64(layer.into()),
        ],
    );
    absorb_statement_descriptor(&mut t, &vk.config, &public.shard_counts);
    t.append_scalars(tags::PROGRAM_IDENTITY, &vk.identity.0);
    t.append_scalars(
        tags::PUBLIC_INPUTS,
        &io_digest_in(Suite::at(layer), &public.input, &public.output),
    );
    let shards = statement_shards(&vk.config, public);
    for (&(f, i), c) in shards.iter().zip(&public.memory_commitments).take(p) {
        let w = position_window(&vk.config, &public.windows, f, i);
        t.append_scalars(
            tags::SHARD_POSITION,
            &[Fp::from_u64(f.into()), Fp::from_u64(w.into())],
        );
        absorb_commitment(&mut t, tags::MEMORY_COMMITMENT, c);
    }
    GlobalSponge::of(&t.snapshot())
}

/// The cursor at `p`, counted off the order: each family id's positions
/// before `p`, and the window of the last `ZERO_WINDOWS` one, 0 before any.
fn cursor_at(public: &PublicInputs, p: usize) -> Cursor {
    let mut counts = [0u32; family::COUNT as usize];
    let mut last_zero = 0;
    let mut zeros = 0;
    for &f in &public.order[..p] {
        counts[f as usize] += 1;
        if f == ZERO {
            last_zero = public.windows[zeros];
            zeros += 1;
        }
    }
    Cursor { counts, last_zero }
}

/// The boundary state at `p`, recomputed from scratch.
fn recomputed(vk: &VerifyingKey, public: &PublicInputs, layer: u32, p: usize) -> BoundaryState {
    let cursor = cursor_at(public, p);
    BoundaryState {
        position: p as u32,
        global: sponge_at(vk, public, layer, p),
        cursor,
        seal: seal(kind::CURSOR, &cursor.lanes()),
    }
}

/// **Every batch's boundary state is the recomputation's**, in one pass: at
/// `K` of 1, 3, 7, 8 and 9 — the eight positions `K + 1`, `K` and `K − 1`
/// at the last three — each batch's first position — a nonfirst batch's
/// among them, mid-statement, past a zero window — and at the statement's
/// end, `z_n` the last zero window's id; and the pass's challenges and digest
/// are `global_commit`'s, at layers 0, 7 and 256, the last's sponge P2BN254's.
#[test]
fn every_batch_boundary_state_is_a_recomputation_of_it() {
    let key = vk();
    let public = interleaved();
    assert_eq!(
        check_order(&key.config, &public.shard_counts, &public.order),
        Ok(())
    );
    assert_eq!(
        check_memory_windows(&key.config, &public.shard_counts, &public.windows),
        Ok(())
    );
    let n = public.order.len() as u32;
    for layer in [0, 7, 256] {
        for k in [1, 3, 7, 8, 9] {
            let (global, boundaries) = global_commit_bounded(&key, &public, layer, k);
            let plain = global_commit(&key, &public, layer);
            assert_eq!((global.memory, global.digest), (plain.memory, plain.digest));
            let runs = runs_of(n, k);
            assert_eq!(boundaries.starts.len(), runs.len(), "K = {k}");
            assert_eq!(runs.len(), n.div_ceil(k) as usize, "K = {k}");
            for (state, [a, _]) in boundaries.starts.iter().zip(&runs) {
                assert_eq!(
                    *state,
                    recomputed(&key, &public, layer, *a as usize),
                    "layer {layer}, K = {k}, the batch at {a}"
                );
            }
            assert_eq!(
                boundaries.end,
                recomputed(&key, &public, layer, n as usize),
                "layer {layer}, K = {k}, the end"
            );
        }
    }
    // The batch at 3 is past the first zero window, and the end past both.
    let (_, at3) = global_commit_bounded(&key, &public, 0, 3);
    assert_eq!(at3.starts[1].cursor.last_zero, 5);
    assert_eq!(at3.starts[1].cursor.counts[ADD as usize], 2);
    assert_eq!(at3.starts[1].cursor.counts[ZERO as usize], 1);
    assert_eq!(at3.end.cursor.last_zero, 9);
    assert_eq!(at3.end.cursor.counts[INIT as usize], 1);
    assert_eq!(at3.starts[0].cursor, Cursor::ZERO);
}

/// The cursor's seal `w_p` is `seal(CURSOR, [c_0, …, c_32, z_p])`, 34 lanes,
/// and moves with each count and with `z_p`; the cursor kind keeps it apart
/// from a seal of the same lanes of any other kind.
#[test]
fn the_cursors_seal_moves_with_every_count_and_the_last_zero_window() {
    let cursor = cursor_at(&interleaved(), 6);
    assert_eq!(cursor.lanes().len(), 34);
    let base = cursor.seal();
    assert_eq!(base, seal(kind::CURSOR, &cursor.lanes()));
    assert_ne!(base, seal(kind::KEY, &cursor.lanes()));
    for id in 0..family::COUNT as usize {
        let mut moved = cursor;
        moved.counts[id] += 1;
        assert_ne!(moved.seal(), base, "family id {id}");
    }
    let mut moved = cursor;
    moved.last_zero += 1;
    assert_ne!(moved.seal(), base, "z_p");
}
