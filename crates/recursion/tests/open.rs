//! `OPEN` (`docs/spec/recursion.md` §4.2), run natively, held to
//! `verifier_core` (§6.6): on synthetic statements, the context it opens
//! carries `derive_global_phase`'s `glob` at layer 0, `identity_digest`'s
//! identity, `record_chain`'s `h_n`, the strings' digests and
//! `boundary_factors`' pair; a statement `derive_global_phase` refuses is
//! refused with its class, by a program or, for a statement whose lists the
//! walk cannot lay out, by the plan; and a walk that is not the statement's —
//! a family out of order, a count unused or overrun, a family skipped, an
//! admitted identity, a stale record or blob, a program's other variant — is
//! refused. `tests/open_recorded.rs` opens a proved statement.
//!
//! **Compiled out** until stage 4b: `OPEN`'s header walk for the join's closing (K-shard stage 3b).
#![cfg(any())]

use std::mem::discriminant;

use constants::family::{
    self, ADD_SUB_LUI_AUIPC as ADD, ADVICE_WINDOWS as ADV, INIT_TEARDOWN as INIT,
    JUMP_BRANCH_SLT as JBS, POSEIDON2, PUBLIC_INPUT as PIN, PUBLIC_OUTPUT as POUT,
    ZERO_WINDOWS as ZERO,
};
use constants::guest_memory::ADVICE_ORIGIN;
use constants::transcript_tags as tags;
use field::{Fp, Fp2};
use recursion::programs::frame::{self, Context, BASE, BLOB, LEDGER, ORDER};
use recursion::programs::open;
use recursion::programs::open::run::{open, plan, recomputed_identity, Refusal, Runner, Step};
use recursion::programs::open::{lanes, position, stage, walk, Frame, HAND_LANES};
use transcript::io_digest;
use verifier_core::node::legacy::record_chain;
use verifier_core::{
    committed_groups, derive_global_phase, identity_digest, memory_slots, opening_shape,
    statement_rows, string_digest, BoundaryFinals, Commitment, FamilyCircuit, NodeInput,
    ProgramIdentity, PublicInputs, Setup, VerifyError, VerifyingKey, VmConfig, ZERO_DIGEST,
};

/// The window families' height in every key here.
const WINDOW_HEIGHT: u32 = 1 << 16;

/// A ledger below the advice: `LEDGER_IN`, then `LEDGER_OUT`, 8 lanes each.
/// The image's addresses are D8's; any two below the advice serve.
fn frame() -> Frame {
    Frame {
        ledger: frame::ledger(ADVICE_ORIGIN - 128, ADVICE_ORIGIN - 64),
        ctx: 0,
    }
}

/// A node of layer 1 admitting `admitted`.
fn node(admitted: Vec<ProgramIdentity>) -> NodeInput {
    NodeInput { layer: 1, admitted }
}

/// A node admitting one identity no key here has.
fn input() -> NodeInput {
    node(vec![ProgramIdentity([Fp::from_u64(7); 8])])
}

/// A commitment of group `g` (`M`, `W`, `S`) of `circuit`'s shape, its lanes
/// zero.
fn zeros(circuit: &FamilyCircuit, g: usize) -> Commitment {
    let columns = committed_groups(&circuit.artifact)[g];
    let (slices, len) = opening_shape(&circuit.artifact).commitment_shape(columns);
    Commitment(vec![vec![Fp::ZERO; len]; slices])
}

/// The window families, and `executed` at their heights, ascending.
fn families(executed: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = executed.to_vec();
    out.extend([
        (INIT, WINDOW_HEIGHT),
        (ZERO, WINDOW_HEIGHT),
        (PIN, family::PUBLIC_WINDOW_HEIGHT),
        (POUT, family::PUBLIC_WINDOW_HEIGHT),
        (ADV, WINDOW_HEIGHT),
    ]);
    out.sort_unstable();
    out
}

/// The key over `families`, its circuits the registry's, its setup
/// commitments zero lanes of their shapes, its identity consistent.
fn key_of(families: Vec<(u32, u32)>) -> VerifyingKey {
    let config = VmConfig {
        families,
        bytecode_size_words: 1 << 20,
    };
    let circuits: Vec<_> = config
        .families
        .iter()
        .map(|&(f, h)| {
            config
                .circuit(f, h.trailing_zeros())
                .expect("a registered circuit")
        })
        .collect();
    let setup_commitments: Vec<_> = circuits.iter().map(|c| zeros(c, 2)).collect();
    let entry_pc = 0x1_0000;
    VerifyingKey {
        code_version: family::CODE_VERSION,
        identity: identity_digest(
            family::CODE_VERSION,
            &config,
            entry_pc,
            &setup_commitments,
            &circuits,
        ),
        entry_pc,
        config,
        setup_commitments,
        circuits,
        pcs: Setup::default(),
    }
}

/// The add/sub key of `verifier-core`'s suites.
fn key() -> VerifyingKey {
    key_of(families(&[(ADD, 1 << 20)]))
}

/// The finals of a run that exits with `status`, as `verifier-core`'s suites
/// write them.
fn finals(status: u32) -> BoundaryFinals {
    let mut b = BoundaryFinals {
        reg_ts: [0; 32],
        pc_ts: 4 * 30,
        reg_values: [0; 31],
    };
    b.reg_ts[10] = 4 * 30 + 3;
    b.reg_values[9] = status.into();
    for r in 1..8 {
        b.reg_ts[r] = 4 * r as u64 + 1;
        b.reg_values[r - 1] = (r as u64) << 33 | r as u64;
    }
    b
}

/// A statement under `vk`: `counts` a family by id (0 for any other), its
/// order the families' shards in config order, the window ids, the strings;
/// each shard's memory commitment zero lanes of its shape.
fn statement(
    vk: &VerifyingKey,
    counts: &[(u32, u32)],
    windows: Vec<u32>,
    input: Vec<u8>,
    output: Vec<u8>,
) -> PublicInputs {
    let shard_counts: Vec<u32> = vk
        .config
        .families
        .iter()
        .map(|(f, _)| counts.iter().find(|(g, _)| g == f).map_or(0, |(_, c)| *c))
        .collect();
    let order: Vec<u32> = vk
        .config
        .families
        .iter()
        .zip(&shard_counts)
        .flat_map(|((f, _), &c)| std::iter::repeat_n(*f, c as usize))
        .collect();
    let memory_commitments = order
        .iter()
        .map(|f| zeros(vk.circuit(*f).expect("a config family"), 0))
        .collect();
    PublicInputs {
        input,
        output,
        exit_status: 0,
        shard_counts,
        order,
        windows,
        boundary: finals(0),
        memory_commitments,
    }
}

/// Distinct roots for each position of `public`: what the fixed order's
/// record chain reads beside a synthetic statement, which lists none.
fn roots(public: &PublicInputs) -> Vec<[Fp2; 2]> {
    let root = |x: u64| Fp2 {
        c0: Fp::from_u64(x),
        c1: Fp::from_u64(x * 3 + 1),
    };
    (0..public.order.len() as u64)
        .map(|i| [root(2 * i + 1), root(2 * i + 2)])
        .collect()
}

/// The one shard each of `INIT_TEARDOWN` and the public pair every statement
/// has, and `more`.
fn counts(more: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = vec![(INIT, 1), (PIN, 1), (POUT, 1)];
    out.extend_from_slice(more);
    out
}

fn bytes(n: usize, seed: u8) -> Vec<u8> {
    (0..n)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed))
        .collect()
}

/// `verifier-core`'s statement: one init, one add/sub, the public pair.
fn basic() -> (VerifyingKey, PublicInputs) {
    let vk = key();
    let p = statement(&vk, &counts(&[(ADD, 1)]), vec![], vec![1, 2, 3], vec![]);
    (vk, p)
}

/// Statements that exercise every walk: several shards of a family, zero
/// and advice windows, families below and above the window families, and
/// strings across 7-byte lanes, 8-lane blocks and the bulk pieces.
fn cases() -> Vec<(VerifyingKey, PublicInputs)> {
    let vk = key();
    let mut out = vec![basic()];
    out.push((
        vk.clone(),
        statement(
            &vk,
            &counts(&[(ADD, 5), (ZERO, 3), (ADV, 2)]),
            vec![1, 5, 9],
            b"input".to_vec(),
            b"output".to_vec(),
        ),
    ));
    out.push((
        vk.clone(),
        statement(
            &vk,
            &counts(&[(ADD, 2), (ZERO, 9)]),
            (1..=9).map(|i| 3 * i).collect(),
            bytes(20, 1),
            bytes(20, 2),
        ),
    ));
    let wide = key_of(families(&[
        (ADD, 1 << 20),
        (JBS, 1 << 20),
        (POSEIDON2, 1 << 16),
    ]));
    out.push((
        wide.clone(),
        statement(
            &wide,
            &counts(&[(ADD, 2), (JBS, 1), (POSEIDON2, 2), (ZERO, 1)]),
            vec![2],
            vec![],
            bytes(40, 9),
        ),
    ));
    // A family the config carries and no shard proves, at each place.
    out.push((
        wide.clone(),
        statement(&wide, &counts(&[(POSEIDON2, 1)]), vec![], vec![4], vec![]),
    ));
    for (i, o) in [
        (0, 0),
        (1, 6),
        (7, 8),
        (56, 57),
        (63, 100),
        (7 * 8 * 32 + 3, 2000),
        (16380, 16380),
    ] {
        out.push((
            vk.clone(),
            statement(&vk, &counts(&[(ADD, 1)]), vec![], bytes(i, 3), bytes(o, 5)),
        ));
    }
    out
}

/// Each context field against `verifier_core`'s derivation of it.
fn assert_derived(ctx: &Context<Fp2>, vk: &VerifyingKey, public: &PublicInputs, what: &str) {
    let base = |x: u64| Fp2::from(Fp::from_u64(x));
    let digest = |d: &transcript::Digest| d.map(Fp2::from);
    let global = derive_global_phase(vk, public, 0).expect("the statement is the key's");
    let glob: Vec<Fp2> = global
        .memory
        .iter()
        .copied()
        .chain([global.digest])
        .collect();
    assert_eq!(ctx.glob.to_vec(), glob, "{what}: glob");
    let identity = identity_digest(
        vk.code_version,
        &vk.config,
        vk.entry_pc,
        &vk.setup_commitments,
        &vk.circuits,
    );
    assert_eq!(ctx.identity, digest(&identity.0), "{what}: identity");
    assert_eq!(identity, vk.identity, "{what}: the key's identity");
    let chain = record_chain(vk, public, &roots(public));
    assert_eq!(ctx.h_star, digest(chain.last().unwrap()), "{what}: h_n");
    assert_eq!(
        ctx.io,
        digest(&io_digest(&public.input, &public.output)),
        "{what}: io"
    );
    assert_eq!(
        ctx.d_in,
        digest(&string_digest(tags::PUBLIC_INPUT_STREAM, &public.input)),
        "{what}: d_in"
    );
    assert_eq!(
        ctx.d_out,
        digest(&string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)),
        "{what}: d_out"
    );
    let n: u64 = public.shard_counts.iter().map(|&c| u64::from(c)).sum();
    assert_eq!(ctx.n, base(n), "{what}: n");
    let (w_b, r_b) =
        gkr_verify::boundary_factors(&memory_slots(&global.memory), vk.entry_pc, &public.boundary);
    assert_eq!(ctx.factors, [w_b, r_b], "{what}: factors");
    assert_eq!(
        [ctx.kind, ctx.layer],
        [base(BASE), base(0)],
        "{what}: a base block"
    );
    assert_eq!(ctx.next, base(0), "{what}: the cursor at 0");
    assert_eq!(
        ctx.chain,
        ZERO_DIGEST.map(Fp2::from),
        "{what}: the cursor at h_0"
    );
    assert_eq!(ctx.products, [base(1), base(1)], "{what}: products 1");
    assert_eq!(ctx.seen, [base(0), base(0)], "{what}: no string seen");
    assert_eq!(ctx.child, ZERO_DIGEST.map(Fp2::from), "{what}: no child");
}

/// **The opened context is `verifier_core`'s derivation**, statement for
/// statement: `glob`, the identity, `h_n`, the strings, `n`, the factors.
#[test]
#[ignore = "K-shard stage 3/4"]
fn open_derives_what_verifier_core_derives() {
    for (i, (vk, public)) in cases().into_iter().enumerate() {
        let what = format!("case {i}");
        let ctx = open(frame(), &input(), &vk, &public).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        assert_derived(&ctx, &vk, &public, &what);
    }
}

/// The ledger moves one record a call: after `OPEN`, `R` is `IDLE` with
/// `ctx_0` the context's seal and nothing else changed, and `LEDGER_IN`
/// holds its seal.
#[test]
#[ignore = "K-shard stage 3/4"]
fn open_leaves_the_ledger_idle_with_the_context_sealed() {
    let (vk, public) = basic();
    let steps = plan(&vk, &public, &input().admitted).expect("the plan lays it out");
    let mut runner = Runner::new(frame(), &input());
    let before = runner.record;
    let ctx = runner.run(&steps).expect("OPEN accepts");
    assert_eq!(runner.calls, steps.len());
    let after = runner.record;
    assert_eq!(after.phase, Fp::ZERO, "IDLE");
    assert_eq!(after.node, before.node);
    assert_eq!(after.ctx[1], before.ctx[1]);
    assert_eq!(after.batch, before.batch);
    let lanes = frame::native_lanes(&ctx.lanes());
    assert_eq!(
        after.ctx[0],
        verifier_core::seal(constants::recursion::seal::CONTEXT, &lanes)
    );
    let sigma = verifier_core::seal(constants::recursion::seal::LEDGER, &after.lanes());
    for (j, x) in sigma.iter().enumerate() {
        let at = frame().ledger.input + 8 * j as u32;
        assert_eq!(
            runner.native.peek_lane(at),
            x.to_u64(),
            "LEDGER_IN lane {j}"
        );
    }
}

/// The class `derive_global_phase` refuses `public` with, and `OPEN`'s.
fn classes(vk: &VerifyingKey, public: &PublicInputs) -> (VerifyError, Refusal) {
    let native = derive_global_phase(vk, public, 0).expect_err("refused natively");
    let node = open(frame(), &input(), vk, public).expect_err("refused by OPEN");
    (native, node)
}

/// **A statement the walk lays out and `derive_global_phase` refuses, a
/// program refuses with its class**: the exit status (step 0), every window
/// rule and the public strings' ceiling (step 2).
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_statement_tamper_is_refused_by_a_program_with_the_native_class() {
    let vk = key();
    let mut cases: Vec<(&str, PublicInputs)> = Vec::new();
    for status in [42, 101, 70, 71, 1, u32::MAX] {
        let mut p = basic().1;
        p.exit_status = status;
        p.boundary = finals(status);
        cases.push(("a nonzero exit status", p));
    }
    // A nonzero exit status with a window rule broken too: step 0 first.
    let mut p = statement(&vk, &counts(&[(ADD, 1), (ZERO, 1)]), vec![], vec![], vec![]);
    p.exit_status = 3;
    cases.push(("step 0 before step 2", p));
    cases.push((
        "two INIT_TEARDOWN shards",
        statement(
            &vk,
            &[(INIT, 2), (PIN, 1), (POUT, 1)],
            vec![],
            vec![],
            vec![],
        ),
    ));
    cases.push((
        "no PUBLIC_INPUT shard",
        statement(&vk, &[(INIT, 1), (POUT, 1)], vec![], vec![], vec![]),
    ));
    cases.push((
        "two PUBLIC_OUTPUT shards",
        statement(
            &vk,
            &[(INIT, 1), (PIN, 1), (POUT, 2)],
            vec![],
            vec![],
            vec![],
        ),
    ));
    cases.push((
        "a ZERO_WINDOWS shard without its window",
        statement(&vk, &counts(&[(ZERO, 1)]), vec![], vec![], vec![]),
    ));
    cases.push((
        "a window without its shard",
        statement(&vk, &counts(&[]), vec![4], vec![], vec![]),
    ));
    cases.push((
        "windows not increasing",
        statement(&vk, &counts(&[(ZERO, 2)]), vec![5, 5], vec![], vec![]),
    ));
    cases.push((
        "windows decreasing",
        statement(&vk, &counts(&[(ZERO, 2)]), vec![6, 5], vec![], vec![]),
    ));
    cases.push((
        "a window id past 2^29/h − 1",
        statement(&vk, &counts(&[(ZERO, 1)]), vec![1 << 13], vec![], vec![]),
    ));
    cases.push((
        "the window id 0",
        statement(&vk, &counts(&[(ZERO, 1)]), vec![0], vec![], vec![]),
    ));
    cases.push((
        "an input past its window",
        statement(&vk, &counts(&[]), vec![], vec![1; 16381], vec![]),
    ));
    cases.push((
        "an output past its window",
        statement(&vk, &counts(&[]), vec![], vec![], vec![2; 16381]),
    ));
    for (what, p) in cases {
        let (native, node) = classes(&vk, &p);
        let Refusal::Call(fail) = &node else {
            panic!("{what}: a program refuses, not the plan: {node:?}");
        };
        assert_eq!(
            discriminant(&native),
            discriminant(&fail.class),
            "{what}: {native:?} natively, {fail:?} by OPEN"
        );
    }
}

/// The window families' heights and presence, which `window_height` holds:
/// keys the registry builds, refused by `HEADER` as `Statement`.
#[test]
fn a_config_whose_window_families_break_their_rules_is_refused() {
    let mut keys = Vec::new();
    // ADVICE_WINDOWS at another height than INIT_TEARDOWN's.
    let mut f = families(&[(ADD, 1 << 20)]);
    let adv = f.iter().position(|(g, _)| *g == ADV).unwrap();
    f[adv].1 = 1 << 18;
    keys.push(("one window height", key_of(f)));
    // ADVICE_WINDOWS missing.
    let mut f = families(&[(ADD, 1 << 20)]);
    f.retain(|(g, _)| *g != ADV);
    keys.push(("every window family", key_of(f)));
    // A window height that puts the public windows outside window 0.
    let mut f = families(&[(ADD, 1 << 20)]);
    for (g, h) in f.iter_mut() {
        if [INIT, ZERO, ADV].contains(g) {
            *h = family::PUBLIC_WINDOW_HEIGHT;
        }
    }
    keys.push(("public windows in window 0", key_of(f)));
    for (what, vk) in keys {
        let p = statement(&vk, &counts(&[(ADD, 1)]), vec![], vec![], vec![]);
        let (native, node) = classes(&vk, &p);
        assert!(
            matches!(native, VerifyError::Statement(_)),
            "{what}: {native:?}"
        );
        assert!(
            matches!(node.class(), VerifyError::Statement(_)),
            "{what}: {node:?}"
        );
    }
}

/// **A statement whose lists the walk cannot lay out is the plan's**: counts
/// not one a family, roots or commitments not one a shard, a commitment not
/// of its family's shape, a key's circuits not its config's — each refused
/// as `Statement`, natively and by the plan.
#[test]
fn a_statement_the_walk_cannot_lay_out_is_refused_by_the_plan() {
    let (vk, honest) = basic();
    let mut cases: Vec<(&str, VerifyingKey, PublicInputs)> = Vec::new();
    let mut p = honest.clone();
    p.shard_counts.pop();
    cases.push(("one count a family", vk.clone(), p));
    let mut p = honest.clone();
    p.order.pop();
    cases.push(("one order entry a shard", vk.clone(), p));
    let mut p = honest.clone();
    p.memory_commitments.pop();
    cases.push(("one commitment a shard", vk.clone(), p));
    let mut p = honest.clone();
    p.memory_commitments[1].0[0].pop();
    cases.push(("a commitment's shape", vk.clone(), p));
    let add = vk
        .config
        .families
        .iter()
        .position(|(f, _)| *f == ADD)
        .unwrap();
    let mut p = honest.clone();
    p.shard_counts[add] = 2;
    cases.push(("a count past the roots", vk.clone(), p));
    let mut p = honest.clone();
    p.shard_counts[add] = u32::MAX;
    cases.push(("a count's total past 2^32", vk.clone(), p));
    let mut k = vk.clone();
    k.circuits.pop();
    cases.push(("the key's circuits", k, honest.clone()));
    let mut k = vk.clone();
    k.config.families.swap(1, 2);
    cases.push((
        "the key's circuits in its config's order",
        k,
        honest.clone(),
    ));
    for (what, k, p) in cases {
        let (native, node) = classes(&k, &p);
        assert!(
            matches!(native, VerifyError::Statement(_)),
            "{what}: {native:?}"
        );
        assert!(
            matches!(node, Refusal::Plan(VerifyError::Statement(_))),
            "{what}: {node:?}"
        );
    }
}

/// **`HEADER` holds a statement to `2^32` rows, as step 3 does**
/// (`docs/spec/recursion.md` §4.2 item 1, `docs/spec/proof.md` §1.1). On a
/// key with add/sub at `2^22`, 1,023 add/sub shards, the window shards and
/// 63 advice windows are `2^32 + 2^13` rows, the least past the cap a
/// statement the window rules admit can have: refused natively at step 3 and
/// by `HEADER`, its first call, with the same class. With 62 advice windows,
/// `2^32 − 2^16 + 2^13` rows, the most below it: `HEADER` passes.
#[test]
#[ignore = "K-shard stage 3/4"]
fn header_refuses_a_statement_past_the_row_cap_with_the_native_class() {
    let vk = key_of(families(&[(ADD, 1 << 22)]));
    let tall = |advice: u32| {
        statement(
            &vk,
            &counts(&[(ADD, 1023), (ADV, advice)]),
            vec![],
            vec![],
            vec![],
        )
    };
    let over = tall(63);
    assert_eq!(
        statement_rows(&vk.config, &over.shard_counts),
        (1 << 32) + (1 << 13)
    );
    let (native, node) = classes(&vk, &over);
    assert_eq!(
        native,
        VerifyError::Statement("the statement has more than 2^32 rows")
    );
    let Refusal::Call(fail) = &node else {
        panic!("a program refuses, not the plan: {node:?}");
    };
    assert_eq!(fail.class, native, "{fail}");
    assert!(fail.program.starts_with("HEADER("), "{fail}");

    let under = tall(62);
    assert_eq!(
        statement_rows(&vk.config, &under.shard_counts),
        (1 << 32) - (1 << 16) + (1 << 13)
    );
    derive_global_phase(&vk, &under, 0).expect("below the cap natively");
    let steps = plan(&vk, &under, &input().admitted).expect("the plan lays it out");
    assert!(matches!(steps[0], Step::Header { .. }));
    Runner::new(frame(), &input())
        .step(&steps[0])
        .expect("HEADER passes below the cap");
}

/// Runs `steps` from `START`'s ledger: the first refusal, if any.
fn run(steps: &[Step], input: &NodeInput) -> Result<Context<Fp2>, recursion::Fail> {
    Runner::new(frame(), input).run(steps)
}

/// A statement with a family of several shards, zero windows and families on
/// both sides of the window families, and its steps.
fn walked() -> (VerifyingKey, PublicInputs, Vec<Step>) {
    let (vk, public) = cases().swap_remove(3);
    let steps = plan(&vk, &public, &input().admitted).expect("the plan lays it out");
    (vk, public, steps)
}

fn index(steps: &[Step], f: impl Fn(&Step) -> bool) -> usize {
    steps.iter().position(f).expect("the step is planned")
}

fn is_family(f: u32) -> impl Fn(&Step) -> bool {
    move |s| matches!(s, Step::Family { family, .. } if *family == f)
}

fn is_position(f: u32) -> impl Fn(&Step) -> bool {
    move |s| matches!(s, Step::Position { circuit, .. } if circuit.family == f)
}

/// A shard of the statement walk, `COMMITMENT` then `POSITION`: the range of
/// the first shard of family `f`.
fn shard(steps: &[Step], f: u32) -> std::ops::Range<usize> {
    let p = index(steps, is_position(f));
    assert!(
        matches!(steps[p - 1], Step::Commitment { .. }),
        "a COMMITMENT before each POSITION"
    );
    p - 1..p + 1
}

/// Family `f`'s part of the statement walk: its `FAMILY`, then its shards.
fn group(steps: &[Step], f: u32) -> std::ops::Range<usize> {
    let a = index(steps, is_family(f));
    let end = steps[a + 1..]
        .iter()
        .position(|s| matches!(s, Step::Family { .. } | Step::Boundary { .. }))
        .map_or(steps.len(), |j| a + 1 + j);
    a..end
}

/// **The statement walk is the statement's**: a family out of statement
/// order, a count unused, a shard past a count, a family skipped, a window
/// consumed out of order — each refused.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_walk_not_the_statements_is_refused() {
    let (_, _, steps) = walked();
    assert!(run(&steps, &input()).is_ok(), "the honest walk opens");
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;

    // ADD's family moved before INIT_TEARDOWN's: statement order is INIT,
    // ZERO, then ascending.
    let mut s = steps.clone();
    let add: Vec<Step> = s.drain(group(&s, ADD)).collect();
    let init = index(&s, is_family(INIT));
    s.splice(init..init, add);
    assert_eq!(
        class_of(&s),
        VerifyError::Statement("a family out of statement order in the statement walk")
    );

    // A family run twice.
    let mut s = steps.clone();
    let jbs = group(&s, JBS);
    let again = s[jbs.clone()].to_vec();
    s.splice(jbs.end..jbs.end, again);
    assert!(matches!(class_of(&s), VerifyError::Statement(_)));

    // One of ADD's two shards dropped, its COMMITMENT and POSITION: its count
    // is not used up.
    let mut s = steps.clone();
    s.drain(shard(&s, ADD));
    assert_eq!(
        class_of(&s),
        VerifyError::Statement("a family's count not used up in the statement walk")
    );

    // A shard past JBS's one.
    let mut s = steps.clone();
    let p = shard(&s, JBS);
    let again = s[p.clone()].to_vec();
    s.splice(p.end..p.end, again);
    assert_eq!(
        class_of(&s),
        VerifyError::Statement("a shard past its family's count")
    );

    // ADVICE_WINDOWS, which proves no shard here, skipped: the key table is
    // not consumed.
    let mut s = steps.clone();
    s.remove(index(&s, is_family(ADV)));
    assert_eq!(
        class_of(&s),
        VerifyError::Statement("the statement walk is not the statement's shards and families")
    );

    // The last family's shards dropped: the walk covers fewer than n.
    let mut s = steps.clone();
    s.drain(group(&s, POSEIDON2));
    assert!(matches!(class_of(&s), VerifyError::Statement(_)));
}

/// The window a `ZERO_WINDOWS` record carries is the header's: another id
/// moves the header chain, and `STATEMENT_END` refuses.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_zero_window_not_the_headers_is_refused() {
    let vk = key();
    let public = statement(&vk, &counts(&[(ZERO, 2)]), vec![3, 8], vec![], vec![]);
    let mut steps = plan(&vk, &public, &input().admitted).unwrap();
    assert!(run(&steps, &input()).is_ok());
    let p = index(&steps, is_position(ZERO));
    if let Step::Position { data, .. } = &mut steps[p] {
        *data.last_mut().unwrap() = Fp::from_u64(8);
    }
    assert_eq!(
        run(&steps, &input()).expect_err("refused").class,
        VerifyError::Statement("the statement walk is not the statement's shards and families")
    );
}

/// **An admitted identity is refused** (`docs/spec/recursion.md` §1.4): a
/// base block's identity is never one of the node's admitted ones, in any
/// slot.
#[test]
#[ignore = "K-shard stage 3/4"]
fn an_admitted_identity_is_refused() {
    let (vk, public) = basic();
    let other = ProgramIdentity([Fp::from_u64(9); 8]);
    for slot in [0, 1, 15] {
        let mut admitted = vec![other; slot + 1];
        admitted[slot] = vk.identity;
        let input = node(admitted);
        let refusal = open(frame(), &input, &vk, &public).expect_err("refused");
        assert_eq!(
            refusal.class(),
            &VerifyError::Statement("the identity is an admitted one"),
            "slot {slot}"
        );
    }
    assert_eq!(recomputed_identity(&vk), vk.identity);
    // An identity that differs from the key's in lane 3 alone is admitted
    // only under the hint 3: the hint 0 names a lane where they agree.
    let mut near = vk.identity;
    near.0[3] += Fp::ONE;
    let input = node(vec![near]);
    let mut steps = plan(&vk, &public, &input.admitted).unwrap();
    assert!(run(&steps, &input).is_ok(), "an identity outside the list");
    let admit = index(&steps, |s| matches!(s, Step::Admit { .. }));
    if let Step::Admit { data, .. } = &mut steps[admit] {
        assert_eq!(data[1 + 128], Fp::from_u64(3), "slot 0's hint");
        data[1 + 128] = Fp::ZERO;
    }
    assert_eq!(
        run(&steps, &input).expect_err("refused").class,
        VerifyError::Statement("the identity is an admitted one")
    );
}

/// **The ledger holds every call to its record**: `R` or a blob not the
/// ledger's, a step run again, another variant of a walk program, an
/// `IDENTITY` skipped — each refused.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_call_on_another_record_blob_or_variant_is_refused() {
    let (_, _, steps) = walked();
    let header = &steps[0];

    // R tampered in the advice: not the record Σ seals.
    let mut r = Runner::new(frame(), &input());
    r.record.batch[0] = Fp::ONE;
    assert_eq!(r.step(header).unwrap_err().class, LEDGER);

    // The work blob tampered: not the one the walk blob seals.
    let mut r = Runner::new(frame(), &input());
    r.step(header).unwrap();
    r.work[lanes::N] = Fp::from_u64(1000);
    assert_eq!(r.step(&steps[1]).unwrap_err().class, BLOB);

    // The walk blob tampered: not the one R.batch seals.
    let mut r = Runner::new(frame(), &input());
    r.step(header).unwrap();
    r.walk[walk::SP_G + 3] += Fp::ONE;
    assert_eq!(r.step(&steps[1]).unwrap_err().class, BLOB);

    // HEADER again: R.batch holds the walk blob, and the phase is OPEN_0.
    let mut r = Runner::new(frame(), &input());
    r.step(header).unwrap();
    assert_eq!(r.step(header).unwrap_err().class, ORDER);

    // A walk program's other variant: the global sponge resumed elsewhere.
    let mut r = Runner::new(frame(), &input());
    r.step(header).unwrap();
    let at = position(&r.walk, walk::SP_G);
    let wrong = [0, 0, (at % 8) + 1];
    assert_eq!(r.step_at(&steps[1], Some(wrong)).unwrap_err().class, ORDER);

    // An IDENTITY skipped: ADMIT's circuit chain is not the IDENTITY calls'.
    let mut s = steps.clone();
    s.remove(index(&s, |x| matches!(x, Step::Identity { .. })));
    assert!(run(&s, &input()).is_err());

    // A refused call's store is dropped: LEDGER_OUT keeps HEADER's Σ′.
    let mut r = Runner::new(frame(), &input());
    r.step(header).unwrap();
    let out = |r: &Runner| -> Vec<u64> {
        (0..8)
            .map(|j| r.native.peek_lane(frame().ledger.output + 8 * j))
            .collect()
    };
    let sigma = out(&r);
    let mut bad = steps[1].clone();
    if let Step::Window { ids } = &mut bad {
        ids[0] = Fp::ZERO;
    }
    assert_eq!(
        r.step(&bad).unwrap_err().class,
        VerifyError::Statement("the window ids are strictly increasing")
    );
    assert_eq!(out(&r), sigma);
}

// -- the walk shared across positions and contexts (§4.2, §6.4 item 4) -------------

/// [`frame`] opening `ctx_k`.
fn frame_at(k: usize) -> Frame {
    Frame { ctx: k, ..frame() }
}

/// **The split walk gives the whole walk's values, in either context**: on
/// every case, `OPEN(0)` and `OPEN(1)` open the context `verifier_core`
/// derives, the same one, sealed into `ctx_0` or `ctx_1` alone, `R.batch`
/// cleared; and the walk between `HEADER` and `STATEMENT_END` is the same
/// programs, whose names carry no context.
#[test]
#[ignore = "K-shard stage 3/4"]
fn the_split_walk_opens_either_context_as_verifier_core_derives() {
    for (i, (vk, public)) in cases().into_iter().enumerate() {
        let steps = plan(&vk, &public, &input().admitted).expect("the plan lays it out");
        let mut opened = Vec::new();
        for k in 0..2 {
            let what = format!("case {i}, ctx{k}");
            let mut r = Runner::new(frame_at(k), &input());
            let ctx = r.run(&steps).unwrap_or_else(|e| panic!("{what}: {e:?}"));
            assert_derived(&ctx, &vk, &public, &what);
            let sealed = verifier_core::seal(
                constants::recursion::seal::CONTEXT,
                &frame::native_lanes(&ctx.lanes()),
            );
            assert_eq!(r.record.ctx[k], sealed, "{what}: ctx_{k} sealed");
            assert_eq!(r.record.ctx[1 - k], ZERO_DIGEST, "{what}: the other closed");
            assert_eq!(r.record.batch, ZERO_DIGEST, "{what}: R.batch cleared");
            assert!(r.walk.is_empty() && r.work.is_empty() && r.hand.is_empty());
            opened.push(ctx);
        }
        assert_eq!(opened[0], opened[1], "case {i}: one context");
        for s in &steps[1..steps.len() - 1] {
            let name = s.program(0, [1, 2, 3]);
            assert_eq!(name, s.program(1, [1, 2, 3]), "{name}: no context");
            assert!(!name.contains("ctx"), "{name}: no context");
        }
    }
}

/// The steps of [`walked`] run up to, not including, step `upto`: the
/// runner as the walk leaves it there.
fn walked_to(steps: &[Step], upto: usize) -> Runner {
    let mut r = Runner::new(frame(), &input());
    for s in &steps[..upto] {
        r.step(s).expect("the honest walk");
    }
    r
}

/// **A shard's `COMMITMENT` and `POSITION` are one shard** (§4.2 item 6):
/// a `POSITION` with no `COMMITMENT` before it, or after one of another
/// length than its family's `M` shape, is refused; two `COMMITMENT`s in a row
/// are; and a commitment's lanes moved move G6a and `h_star` alike, the
/// same `d_M`, so the context is no longer the statement's.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_shards_commitment_and_position_are_one_shard() {
    let (vk, public, steps) = walked();
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;
    let p = shard(&steps, ADD);

    // A POSITION with no COMMITMENT: the stage is WALK.
    let mut s = steps.clone();
    s.remove(p.start);
    assert_eq!(class_of(&s), ORDER);

    // A COMMITMENT twice: the second finds COMMITTED.
    let mut s = steps.clone();
    s.insert(p.start, s[p.start].clone());
    assert_eq!(class_of(&s), ORDER);

    // A COMMITMENT of 16 lanes more: COMMITTED(ℓ + 16) is not POSITION's.
    let mut s = steps.clone();
    if let Step::Commitment { lanes } = &mut s[p.start] {
        lanes.extend([Fp::ZERO; 16]);
    }
    assert_eq!(class_of(&s), ORDER);
    let mut r = walked_to(&steps, p.start);
    r.step(&s[p.start])
        .expect("a COMMITMENT of any length absorbs");
    assert_eq!(
        r.walk[walk::STAGE],
        Fp::from_u64(stage::committed(steps[p.start].data().len() + 16))
    );

    // A commitment's lane moved: G6a and the record take the same lanes, so
    // glob and h_star both move, and closing's C3 refuses the shards.
    let mut s = steps.clone();
    if let Step::Commitment { lanes } = &mut s[p.start] {
        lanes[0] += Fp::ONE;
    }
    let honest = run(&steps, &input()).expect("opens");
    let moved = run(&s, &input()).expect("the walk cannot see it");
    assert_ne!(moved.h_star, honest.h_star);
    assert_ne!(moved.glob, honest.glob);
    assert_derived(&honest, &vk, &public, "honest");

    // The hand-off is the commitment's digest, cleared by its POSITION.
    let mut r = walked_to(&steps, p.start);
    r.step(&steps[p.start]).unwrap();
    let lanes = steps[p.start].data();
    let d_m = verifier_core::commitment_digest(tags::MEMORY_COMMITMENT, &Commitment(vec![lanes]));
    assert_eq!(r.walk[walk::HAND..walk::HAND + 8], d_m);
    r.step(&steps[p.start + 1]).unwrap();
    assert_eq!(r.walk[walk::HAND..walk::HAND + 8], ZERO_DIGEST);
    assert_eq!(r.walk[walk::STAGE], Fp::from_u64(stage::WALK));
}

/// **`BOUNDARY` hands `glob` to `STATEMENT_END`** (§4.2 item 7): with no
/// `BOUNDARY`, or with one before the walk's last family, the walk is
/// refused; a hand-off not the one sealed is; and a boundary `derive` refuses
/// is refused at `STATEMENT_END`, after the walk's checks, with its class.
#[test]
#[ignore = "K-shard stage 3/4"]
fn the_boundary_hands_glob_to_statement_end() {
    let (_, _, steps) = walked();
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;
    let boundary = index(&steps, |s| matches!(s, Step::Boundary { .. }));
    assert!(
        matches!(steps[boundary + 1], Step::End),
        "BOUNDARY, then the end"
    );

    // No BOUNDARY: STATEMENT_END finds the stage WALK.
    let mut s = steps.clone();
    s.remove(boundary);
    assert_eq!(class_of(&s), ORDER);

    // BOUNDARY before the last family: that FAMILY finds BOUNDED.
    let mut s = steps.clone();
    let b = s.remove(boundary);
    s.insert(index(&s, is_family(POSEIDON2)), b);
    assert_eq!(class_of(&s), ORDER);

    // The hand-off moved beside the walk blob: not its seal.
    let mut r = walked_to(&steps, boundary + 1);
    assert_eq!(r.hand.len(), HAND_LANES);
    r.hand[0] += Fp::ONE;
    assert_eq!(r.step(&Step::End).unwrap_err().class, BLOB);

    // A timestamp at 2^38: STATEMENT_END refuses it, as derive does.
    let mut s = steps.clone();
    if let Step::Boundary { data } = &mut s[boundary] {
        data[0] = Fp::from_u64(1 << 38);
    }
    assert_eq!(
        class_of(&s),
        VerifyError::MemoryArgument("a boundary timestamp is not below 2^38")
    );
}

/// **`GLOBAL` digests the output where it ends** (§4.2 items 4–5): with the
/// output's last piece missing `GLOBAL` is refused; an output piece at
/// another position than `io`'s is; and a string whose lanes are whole rate
/// blocks ends with the empty last piece, which no position names.
#[test]
#[ignore = "K-shard stage 3/4"]
fn global_digests_the_output_where_it_ends() {
    let (_, _, steps) = walked();
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;
    let last = steps
        .iter()
        .rposition(|s| matches!(s, Step::Output { .. }))
        .expect("an output piece");
    assert!(matches!(steps[last], Step::Output { last: true, .. }));
    assert!(matches!(steps[last + 1], Step::Global));

    // The last piece dropped: GLOBAL finds the stage OUTPUT.
    let mut s = steps.clone();
    s.remove(last);
    assert_eq!(class_of(&s), ORDER);

    // An output piece at another position of io's sponge.
    let first = index(&steps, |s| matches!(s, Step::Output { .. }));
    let mut r = walked_to(&steps, first);
    let [a, c, g] = recursion::programs::open::run::positions(&r.walk, &r.work);
    let wrong = [a % 8 + 1, c, g];
    assert_eq!(
        r.step_at(&steps[first], Some(wrong)).unwrap_err().class,
        ORDER
    );

    // Whole rate blocks: 8 lanes of output, then the empty last piece.
    let vk = key();
    let public = statement(&vk, &counts(&[]), vec![], vec![], bytes(56, 3));
    let steps = plan(&vk, &public, &input().admitted).unwrap();
    let pieces: Vec<&Step> = steps
        .iter()
        .filter(|s| matches!(s, Step::Output { .. }))
        .collect();
    assert_eq!(pieces.len(), 2);
    assert_eq!(pieces[1].program(0, [5, 2, 7]), "STRING(output, 0, true)");
    assert_eq!(
        pieces[1].program(0, [3, 2, 7]),
        pieces[1].program(1, [6, 2, 1])
    );
    let ctx = run(&steps, &input()).expect("opens");
    assert_derived(&ctx, &vk, &public, "whole blocks");
}

/// **Only `HEADER` and `STATEMENT_END` are a context's** (§4.2): a walk
/// opened into `ctx_0` cannot end in `ctx_1`; a walk program run outside
/// `OPEN` is refused; and `HEADER` needs `R.batch` 0.
#[test]
#[ignore = "K-shard stage 3/4"]
fn the_walk_names_no_context_but_its_ends() {
    let (_, _, steps) = walked();
    let end = steps.len() - 1;

    // OPEN_0's walk ended as ctx_1's: the phase is OPEN_0.
    let mut r = walked_to(&steps, end);
    r.frame = frame_at(1);
    assert_eq!(r.step(&steps[end]).unwrap_err().class, ORDER);

    // A walk program after STATEMENT_END: the phase is IDLE.
    let mut r = walked_to(&steps, end + 1);
    let global = index(&steps, |s| matches!(s, Step::Global));
    assert_eq!(r.step(&steps[global]).unwrap_err().class, ORDER);

    // HEADER(1) while OPEN_0 runs: the phase, and R.batch, are OPEN's.
    let mut r = walked_to(&steps, 1);
    r.frame = frame_at(1);
    assert_eq!(r.step(&steps[0]).unwrap_err().class, ORDER);
}

/// **Every program of the split walk is emitted under its spec**
/// (`docs/spec/recursion.md` §6.3, §6.4 item 4): each walk blob program at
/// every position — the input's bulk pieces, the output's pieces,
/// `COMMITMENT` of each length the reference profile's memory commitments
/// have, `BOUNDARY` — and each body — `GLOBAL` at every position, `POSITION`
/// and `FAMILY` of a window family and another, `HEADER` and `STATEMENT_END`
/// of both contexts — is admitted under the phase programs' spec within
/// `N20`'s limits: one store, its last, at `LEDGER_OUT`, every stored lane
/// from op 0, op 0 the ledger's load.
#[test]
fn every_split_program_is_emitted_under_its_spec() {
    use recursion::class::Class;
    use recursion::emit::{self, Spec};
    use recursion::table::{names, BULK, OUTPUT_BULK};

    let ledger = frame().ledger;
    let spec = Spec {
        limits: Class::N20.limits(),
        ..recursion::node::specs::phase(&ledger)
    };
    let ok = |name: String, body: &dyn Fn(&mut emit::Emit)| {
        emit::program(&name, &spec, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"));
    };
    for at in 1..=8u8 {
        for &n in &OUTPUT_BULK {
            ok(format!("STRING(output, {n}, {at}, 2)"), &|b| {
                open::string_out(b, &ledger, n, at, 2, false);
            });
        }
        for r in 1..8 {
            ok(format!("STRING(output, {r}, {at}, 2, last)"), &|b| {
                open::string_out(b, &ledger, r, at, 2, true);
            });
        }
        for lanes in [16, 32, 48, 64, 80, 96, 112, 160] {
            ok(format!("COMMITMENT({lanes}, {at})"), &|b| {
                open::commitment(b, &ledger, lanes, at);
            });
        }
        ok(format!("BOUNDARY({at})"), &|b| {
            open::boundary(b, &ledger, at);
        });
        ok(format!("GLOBAL({at})"), &|b| {
            open::global(b, &ledger, at);
        });
    }
    ok("STRING(output, 0, last)".into(), &|b| {
        open::string_out(b, &ledger, 0, 1, 2, true);
    });
    for &n in &BULK {
        ok(format!("STRING(input, {n}, 2)"), &|b| {
            open::string_in(b, &ledger, n, 2, false);
        });
    }
    for r in 0..8 {
        ok(format!("STRING(input, {r}, 2, last)"), &|b| {
            open::string_in(b, &ledger, r, 2, true);
        });
    }
    let vk = key();
    for c in &vk.circuits {
        let c = recursion::programs::open::Circuit::of(c);
        ok(names::position(c.family, c.height), &|b| {
            open::position_shard(b, &ledger, &c);
        });
        ok(names::family(c.family), &|b| {
            open::family(b, &ledger, c.family);
        });
    }
    let m = vk.config.families.len();
    for k in 0..2 {
        let fr = frame_at(k);
        ok(format!("HEADER(ctx{k}, {m})"), &|b| {
            open::header(b, &fr, BASE, m);
        });
        ok(format!("STATEMENT_END(ctx{k})"), &|b| {
            open::statement_end(b, &fr);
        });
    }
}

// -- the shared statement walk, the output's pieces, the parked G (§4.2, §6.4) ----

/// **One `FAMILY` and one `POSITION` for the key table's families open what
/// each family's own programs opened** (`docs/spec/recursion.md` §4.2 item
/// 6, §6.4 item 4): on every case, every family the key table holds runs
/// `FAMILY`, its data the family's entry `(f, h, v, ℓ, d_S, count)`, and its
/// shards run `POSITION`; `INIT_TEARDOWN` and `ZERO_WINDOWS` run `FAMILY(f)`
/// and a window family's shards `POSITION(f, h)`; and in either context the
/// context opened is the one `verifier_core` derives.
#[test]
#[ignore = "K-shard stage 3/4"]
fn the_shared_family_and_position_open_what_verifier_core_derives() {
    let mut shared = [0usize; 2];
    for (i, (vk, public)) in cases().into_iter().enumerate() {
        let steps = plan(&vk, &public, &input().admitted).expect("the plan lays it out");
        for s in &steps {
            let name = s.program(0, [1, 2, 3]);
            match s {
                Step::Family { family: f, data } if open::is_kept(*f) => {
                    assert_eq!(name, format!("FAMILY({f})"));
                    assert!(data.is_empty(), "{name}: its entry is kept");
                }
                Step::Family { family: f, data } => {
                    shared[0] += 1;
                    assert_eq!(name, "FAMILY");
                    let j = vk
                        .config
                        .families
                        .iter()
                        .position(|(g, _)| g == f)
                        .expect("a config family");
                    let (_, h) = vk.config.families[j];
                    let c = open::Circuit::of(&vk.circuits[j]);
                    let d_s = verifier_core::commitment_digest(
                        tags::SETUP_COMMITMENT,
                        &vk.setup_commitments[j],
                    );
                    let mut entry = vec![
                        u64::from(*f),
                        u64::from(h),
                        u64::from(h.trailing_zeros()),
                        c.memory_lanes as u64,
                    ];
                    entry.extend(d_s.iter().map(|x| x.to_u64()));
                    entry.push(public.shard_counts[j].into());
                    let entry: Vec<Fp> = entry.into_iter().map(Fp::from_u64).collect();
                    assert_eq!(*data, entry, "case {i}: family {f}'s entry");
                    assert_eq!(data.len(), open::ENTRY_LANES);
                }
                Step::Position { circuit, .. } if open::is_window(circuit.family) => {
                    assert_eq!(
                        name,
                        format!("POSITION({}, {})", circuit.family, circuit.height)
                    );
                }
                Step::Position { .. } => {
                    shared[1] += 1;
                    assert_eq!(name, "POSITION");
                }
                _ => {}
            }
        }
        for k in 0..2 {
            let what = format!("case {i}, ctx{k}");
            let ctx = Runner::new(frame_at(k), &input())
                .run(&steps)
                .unwrap_or_else(|e| panic!("{what}: {e:?}"));
            assert_derived(&ctx, &vk, &public, &what);
        }
    }
    assert!(shared.iter().all(|&n| n > 0), "both shared programs run");
}

/// **A key table entry is `IDENTITY`'s, lane for lane** (§4.2 items 3 and
/// 6): the one `FAMILY` reads its family's `f`, `h`, `v`, `ℓ`, `d_S` and
/// count from the advice, where each family's own program held `f` and its
/// rank as constants, so each lane altered is refused: `f` another family
/// in statement order, or `h`, `v` or `d_S`, by the chain at
/// `STATEMENT_END`; `f` out of statement order by `FAMILY`; `f` a window
/// family, or `ℓ`, by the shared `POSITION`, as a program out of its order;
/// the count by the next `FAMILY`, or by `POSITION` past it.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_key_entry_not_identitys_is_refused() {
    let (_, _, steps) = walked();
    assert!(run(&steps, &input()).is_ok(), "the honest walk opens");
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;
    let walk_class =
        VerifyError::Statement("the statement walk is not the statement's shards and families");
    let jbs = index(&steps, is_family(JBS));
    let entry = steps[jbs].data();
    assert_eq!(entry.len(), open::ENTRY_LANES);
    let with = |lane: usize, x: Fp| {
        let mut s = steps.clone();
        if let Step::Family { data, .. } = &mut s[jbs] {
            data[lane] = x;
        }
        s
    };
    let id = |f: u32| Fp::from_u64(f.into());

    // f: BITWISE, after ADD in statement order, but not the key's family.
    assert_eq!(class_of(&with(0, id(family::BITWISE))), walk_class);
    // f: ADD, the last family's rank.
    assert_eq!(
        class_of(&with(0, id(ADD))),
        VerifyError::Statement("a family out of statement order in the statement walk")
    );
    // f: ADVICE_WINDOWS, a window family, whose window the record would not
    // carry.
    assert_eq!(class_of(&with(0, id(ADV))), ORDER);
    // h, v, the first and last lanes of d_S: read by nothing before the
    // chain.
    for lane in [1, 2, 4, 3 + transcript::RATE] {
        let s = with(lane, entry[lane] + Fp::ONE);
        assert_eq!(class_of(&s), walk_class, "lane {lane}");
    }
    // ℓ: COMMITTED(ℓ) is not the stage JBS's COMMITMENT left.
    assert_eq!(class_of(&with(3, entry[3] + Fp::from_u64(8))), ORDER);
    // The count: one more is not used up at the next FAMILY; one fewer runs
    // JBS's shard past it.
    let count = 4 + transcript::RATE;
    assert_eq!(
        class_of(&with(count, entry[count] + Fp::ONE)),
        VerifyError::Statement("a family's count not used up in the statement walk")
    );
    assert_eq!(
        class_of(&with(count, entry[count] - Fp::ONE)),
        VerifyError::Statement("a shard past its family's count")
    );
}

/// **A shard's `POSITION` is its family's** (§4.2 item 6): a window family's
/// shard run by the shared `POSITION` is refused, its family a window
/// family; another family's shard run by a window family's `POSITION(f, h)`
/// is refused, its stage or family not the program's.
#[test]
#[ignore = "K-shard stage 3/4"]
fn a_shard_run_by_another_familys_position_is_refused() {
    let (vk, _, steps) = walked();
    let class_of = |steps: &[Step]| run(steps, &input()).expect_err("refused").class;
    let circuit = |f: u32| {
        let j = vk
            .config
            .families
            .iter()
            .position(|(g, _)| *g == f)
            .expect("a config family");
        open::Circuit::of(&vk.circuits[j])
    };
    let swap = |at: usize, c: open::Circuit| {
        let mut s = steps.clone();
        if let Step::Position { circuit, .. } = &mut s[at] {
            *circuit = c;
        }
        s
    };
    // PUBLIC_INPUT's shard by the shared POSITION, JBS's program.
    let p = index(&steps, is_position(PIN));
    assert_eq!(class_of(&swap(p, circuit(JBS))), ORDER);
    // JBS's shard by PUBLIC_INPUT's POSITION(f, h).
    let p = index(&steps, is_position(JBS));
    assert_eq!(class_of(&swap(p, circuit(PIN))), ORDER);
}

/// **`G` is parked in the work blob while the strings run** (§4.2): the walk
/// blob holds two slots; `ADMIT` moves `G` from its slot to the work blob as
/// `HEADER` and `WINDOW` left it, and begins `C` in that slot at the
/// output's frame; `positions` reads `G`'s position there until `GLOBAL`,
/// which takes `G` back at it, its slot then `G` past G5's and G6's 20
/// lanes, and writes `io` and `d_out` where `G` was parked. The parked `G`
/// moved is refused by the next body as a blob not its seal's, and `GLOBAL`
/// at another position than the parked `G`'s as out of its order.
#[test]
#[ignore = "K-shard stage 3/4"]
fn g_is_parked_in_the_work_blob_while_the_strings_run() {
    use recursion::programs::open::run::positions;

    let (_, public, steps) = walked();
    let admit = index(&steps, |s| matches!(s, Step::Admit { .. }));
    let global = index(&steps, |s| matches!(s, Step::Global));
    let slot = 1 + transcript::WIDTH;
    assert_eq!((open::WALK_LANES, open::WORK_LANES), (51, 122));
    assert_eq!(walk::SP_C, walk::SP_G, "C takes G's slot");

    let mut r = walked_to(&steps, admit);
    let g = r.walk[walk::SP_G..walk::SP_G + slot].to_vec();
    let g_at = position(&r.walk, walk::SP_G);
    assert_eq!(positions(&r.walk, &r.work)[1..], [0, g_at]);
    r.step(&steps[admit]).expect("ADMIT");
    assert_eq!(r.work[lanes::PARK..lanes::PARK + slot], g[..], "G parked");
    assert_eq!(position(&r.walk, walk::SP_C), 2, "C at the output's frame");
    assert_eq!(positions(&r.walk, &r.work)[1..], [2, g_at]);
    for s in &steps[admit + 1..global] {
        r.step(s).expect("the strings");
    }
    assert_eq!(r.work[lanes::PARK..lanes::PARK + slot], g[..], "G parked");
    assert_eq!(positions(&r.walk, &r.work)[2], g_at);

    r.step(&steps[global]).expect("GLOBAL");
    assert_eq!(r.work[lanes::W_LAST], Fp::ZERO);
    assert_eq!(
        r.work[lanes::IO..lanes::IO + 8],
        io_digest(&public.input, &public.output)
    );
    assert_eq!(
        r.work[lanes::D_OUT..lanes::D_OUT + 8],
        string_digest(tags::PUBLIC_OUTPUT_STREAM, &public.output)
    );
    assert!(r.walk[walk::SP_A..walk::SP_A + slot]
        .iter()
        .all(|&x| x == Fp::ZERO));
    let after = (usize::from(g_at) + 20 - 1) % 8 + 1;
    assert_eq!(positions(&r.walk, &r.work), [0, 0, after as u8]);

    // The parked G moved: the next body holds the work blob to its seal.
    let mut r = walked_to(&steps, admit + 1);
    assert!(steps[admit + 1].is_body());
    r.work[lanes::PARK + 3] += Fp::ONE;
    assert_eq!(r.step(&steps[admit + 1]).unwrap_err().class, BLOB);
    // GLOBAL at another position than the parked G's.
    let mut r = walked_to(&steps, global);
    let wrong = [0, 0, g_at % 8 + 1];
    assert_eq!(
        r.step_at(&steps[global], Some(wrong)).unwrap_err().class,
        ORDER
    );
}

/// **The output is read in pieces of 64 and 8 lanes** (§4.2 item 4): the
/// plan cuts the output as `table::output_pieces` does, its bulk pieces of
/// 64 and 8 lanes alone, and the input still in pieces of `8·2^j` lanes;
/// the context opened is `verifier_core`'s, the strings' digests among it.
#[test]
#[ignore = "K-shard stage 3/4"]
fn the_output_is_read_in_pieces_of_64_and_8_lanes() {
    use recursion::table::{output_pieces, string_pieces, OUTPUT_BULK};

    let vk = key();
    for (i, o) in [
        (0, 0),
        (60, 455),
        (500, 456),
        (7 * 8 * 32 + 3, 2000),
        (16380, 16380),
    ] {
        let public = statement(&vk, &counts(&[(ADD, 1)]), vec![], bytes(i, 3), bytes(o, 5));
        let steps = plan(&vk, &public, &input().admitted).expect("the plan lays it out");
        let cut = |output: bool| -> Vec<(usize, bool)> {
            steps
                .iter()
                .filter_map(|s| match s {
                    Step::Output { lanes, last } if output => Some((lanes.len(), *last)),
                    Step::Input { lanes, last } if !output => Some((lanes.len(), *last)),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(cut(true), output_pieces(o.div_ceil(7)), "{o} bytes out");
        assert!(cut(true)
            .iter()
            .all(|&(n, last)| last || OUTPUT_BULK.contains(&n)));
        assert_eq!(cut(false), string_pieces(i.div_ceil(7)), "{i} bytes in");
        let what = format!("{i} bytes in, {o} out");
        let ctx = run(&steps, &input()).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        assert_derived(&ctx, &vk, &public, &what);
    }
}

/// **The shared programs are one program each, and every program the cuts
/// changed is emitted under its spec** (`docs/spec/recursion.md` §6.3, §6.4
/// items 4 and 5): `FAMILY` emitted for each family the key tables of the
/// reference profile and of every class's config hold, and `POSITION` for
/// each of their `(f, h)` but the window families', are the same records;
/// `FAMILY(f)` of the two kept families, `POSITION(f, h)` of each window
/// family's `(f, h)`, `IDENTITY` of every `(f, h)`, whose key entry grew,
/// the output's bulk and last pieces at every position, `ADMIT` of both
/// kinds and `GLOBAL` at every position, which park `G` and take it back,
/// `HEADER` and `STATEMENT_END` of both contexts, and `FINISH`,
/// `BATCH_BEGIN` and `CLOSE`, whose entry is every phase program's, are
/// admitted under their specs within `N20`'s limits.
#[test]
fn the_shared_programs_are_one_and_every_changed_program_is_emitted() {
    use recursion::class::Class;
    use recursion::emit::{self, Program, Spec};
    use recursion::node::{self, specs};
    use recursion::table::{names, OUTPUT_BULK};

    let ledger = frame().ledger;
    let limits = Class::N20.limits();
    let phase = Spec {
        limits,
        ..specs::phase(&ledger)
    };
    let emitted = |name: String, spec: &Spec, body: &dyn Fn(&mut emit::Emit)| -> Program {
        emit::program(&name, spec, |b| body(b)).unwrap_or_else(|e| panic!("{name}: {e}"))
    };

    // Every (f, h) the reference profile and the classes' configs open.
    let mut opened: Vec<(u32, u32)> = verifier_core::Profile::reference()
        .families
        .iter()
        .map(|&(f, h, _)| (f, h))
        .collect();
    for class in Class::ALL {
        opened.extend(class.config());
    }
    opened.sort_unstable();
    opened.dedup();
    let (mut family_records, mut position_records) = (None, None);
    for &(f, h) in &opened {
        let fc = constraints::family_circuit(f, h.trailing_zeros()).expect("registered");
        let c = open::Circuit::of(&fc);
        let p = emitted(names::family(f), &phase, &|b| {
            open::family(b, &ledger, f);
        });
        if !open::is_kept(f) {
            let first = family_records.get_or_insert_with(|| p.records.clone());
            assert!(p.records == *first, "FAMILY of {f}: one program");
        }
        let p = emitted(names::position(f, h), &phase, &|b| {
            open::position_shard(b, &ledger, &c);
        });
        if !open::is_window(f) {
            let first = position_records.get_or_insert_with(|| p.records.clone());
            assert!(p.records == *first, "POSITION of ({f}, {h}): one program");
        }
        let at = 1 + (f % 8) as u8;
        emitted(names::identity(f, h, at), &phase, &|b| {
            open::identity(b, &ledger, &c, at);
        });
    }
    assert!(family_records.is_some() && position_records.is_some());

    for at in 1..=8u8 {
        for &n in &OUTPUT_BULK {
            emitted(names::output(n, at, 2, false), &phase, &|b| {
                open::string_out(b, &ledger, n, at, 2, false);
            });
        }
        for r in 0..8 {
            emitted(names::output(r, at, 2, true), &phase, &|b| {
                open::string_out(b, &ledger, r, at, 2, true);
            });
        }
        emitted(names::global(at), &phase, &|b| {
            open::global(b, &ledger, at);
        });
        emitted(names::admit(BASE, 21, at), &phase, &|b| {
            open::admit(b, &ledger, BASE, 21, at);
        });
        emitted(names::admit(frame::NODE, 10, at), &phase, &|b| {
            open::admit(b, &ledger, frame::NODE, 10, at);
        });
    }
    for k in 0..2 {
        let fr = frame_at(k);
        emitted(names::header(k, BASE, 21), &phase, &|b| {
            open::header(b, &fr, BASE, 21);
        });
        emitted(names::statement_end(k), &phase, &|b| {
            open::statement_end(b, &fr);
        });
    }
    emitted(names::header(0, frame::NODE, 10), &phase, &|b| {
        open::header(b, &frame(), frame::NODE, 10);
    });

    // The frame: every phase program's entry, and FINISH's.
    let finish = Spec {
        limits,
        ..specs::finish(&ledger)
    };
    emitted(names::FINISH.into(), &finish, &|b| node::finish(b, &ledger));
    emitted(names::BATCH_BEGIN.into(), &phase, &|b| {
        node::batch::batch_begin(b, &ledger);
    });
    for k in 0..2 {
        emitted(names::close(k), &phase, &|b| {
            node::close(b, &ledger, k);
        });
    }
}
