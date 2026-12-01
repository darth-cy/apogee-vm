//! v2.0.0's root geometry, held: the root level of [`opening_shape`] for
//! every registered family at every menu height it has a circuit for, against
//! `tests/vectors/root-geometry.txt`, recorded at `e3482b3`.
//!
//! A shard's `M`, `W` and `S` commitments are formed under its family's root
//! (`docs/spec/pcs.md` §5); a key carries the `S` ones, and a program's
//! identity digests them (`docs/spec/program.md` §8). A root that moved would
//! move the identity of every program whose config has that family at that
//! height. Stage A re-plans openings and must leave identities alone, so this
//! is its gate: a difference here is reported, never re-recorded to pass.

use std::collections::BTreeMap;

use constants::family;
use pcs_verify::Shape;
use verifier_core::{committed_groups, opening_shape};

/// Comment lines open with `#`. The first other line is what every root
/// shares; then one line a shape, family by family, height by height.
const RECORDED: &str = include_str!("vectors/root-geometry.txt");

fn name(f: u32) -> &'static str {
    use family as x;
    match f {
        x::ADD_SUB_LUI_AUIPC => "ADD_SUB_LUI_AUIPC",
        x::JUMP_BRANCH_SLT => "JUMP_BRANCH_SLT",
        x::BITWISE => "BITWISE",
        x::MUL_DIV => "MUL_DIV",
        x::MEM_WORD => "MEM_WORD",
        x::MEM_SUBWORD => "MEM_SUBWORD",
        x::ATOMICS => "ATOMICS",
        x::INIT_TEARDOWN => "INIT_TEARDOWN",
        x::ZERO_WINDOWS => "ZERO_WINDOWS",
        x::PUBLIC_INPUT => "PUBLIC_INPUT",
        x::PUBLIC_OUTPUT => "PUBLIC_OUTPUT",
        x::ADVICE_WINDOWS => "ADVICE_WINDOWS",
        x::POSEIDON2 => "POSEIDON2",
        x::POSEIDON2_ROUNDS => "POSEIDON2_ROUNDS",
        x::MUL_DIV_U256 => "MUL_DIV_U256",
        x::FALCON => "FALCON",
        x::FALCON_SPLIT => "FALCON_SPLIT",
        x::FALCON_PRODUCT => "FALCON_PRODUCT",
        x::FALCON_SAMPLE => "FALCON_SAMPLE",
        x::FALCON_DECODE => "FALCON_DECODE",
        x::MPT => "MPT",
        x::MPT_NODES => "MPT_NODES",
        x::MPT_ROUNDS => "MPT_ROUNDS",
        x::RX_IO => "RX_IO",
        x::RX_ARITH => "RX_ARITH",
        x::RX_CHAL => "RX_CHAL",
        x::RX_ROUNDS => "RX_ROUNDS",
        _ => panic!("family {f} is new: name it here and record its shapes"),
    }
}

/// What every root has in common: how it reduces, its inner ring, its
/// challenge family, its source digits, its digit base and digits a
/// coefficient, whether it compresses, its Euclidean bound (none: it packs),
/// and its payloads' length.
fn shared(s: &Shape) -> String {
    let r = s.root().expect("a menu shape has a root level");
    format!(
        "every root: {:?}, d_A {}, family {}/{}/{}, source 2^{} x {}, b 2^{} x {}, \
         compress {}, s_max {:?}, payload lanes {}",
        r.method,
        r.d_a,
        r.family.dim,
        r.family.ones,
        r.family.twos,
        r.src_log,
        r.src_digits,
        r.log_b,
        r.open_digits,
        r.compress,
        r.s_max,
        s.commitment_shape(1).1,
    )
}

/// One shape: the family, its id, its trace variables, the circuit's `M`, `W`,
/// `S` column counts, the root's `m`, blocks over all three groups, response
/// digits, `n_A`, `n_B`, blocks an outer slice, and each group's payloads.
fn row(f: u32, vars: u32, groups: [usize; 3], s: &Shape) -> String {
    let r = s.root().expect("a menu shape has a root level");
    let [pm, pw, ps] = groups.map(|c| s.commitment_shape(c).0);
    let [m, w, sc] = groups;
    format!(
        "{:<17} {f:>2} {vars:>2}  {m:>4} {w:>4} {sc:>4}  \
         {:>4} {:>6} {:>4} {:>3} {:>3} {:>5}  {pm:>4} {pw:>4} {ps:>4}",
        name(f),
        r.m,
        r.blocks,
        r.fold_digits,
        r.n_a,
        r.n_b,
        r.slice_blocks,
    )
}

/// Every menu shape's root is v2.0.0's, and the menu has v2.0.0's shapes.
///
/// Not recorded, on purpose: `n_D` and every level after the root, which the
/// opening owns and stage A re-plans; and `input_len`, which is the shape's
/// `Σ columns << n`. Everything `pcs::commit` reads is here: `d_A`, `m`, the
/// source digits, `n_A`, `b`, the slice length, `n_B`, compression.
#[test]
fn every_menu_shape_keeps_its_v2_root() {
    let mut lines = RECORDED
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let every_root = lines
        .next()
        .expect("the fixture opens with what every root shares");
    let recorded: Vec<&str> = lines.collect();

    let mut rows = Vec::new();
    // Each line some root has instead of the recorded one, with its shapes.
    let mut unshared: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for f in (0..family::COUNT).filter(|f| !family::RETIRED.contains(f)) {
        for vars in family::HEIGHT_MENU.map(u32::trailing_zeros) {
            let Some(c) = constraints::family_circuit(f, vars) else {
                continue;
            };
            let s = opening_shape(&c.artifact);
            if shared(&s) != every_root {
                let shape = format!("{} at 2^{vars}", name(f));
                unshared.entry(shared(&s)).or_default().push(shape);
            }
            rows.push(row(f, vars, committed_groups(&c.artifact), &s));
        }
    }

    let mut report = String::new();
    for (line, shapes) in &unshared {
        let at = if shapes.len() == rows.len() {
            "every shape".to_string()
        } else {
            shapes.join(", ")
        };
        report += &format!("\n{line}\n  instead of the first line, at {at}");
    }
    let gone: Vec<&str> = recorded
        .iter()
        .copied()
        .filter(|l| !rows.iter().any(|r| r == l))
        .collect();
    let new: Vec<&str> = rows
        .iter()
        .map(String::as_str)
        .filter(|r| !recorded.contains(r))
        .collect();
    for (title, lines) in [("recorded, now gone", gone), ("not recorded", new)] {
        if !lines.is_empty() {
            report += &format!("\n{title}:\n{}", lines.join("\n"));
        }
    }
    assert!(
        report.is_empty(),
        "the root geometry moved from v2.0.0's (tests/vectors/root-geometry.txt):{report}"
    );
    assert_eq!(rows, recorded, "the same lines, in another order or count");
}
