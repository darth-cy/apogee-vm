//! W's whole list (`recursion::ops::Ops::whole`) held to what it must keep,
//! for the suites that build one.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};

use field::{Fr, A64_C5 as P};
use recursion::ops::Op;

/// **Every quotient by `p` is held.** Each `DIV(a, p)`'s quotient `q` has
/// `MUL(q, p)` and either `EQUAL(a, q·p)` or `SUB(a, q·p)` with its
/// `RANGE(·, 64)`, and `q` itself has a `RANGE` or is divided by `p` again:
/// a reduction's (`Ops::red`), a zero's (`Ops::hold_zero`) or a digit's
/// (`Ops::digits`). Dropping a reduction's own checks never leaves free a
/// quotient a kept op reads. The quotients held, or the first that is not.
pub fn quotients_held(list: &[Op]) -> Result<usize, String> {
    let p = Fr::from_canonical([P, 0, 0, 0]).expect("p is below r");
    let (mut wire, mut pw) = (0u32, None);
    let (mut divs, mut muls, mut subs) = (Vec::new(), BTreeMap::new(), BTreeMap::new());
    let (mut equal, mut ranged, mut bounded) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for (i, op) in list.iter().enumerate() {
        match *op {
            Op::Const(k) if k == p => pw = Some(wire),
            Op::Div(a, b) if Some(b) == pw => divs.push((i, a, wire)),
            Op::Mul(q, b) if Some(b) == pw => {
                muls.insert(q, wire);
            }
            Op::Sub(a, b) => {
                subs.insert((a, b), wire);
            }
            Op::Equal(a, b) => {
                equal.insert((a, b));
            }
            Op::Range(a, bits) => {
                bounded.insert(a);
                if bits == 64 {
                    ranged.insert(a);
                }
            }
            _ => {}
        }
        wire += op.outs();
    }
    let divided: BTreeSet<u32> = divs.iter().map(|&(_, a, _)| a).collect();
    for &(i, a, q) in &divs {
        let held = muls.get(&q).is_some_and(|&qp| {
            equal.contains(&(a, qp)) || subs.get(&(a, qp)).is_some_and(|r| ranged.contains(r))
        }) && (bounded.contains(&q) || divided.contains(&q));
        if !held {
            return Err(format!("op {i}'s quotient, {:?}, is free", list[i]));
        }
    }
    Ok(divs.len())
}

/// Where the lanes `run` lie on the data tape `data`, one after another:
/// each place it starts, in order.
pub fn find(data: &[u64], run: &[u64]) -> Vec<usize> {
    match run.is_empty() || run.len() > data.len() {
        true => Vec::new(),
        false => (0..=data.len() - run.len())
            .filter(|&j| data[j..].starts_with(run))
            .collect(),
    }
}
