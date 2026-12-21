//! The op list (`recursion::ops`, `docs/spec/recursion.md` §6.7) held to the
//! native back ends: its file round-trips; evaluated, it gives the native
//! values of the same program, `F_p²` arithmetic through its reductions and
//! a GKR pass under P2BN254 against `gkr_verify::verify`; and of the tamper
//! twins, the GKR proof's and W's record's
//! (`verifier_core::wrap::Record::read`), it refuses exactly those native
//! verification refuses.

use constants::guest_memory::ADVICE_ORIGIN;
use constraints::{family_circuit, Coeff, PolyAddress};
use field::{Fp, Fp2, A64_C5};
use gkr::{BaseLayer, ExternalChallenges, GkrProof};
use poly::{MultilinearPoly, PolyBacking};
use recursion::ops::{self, Op, Ops, Refused, X};
use recursion::programs::frame::Cursor;
use recursion::programs::shard::{self as sh, Challenges, Literals};
use recursion::{At, Builder, Native, Tape};
use test_support::Rng;
use transcript::{Suite, Transcript};
use verifier_core::wrap::{Record, FIXED_LANES, INPUT_LANES, IN_LANES, JOURNAL_LANES};
use verifier_core::VerifyError;

const CLASS: VerifyError = VerifyError::Malformed("test");

fn fp2(rng: &mut Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

/// `list` through its file, evaluated over `data` and `record`.
fn run(list: &[Op], data: &[u64], record: &[u64]) -> Result<Vec<field::Fr>, Refused> {
    let decoded = ops::decode(&ops::encode(list)).expect("the file decodes");
    assert_eq!(decoded, list, "the file round-trips");
    ops::eval(&decoded, data, record)
}

// -- arithmetic ---------------------------------------------------------------

/// Products chained past the bound, an inverse, a difference, a conjugate,
/// a split and a range, over four `F_p²` values and two base lanes from the
/// data.
fn arith<B: Builder>(b: &mut B) -> Vec<B::V> {
    let xs = b.load_ext(At::Dp(0), 4);
    let base = b.load(At::Dp(64), 2);
    let mut acc = xs[0];
    for _ in 0..6 {
        acc = b.mul(acc, xs[1]);
        acc = b.muladd(acc, xs[2], xs[3]);
    }
    let inv = b.inv(acc, CLASS);
    let one = b.mul(inv, acc);
    let d = b.sub(xs[0], xs[3]);
    let bar = b.conj(acc);
    let hi = b.split(base[0], 20, CLASS);
    let r = b.range(base[1], 30, CLASS);
    let sq = b.mul(base[0], base[0]);
    let unit = b.one();
    b.assert_eq(one, unit, CLASS);
    vec![acc, inv, one, d, bar, hi, r, sq]
}

/// `arith` natively over `lanes` and through the op list: each's values, or
/// its refusal.
fn both_arith(lanes: &[u64]) -> (Option<Vec<Fp2>>, Option<Vec<Fp2>>) {
    let advice: Vec<u8> = lanes.iter().flat_map(|x| x.to_le_bytes()).collect();
    let native = Native::new(Tape::new(advice))
        .call("arith", ADVICE_ORIGIN, arith)
        .ok();
    let mut o = Ops::new();
    let out = arith(&mut o);
    let list = o.finish();
    let listed = run(&list, lanes, &[])
        .ok()
        .map(|w| out.iter().map(|&x| ops::value(&w, x)).collect());
    (native, listed)
}

#[test]
fn arithmetic_is_the_native_back_ends() {
    let mut rng = Rng::new(3);
    for _ in 0..8 {
        let mut lanes: Vec<u64> = (0..8).map(|_| rng.next_u64() % A64_C5).collect();
        lanes.extend([rng.next_u64() % A64_C5, rng.next_u64() % (1 << 30)]);
        let (native, listed) = both_arith(&lanes);
        assert!(native.is_some(), "an honest run");
        assert_eq!(native, listed);

        // A lane past its range, the inverse of zero, a lane at p: each refused.
        let mut twins = vec![lanes.clone(), lanes.clone(), lanes.clone()];
        twins[0][9] |= 1 << 30;
        twins[1][..8].iter_mut().for_each(|x| *x = 0);
        twins[2][5] = A64_C5;
        for twin in &twins {
            assert_eq!(both_arith(twin), (None, None), "{twin:?}");
        }
    }
}

/// The conjugate, `x^p` by squaring natively and in RX, is `(x₀, −x₁)` in
/// the list: a subtraction, no product and no range.
#[test]
fn the_conjugate_is_a_subtraction() {
    let list = |conj: bool| {
        let mut o = Ops::new();
        let x = o.load_ext(At::Dp(0), 1)[0];
        if conj {
            o.conj(x);
        }
        o.finish()
    };
    let (plain, conj) = (list(false), list(true));
    assert_eq!(conj[..plain.len()], plain[..]);
    let tail = &conj[plain.len()..];
    assert!(tail.iter().any(|op| matches!(op, Op::Sub(..))), "{tail:?}");
    assert!(
        tail.iter()
            .all(|op| matches!(op, Op::Const(_) | Op::Sub(..))),
        "{tail:?}"
    );
}

// -- GKR -----------------------------------------------------------------------

/// An honest GKR proof of `(f, vars)`'s circuit under P2BN254, its witness
/// the padding row, its challenge slots random: its slots, outputs and proof.
fn gkr_proof(f: u32, vars: u32, rng: &mut Rng) -> (Vec<(u32, Fp2)>, Vec<Fp2>, GkrProof) {
    let a = &family_circuit(f, vars).expect("registered").artifact;
    let mut slots: Vec<(u32, Fp2)> = Vec::new();
    for list in &a.layers {
        let gates = (list.cached.iter().map(|e| &e.gate))
            .chain(list.producing.iter().map(|e| &e.gate))
            .chain(list.enforcing.iter().map(|e| &e.gate));
        for c in gates.flat_map(|g| g.coefficients()) {
            if let Coeff::Challenge(s) = c {
                if !slots.iter().any(|(t, _)| *t == s) {
                    slots.push((s, fp2(rng)));
                }
            }
        }
    }
    let mut ch = ExternalChallenges::new();
    slots.iter().for_each(|&(s, v)| ch.insert(s, v));
    let rows = 1usize << a.trace_vars;
    let base = BaseLayer::new(
        a.committed()
            .into_iter()
            .zip(&a.padding.row)
            .map(|(addr, &x)| (addr, MultilinearPoly::new(PolyBacking::Fp(vec![x; rows]))))
            .collect(),
    );
    let layers = gkr::forward(a, &base, &ch);
    let proof = gkr::prove(a, &layers, &ch, &mut Transcript::of(Suite::P2BN254));
    let top = layers.layers.last().expect("a gate list");
    let outputs = a
        .outputs
        .iter()
        .map(|o| match o {
            PolyAddress::Inner { offset, .. } => top[*offset as usize].get(0),
            other => panic!("an output is a top column, not {other}"),
        })
        .collect();
    (slots, outputs, proof)
}

/// The GKR pass natively and through the op list, `SHARD`'s `gkr` program
/// over a fresh P2BN254 sponge: each's claims (point, then values), or its
/// refusal.
#[allow(clippy::type_complexity)]
fn both_gkr(
    f: u32,
    vars: u32,
    slots: &[(u32, Fp2)],
    outputs: &[Fp2],
    proof: &GkrProof,
) -> (Option<Vec<Fp2>>, Option<Vec<Fp2>>) {
    let a = &family_circuit(f, vars).expect("registered").artifact;
    let mut ch = ExternalChallenges::new();
    slots.iter().for_each(|&(s, v)| ch.insert(s, v));
    let native = gkr_verify::verify(a, proof, outputs, &ch, &mut Transcript::of(Suite::P2BN254))
        .ok()
        .map(|claims| {
            let mut out = claims[0].point.clone();
            out.extend(claims.iter().map(|c| c.value));
            out
        });

    let mut o = Ops::new();
    let ch = Challenges(slots.iter().map(|&(s, v)| (s, o.constant(v))).collect());
    let mut sp = o.fresh();
    let pass = sh::gkr(
        &mut o,
        &mut Literals::new(),
        a,
        &ch,
        &mut sp,
        &mut Cursor(0),
    );
    let list = o.finish();
    let ext = |x: &Fp2| [x.c0.to_u64(), x.c1.to_u64()];
    let mut data: Vec<u64> = outputs.iter().flat_map(ext).collect();
    for layer in proof.layers.iter().rev() {
        data.extend(layer.rounds.iter().flatten().flat_map(ext));
        data.extend(layer.final_evals.iter().flat_map(ext));
    }
    let n = a.committed().len();
    let listed = run(&list, &data, &[]).ok().map(|w| {
        let xs: Vec<X> = pass
            .point
            .iter()
            .chain(&pass.values[..n])
            .copied()
            .collect();
        xs.iter().map(|&x| ops::value(&w, x)).collect()
    });
    (native, listed)
}

#[test]
fn a_gkr_pass_is_gkr_verifys_and_refuses_its_twins() {
    let mut rng = Rng::new(5);
    let small = constants::family::HEIGHT_MENU[0].trailing_zeros();
    let circuits: Vec<(u32, u32)> = (0..constants::family::COUNT)
        .filter_map(|f| family_circuit(f, small).map(|_| (f, small)))
        .collect();
    assert!(circuits.len() >= 4, "several circuits at {small} variables");
    for &(f, vars) in &circuits {
        let (slots, outputs, proof) = gkr_proof(f, vars, &mut rng);
        let (native, listed) = both_gkr(f, vars, &slots, &outputs, &proof);
        assert!(native.is_some(), "({f}, {vars}): an honest proof");
        assert_eq!(native, listed, "({f}, {vars})");

        // An output, each transition's first and last round and its claims.
        let mut twins = vec![(outputs.clone(), proof.clone())];
        twins[0].0[0] += Fp2::ONE;
        for k in 0..proof.layers.len() {
            let rounds = proof.layers[k].rounds.len();
            for (j, c) in [(0, 1), (rounds.wrapping_sub(1), 3)]
                .into_iter()
                .take(rounds.min(2))
            {
                let mut p = proof.clone();
                p.layers[k].rounds[j][c] -= Fp2::ONE;
                twins.push((outputs.clone(), p));
            }
            let mut p = proof.clone();
            p.layers[k].final_evals[0].c1 += Fp::ONE;
            twins.push((outputs.clone(), p));
        }
        // Each as native has it: refused, or accepted with the same claims
        // (a base value no gate of its transition reads, which the opening
        // binds instead).
        let mut refused = 0;
        for (outs, p) in &twins {
            let (native, listed) = both_gkr(f, vars, &slots, outs, p);
            assert_eq!(native, listed, "({f}, {vars})");
            refused += usize::from(native.is_none());
        }
        assert!(
            2 * refused > twins.len(),
            "({f}, {vars}): {refused} refused"
        );
    }
}

// -- W's whole list -----------------------------------------------------------

/// **W's whole list keeps a check constants fail.** `Ops::whole` drops only
/// what no check reads and a reduction's own checks; an equality of two
/// constants apart is neither, so the whole list refuses every witness, as
/// the list does: a lane of W's key held to another constant fails closed
/// in it too. A product no check reads, and its reduction, are dropped.
#[test]
fn the_whole_list_keeps_a_check_constants_fail() {
    let mut o = Ops::new();
    o.whole();
    let x = o.load_ext(At::Dp(0), 2);
    let mut y = x[0];
    for _ in 0..4 {
        y = o.mul(y, x[1]);
    }
    let (one, two) = (o.constant(Fp2::ONE), o.constant(Fp::from_u64(2).into()));
    o.assert_eq(one, two, CLASS);
    let list = o.finish();
    let has = |f: fn(&Op) -> bool| list.iter().any(f);
    assert!(has(|op| matches!(op, Op::Equal(..))), "{list:?}");
    assert!(
        !has(|op| matches!(op, Op::Mul(..) | Op::Div(..))),
        "{list:?}"
    );
    let mut rng = Rng::new(6);
    let lanes: Vec<u64> = (0..4).map(|_| rng.next_u64() % A64_C5).collect();
    assert!(run(&list, &lanes, &[]).is_err());
}

// -- W's record ---------------------------------------------------------------

/// The record lanes of `fixed`, `input` and `journal`, seven bytes a lane,
/// each area zero past its bytes.
fn lanes(fixed: &[u8], input: &[u8], journal: &[u8]) -> Vec<u64> {
    let pack = |bytes: &[u8], n: usize| {
        let mut out: Vec<u64> = bytes
            .chunks(7)
            .map(|c| {
                let mut b = [0u8; 8];
                b[..c.len()].copy_from_slice(c);
                u64::from_le_bytes(b)
            })
            .collect();
        out.resize(n, 0);
        out
    };
    let mut out = pack(fixed, FIXED_LANES);
    out.extend(pack(input, INPUT_LANES));
    out.extend(pack(journal, JOURNAL_LANES));
    out
}

/// `Record::read` of the windows `lanes` make, and the op list's record
/// over them: each's fields, or its refusal.
fn both_record(lanes: &[u64]) -> (Option<Record>, Option<Record>) {
    let window = |ls: &[u64]| -> Vec<u8> {
        let mut out = vec![0u8; 4];
        out.extend(ls.iter().flat_map(|x| x.to_le_bytes()));
        out
    };
    let native = Record::read(&window(&lanes[..IN_LANES]), &window(&lanes[IN_LANES..]));
    let mut o = Ops::new();
    let r = o.record();
    let list = o.finish();
    let listed = run(&list, &[], lanes).ok().map(|w| {
        let word = |x: u32| ops::value(&w, X([x, 0])).c0;
        let id = |ws: &[u32; 8]| verifier_core::ProgramIdentity(ws.map(word));
        let (n_in, n_out) = (
            word(r.n_in).to_u64() as usize,
            word(r.n_out).to_u64() as usize,
        );
        let bytes: Vec<u8> = lanes[FIXED_LANES..]
            .iter()
            .flat_map(|x| x.to_le_bytes()[..7].to_vec())
            .collect();
        Record {
            fam: id(&r.fam).0,
            identity: id(&r.identity),
            claim: pcs_verify::SetupClaim {
                rho: core::array::from_fn(|j| ops::value(&w, r.rho[j])),
                s: ops::value(&w, r.s),
            },
            input: bytes[..n_in].to_vec(),
            journal: bytes[7 * INPUT_LANES..][..n_out].to_vec(),
        }
    });
    (native, listed)
}

#[test]
fn the_record_is_record_reads_and_refuses_what_it_refuses() {
    let mut rng = Rng::new(9);
    let mut fixed = vec![0u8; 7 * FIXED_LANES];
    for chunk in fixed[..496].chunks_mut(8) {
        chunk.copy_from_slice(&(rng.next_u64() % A64_C5).to_le_bytes());
    }
    let bytes =
        |rng: &mut Rng, n: usize| -> Vec<u8> { (0..n).map(|_| rng.next_u64() as u8 | 1).collect() };
    let with = |fixed: &[u8], n_in: usize, n_out: usize| {
        let mut f = fixed.to_vec();
        f[496..500].copy_from_slice(&(n_in as u32).to_le_bytes());
        f[500..504].copy_from_slice(&(n_out as u32).to_le_bytes());
        f
    };
    // Honest, the strings' lengths at every edge.
    for (n_in, n_out) in [(0, 0), (1, 6), (7, 14), (13, 16_379), (308, 16_380)] {
        let (input, journal) = (bytes(&mut rng, n_in), bytes(&mut rng, n_out));
        let ls = lanes(&with(&fixed, n_in, n_out), &input, &journal);
        let (native, listed) = both_record(&ls);
        assert!(native.is_some(), "({n_in}, {n_out}): an honest record");
        assert_eq!(native, listed, "({n_in}, {n_out})");
    }

    let (input, journal) = (bytes(&mut rng, 20), bytes(&mut rng, 100));
    let honest = lanes(&with(&fixed, 20, 100), &input, &journal);
    let mut twins: Vec<(&str, Vec<u64>)> = Vec::new();
    let mut lane = |name, j: usize, x: u64| {
        let mut ls = honest.clone();
        ls[j] ^= x;
        twins.push((name, ls));
    };
    lane("a lane's top byte", 3, 1 << 56);
    lane("an input byte past its string", FIXED_LANES + 2, 1 << 48);
    lane("an input lane past its string", FIXED_LANES + 43, 1);
    lane(
        "a journal byte past its string",
        FIXED_LANES + INPUT_LANES + 14,
        1 << 16,
    );
    lane(
        "the journal's last lane",
        FIXED_LANES + INPUT_LANES + JOURNAL_LANES - 1,
        1,
    );
    let mut field = |name, at: usize, x: u64| {
        let mut f = with(&fixed, 20, 100);
        f[at..at + 8].copy_from_slice(&x.to_le_bytes());
        twins.push((name, lanes(&f, &input, &journal)));
    };
    field("fam's first lane at p", 0, A64_C5);
    field("the identity's lane at p + 5", 64 + 24, A64_C5 + 5);
    field("a coordinate of ρ* at 2^64 − 1", 128 + 16 * 7 + 8, u64::MAX);
    field("s* at p", 480, A64_C5);
    for (n_in, n_out) in [(309, 100), (20, 16_381), (u32::MAX as usize, 0)] {
        twins.push((
            "a length",
            lanes(&with(&fixed, n_in, n_out), &input, &journal),
        ));
    }
    let mut empty = lanes(&with(&fixed, 0, 100), &[], &journal);
    empty[FIXED_LANES] = 1;
    twins.push(("a byte in an empty input", empty));
    for (name, ls) in &twins {
        assert_eq!(both_record(ls), (None, None), "{name}");
    }
}

// -- checks over constants ----------------------------------------------------

/// **A check over constants that fails is kept.** One that constants pass
/// is folded away; one they fail is an op of the list, which refuses every
/// witness: how a lane of W's key, a constant of the list, held to another
/// constant fails closed.
#[test]
fn a_check_constants_fail_refuses_every_witness() {
    let list = |k: u64| {
        let mut o = Ops::new();
        o.load_ext(At::Dp(0), 1);
        let (one, k) = (o.constant(Fp2::ONE), o.constant(Fp::from_u64(k).into()));
        o.assert_eq(one, k, CLASS);
        o.finish()
    };
    let equal = |l: &[Op]| l.iter().filter(|op| matches!(op, Op::Equal(..))).count();
    let (held, failed) = (list(1), list(2));
    assert_eq!(equal(&held), 0, "a check constants pass is folded away");
    assert_eq!(equal(&failed), 1, "one they fail is kept");
    let mut rng = Rng::new(5);
    for _ in 0..4 {
        let lanes = [rng.next_u64() % A64_C5, rng.next_u64() % A64_C5];
        assert!(run(&held, &lanes, &[]).is_ok());
        assert!(run(&failed, &lanes, &[]).is_err());
    }
}
