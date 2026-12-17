//! The Go circuit's fixtures (`wrap/testdata`), written from V4's three light
//! programs (`tests/ops.rs`): `F_p²` arithmetic, a GKR pass under P2BN254 and
//! W's record. Each is `<name>.ops`, the list's file; `<name>.wit`, its
//! witnesses, the honest one first, then twins `ops::eval` refuses, each a
//! `u32` count and its `u64` data lanes, then the record's alike; and
//! `<name>.want`, wires and the values `eval` gives them, a `u32` and 32
//! bytes each, which the circuit's solver must reproduce. The test fails
//! where the committed files differ; `APOGEE_GO_FIXTURES=write` rewrites them.

use constraints::{family_circuit, Coeff, PolyAddress};
use field::{Fp, Fp2, A64_C5};
use gkr::{BaseLayer, ExternalChallenges};
use poly::{MultilinearPoly, PolyBacking};
use recursion::ops::{self, Op, Ops, X};
use recursion::programs::frame::Cursor;
use recursion::programs::shard::{self as sh, Challenges, Literals};
use recursion::{At, Builder};
use test_support::Rng;
use transcript::{Suite, Transcript};
use verifier_core::wrap::{FIXED_LANES, INPUT_LANES, JOURNAL_LANES};
use verifier_core::VerifyError;

type Witness = (Vec<u64>, Vec<u64>);

/// Holds `name`'s three files to the list, the witnesses and the wanted
/// wires, or writes them; and the honest witness accepted, the twins refused.
fn write(name: &str, list: &[Op], wits: &[Witness], want: &[X]) {
    let w = ops::eval(list, &wits[0].0, &wits[0].1).expect("the honest witness");
    for twin in &wits[1..] {
        assert!(
            ops::eval(list, &twin.0, &twin.1).is_err(),
            "{name}: a twin refused"
        );
    }
    let lanes = |out: &mut Vec<u8>, xs: &[u64]| {
        out.extend((xs.len() as u32).to_le_bytes());
        out.extend(xs.iter().flat_map(|x| x.to_le_bytes()));
    };
    let mut wit = Vec::new();
    for (data, record) in wits {
        lanes(&mut wit, data);
        lanes(&mut wit, record);
    }
    let wires: Vec<u8> = (want.iter().flat_map(|x| x.0))
        .flat_map(|j| [j.to_le_bytes().to_vec(), w[j as usize].to_bytes().to_vec()].concat())
        .collect();
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../wrap/testdata");
    let rewrite = std::env::var("APOGEE_GO_FIXTURES").is_ok_and(|v| v == "write");
    for (ext, bytes) in [("ops", ops::encode(list)), ("wit", wit), ("want", wires)] {
        let path = format!("{dir}/{name}.{ext}");
        if rewrite {
            std::fs::write(&path, bytes).expect("written");
        } else {
            let stale = "stale: rerun with APOGEE_GO_FIXTURES=write";
            assert!(std::fs::read(&path).ok() == Some(bytes), "{path} {stale}");
        }
    }
}

#[test]
fn the_go_fixtures() {
    let class = VerifyError::Malformed("fixture");
    let mut rng = Rng::new(3);

    // `F_p²` arithmetic: products chained past the bound, an inverse, a split
    // and a range; twins with a lane past its range and a lane at p.
    let mut o = Ops::new();
    let xs = o.load_ext(At::Dp(0), 4);
    let base = o.load(At::Dp(64), 2);
    let mut acc = xs[0];
    for _ in 0..6 {
        acc = o.mul(acc, xs[1]);
        acc = o.muladd(acc, xs[2], xs[3]);
    }
    let inv = o.inv(acc, class);
    let one = o.mul(inv, acc);
    let unit = o.one();
    o.assert_eq(one, unit, class);
    let hi = o.split(base[0], 20, class);
    let r = o.range(base[1], 30, class);
    let d = o.sub(xs[0], xs[3]);
    let list = o.finish();
    let mut lanes: Vec<u64> = (0..9).map(|_| rng.next_u64() % A64_C5).collect();
    lanes.push(rng.next_u64() % (1 << 30));
    let mut twins = vec![(lanes.clone(), vec![]); 4];
    twins[1].0[9] |= 1 << 30;
    twins[2].0[5] = A64_C5;
    twins[3].0[..8].fill(0);
    write("arith", &list, &twins, &[acc, inv, one, hi, r, d]);

    // A GKR pass of the smallest registered circuit under P2BN254, its
    // challenge slots random; twins with an output and a round's value moved.
    let vars = constants::family::HEIGHT_MENU[0].trailing_zeros();
    let f = (0..constants::family::COUNT)
        .find(|&f| family_circuit(f, vars).is_some())
        .expect("a circuit");
    let a = &family_circuit(f, vars).expect("registered").artifact;
    let mut slots: Vec<(u32, Fp2)> = Vec::new();
    for c in a.layers.iter().flat_map(|l| {
        (l.cached.iter().map(|e| &e.gate))
            .chain(l.producing.iter().map(|e| &e.gate))
            .chain(l.enforcing.iter().map(|e| &e.gate))
            .flat_map(|g| g.coefficients())
    }) {
        if let Coeff::Challenge(s) = c {
            if !slots.iter().any(|(t, _)| *t == s) {
                let x = |rng: &mut Rng| Fp::from_u64(rng.next_u64());
                slots.push((
                    s,
                    Fp2 {
                        c0: x(&mut rng),
                        c1: x(&mut rng),
                    },
                ));
            }
        }
    }
    let mut ch = ExternalChallenges::new();
    slots.iter().for_each(|&(s, v)| ch.insert(s, v));
    let rows = 1usize << a.trace_vars;
    let base = BaseLayer::new(
        (a.committed().into_iter().zip(&a.padding.row))
            .map(|(addr, &x)| (addr, MultilinearPoly::new(PolyBacking::Fp(vec![x; rows]))))
            .collect(),
    );
    let layers = gkr::forward(a, &base, &ch);
    let proof = gkr::prove(a, &layers, &ch, &mut Transcript::of(Suite::P2BN254));
    let top = layers.layers.last().expect("a gate list");
    let ext = |x: &Fp2| [x.c0.to_u64(), x.c1.to_u64()];
    let mut data: Vec<u64> = (a.outputs.iter())
        .flat_map(|o| match o {
            PolyAddress::Inner { offset, .. } => ext(&top[*offset as usize].get(0)),
            other => panic!("({f}, {vars}): an output is a top column, not {other}"),
        })
        .collect();
    for layer in proof.layers.iter().rev() {
        data.extend(layer.rounds.iter().flatten().flat_map(ext));
        data.extend(layer.final_evals.iter().flat_map(ext));
    }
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
    let mut twins = vec![(data.clone(), vec![]); 3];
    twins[1].0[0] = (twins[1].0[0] + 1) % A64_C5;
    twins[2].0[2 * a.outputs.len() + 1] = (twins[2].0[2 * a.outputs.len() + 1] + 1) % A64_C5;
    let n = a.committed().len();
    let want: Vec<X> = pass
        .point
        .iter()
        .chain(&pass.values[..n])
        .copied()
        .collect();
    write("gkr", &list, &twins, &want);

    // W's record, its input 308 bytes and its journal 1,000; twins with a
    // lane's top byte, a byte past the journal, fam's first word at p and a
    // journal past its bound.
    let mut o = Ops::new();
    let r = o.record();
    let list = o.finish();
    let pack = |bytes: &[u8], n: usize| -> Vec<u64> {
        let mut out: Vec<u64> = (bytes.chunks(7))
            .map(|c| c.iter().rev().fold(0, |x, &b| x << 8 | u64::from(b)))
            .collect();
        out.resize(n, 0);
        out
    };
    let words: Vec<u64> = (0..62).map(|_| rng.next_u64() % A64_C5).collect();
    let record = |rng: &mut Rng, word0: u64, n_in: usize, n_out: usize| {
        let mut fixed: Vec<u8> = (words.iter().enumerate())
            .flat_map(|(j, &w)| if j == 0 { word0 } else { w }.to_le_bytes())
            .collect();
        fixed.extend((n_in as u32).to_le_bytes());
        fixed.extend((n_out as u32).to_le_bytes());
        let mut bytes = |n| (0..n).map(|_| rng.next_u64() as u8).collect::<Vec<u8>>();
        let mut out = pack(&fixed, FIXED_LANES);
        out.extend(pack(&bytes(n_in), INPUT_LANES));
        out.extend(pack(&bytes(n_out), JOURNAL_LANES));
        (vec![], out)
    };
    let mut wits = vec![record(&mut rng, words[0], 308, 1_000); 3];
    wits[1].1[3] |= 1 << 56;
    wits[2].1[FIXED_LANES + INPUT_LANES + 143] |= 1 << 8;
    wits.push(record(&mut rng, A64_C5, 308, 1_000));
    wits.push(record(&mut rng, words[0], 308, 16_381));
    let want: Vec<X> = (r.fam.iter().chain(&r.identity).chain([&r.n_in, &r.n_out]))
        .map(|&w| X([w, 0]))
        .chain(r.rho.iter().copied())
        .chain([r.s])
        .collect();
    write("record", &list, &wits, &want);
}
