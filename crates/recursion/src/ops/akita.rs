//! Akita-G as one op list (`pcs_verify::verify_g`; `docs/spec/recursion.md`
//! §6.7), and W's whole check: Akita-R's fold programs run under [`Ops`],
//! each fold's groups at once, its successor's lanes passed on and `σ_S`
//! read from the setup (`Weigh::sigma_direct`); the exact terminal; then
//! [`wrap`], the statement and the opening in one list.
//!
//! Each fold's and the terminal's messages lie in a frame of the data tape,
//! laid as the RX programs' are; the challenges' members, the prefix values
//! and the response's fields are taped where the list reads them.

use constants::transcript_tags::PCS_MESSAGE;
use field::{Fp, Fp2, Fr};
use pcs_verify::params::{Profile, Schedule};
use pcs_verify::proof::{Proof, Scan, Terminal as Messages};
use pcs_verify::relation::view;
use pcs_verify::verify::{isqrt, rice_decode, rice_k};
use pcs_verify::{setup_need, Commitment, Shard};
use verifier_core::wrap::Record;
use verifier_core::{committed_groups, BlockProof, VerifyError, VerifyingKey};

use super::{bitlen, fr, statement, Op, Ops, Sponge, Wire, FR, X, ZERO};
use crate::builder::{Builder, Class};
use crate::programs::frame::Cursor;
use crate::programs::open::run::Refusal;
use crate::programs::opening::arith::{bit, eq_table};
use crate::programs::opening::run::{check, degrees, lay_fold, shapes, Lay};
use crate::programs::opening::terms::{kappa, Open, Weigh};
use crate::programs::opening::{
    block_challenges, close, head, pack, sum_into, tail, Passed, Plan, Successor,
};
use crate::programs::terminal::{before, evaluation, Term, EVALUATION, IMAGES, PARTIALS};

const PREFIX: Class = VerifyError::Opening("the prefix values do not give the setup claim");

/// A shard's claims as the list holds them: its point, its values and each
/// commitment's payloads' lanes, in order.
#[derive(Clone, Debug)]
pub struct Claims {
    pub point: Vec<X>,
    pub values: Vec<X>,
    pub commitments: Vec<Vec<Wire>>,
}

/// A fold's group as it reads it: its claims' point and values, and its
/// slices' payloads.
struct In {
    point: Vec<X>,
    values: Vec<X>,
    slices: Vec<Vec<X>>,
}

fn base(ws: &[Wire]) -> Vec<X> {
    ws.iter().map(|&w| X([w, ZERO])).collect()
}

fn refused(r: Refusal) -> VerifyError {
    match r {
        Refusal::Plan(e) => e,
        Refusal::Call(_) => unreachable!("a plan refuses before any call"),
    }
}

/// `lanes` on the data tape as the next call's frame.
fn frame(o: &mut Ops, lanes: &[Fp]) {
    let ws = lanes.iter().map(|&x| o.tape(x)).collect();
    o.frame(ws);
}

/// Fold `plan` (`verify::fold` under Akita-G), its messages in its frame:
/// Akita-R's head and tail, every block's challenge, each group's local
/// terms and targets, `κ̃`, `σ_S` from `setup` and the fused close.
fn fold(o: &mut Ops, plan: &Plan, sp: &mut Sponge, ins: &[In], setup: &[Fp]) -> Passed<X> {
    let (mut cur, l) = (Cursor(0), plan.level().clone());
    let h = head(o, plan, sp, &mut cur, (&ins[0].point, ins[0].values[0]));
    let t = tail(o, plan, sp, &mut cur);
    let family = (l.family, l.method, l.stride());
    // `α` reduced once, here, below `2^64`: its powers, its ladder's base
    // and the weights' Horner steps take it in product after product, and
    // at its drawn width, near `2^127`, each product would be wider,
    // reduced more often and over more bits.
    let alpha = o.reduce(t.alpha);
    let chal = block_challenges(o, family, alpha, h.root, h.nonce, 0, plan.layout.blocks);
    let mut w = Weigh::new(o, plan, alpha, &t.r2, &t.tau1, &[]);
    let zero = o.zero();
    let (mut local, mut target, mut trace) = (zero, zero, None);
    for (g, gi) in ins.iter().enumerate() {
        let open = match &h.traced {
            None => pack(o, plan, g, h.zeta, &gi.point, &gi.values),
            Some(tr) => Open::Trace {
                rho_pack: tr.rho_pack.clone(),
                rho_pos: tr.rho_pos.clone(),
                rho_blk: tr.rho_blk.clone(),
                theta: tr.theta,
                value: tr.value,
            },
        };
        let ga = &plan.layout.groups[g];
        let parts = w.local_group(o, g, &chal[ga.first..ga.first + ga.blocks], &open);
        local = sum_into(o, local, &parts);
        let x = w.targets_group(o, g, &gi.slices, &open);
        target = o.add(target, x);
        trace = h.traced.as_ref().map(|_| open);
    }
    let norm = l.s_max.map(|_| (t.eta, t.range.point.as_slice()));
    let shared = w.local_shared(o, trace.as_ref(), norm);
    local = sum_into(o, local, &shared);
    let opened = w.targets_opening(o, &h.openings);
    target = o.add(target, opened);
    target = o.muladd(t.gamma, t.range.s, target);
    if let Some(z) = t.range.z {
        target = o.muladd(t.eta, z, target);
    }
    let kappa = kappa(o, &plan.layout, &t.range.point, &t.r2, t.gamma, t.zeta_bin);
    let sigma = w.sigma_direct(o, setup);
    close(o, t.fused, target, t.value, local, sigma, kappa);
    Passed {
        point: t.r2,
        value: t.value,
        successor: t.successor,
    }
}

/// `Σ_i c_i·v_i` in `R_d`, `c_i`'s coefficients its wires `e_i` less 2: a
/// coefficient a `LIN` of the products `e_{i,s}·v_i[u]` and of the `v_i`.
fn ring_sum(o: &mut Ops, e: &[Vec<Wire>], v: &[Vec<Wire>], d: usize) -> Vec<X> {
    let prods: Vec<Vec<Wire>> = (e.iter().zip(v))
        .map(|(ei, vi)| (0..d * d).map(|j| o.mul_w(ei[j / d], vi[j % d])).collect())
        .collect();
    (0..d)
        .map(|l| {
            let (mut ks, mut xs) = (Vec::new(), Vec::new());
            for (pi, vi) in prods.iter().zip(v) {
                for s in 0..d {
                    let (u, sign) = match s <= l {
                        true => (l - s, Fp::ONE),
                        false => (l + d - s, -Fp::ONE),
                    };
                    ks.extend([sign, -(sign + sign)]);
                    xs.extend([X([pi[s * d + u], ZERO]), X([vi[u], ZERO])]);
                }
            }
            o.dot(&ks, &xs)
        })
        .collect()
}

/// The exact terminal (`verify::terminal_at` with the setup) on the claim
/// `last` passes on, its messages in its frame: the images, the tensor
/// reduction, the partials, the nonce and the root; the response's fields
/// `z + Z` on the data tape, each below `2^w`, absorbed `k` a lane;
/// `‖z‖² ≤ S_max`, which holds each field to `2Z` as well; (159) row by row
/// and (160) in `R_d`, `A_term` the setup's; and (161).
fn terminal(o: &mut Ops, term: &Term, sp: &mut Sponge, last: &Passed<X>, z: &[i64], setup: &[Fp]) {
    let tm = &term.tm;
    let (d, m, blocks) = (tm.d_a, tm.m, term.blocks());
    let pre = before(o, term, sp, last, &mut Cursor(0));
    let (w, k, _) = term.lanes();
    let top = isqrt(tm.s_max) as i64;
    let f: Vec<Wire> = z
        .iter()
        .map(|&x| o.tape_small((x + top) as u64, w))
        .collect();
    let lanes: Vec<X> = (f.chunks(k))
        .map(|c| {
            let terms = c
                .iter()
                .enumerate()
                .map(|(i, &x)| (x, 1u64 << (w as usize * i)));
            X([o.push(Op::Lin(terms.collect()), w * k as u32, true), ZERO])
        })
        .collect();
    o.append_scalars(sp, PCS_MESSAGE, &lanes);
    let zw = o.konst(fr(top as u128));
    let squares: Vec<(Wire, Fr)> = (f.iter())
        .map(|&x| {
            let t = o.push(Op::Sub(x, zw), u32::from(FR), false);
            (o.push(Op::Mul(t, t), u32::from(FR), false), fr(1))
        })
        .collect();
    let norm = o.fr_lin(&squares);
    let s_max = fr(tm.s_max);
    let kw = o.konst(s_max);
    let left = o.push(Op::Sub(kw, norm), u32::from(FR), false);
    o.check(Op::Range(left, bitlen(s_max)));

    let ch: Vec<Vec<Wire>> = (0..blocks as u32)
        .map(|i| o.member(pre.root, pre.nonce, i, tm.family))
        .collect();
    let (fx, zf) = (base(&f), Fp::from_u64(top as u64));
    for row in 0..tm.n_a {
        let images: Vec<Vec<Wire>> = (0..blocks)
            .map(|i| {
                (0..d)
                    .map(|l| pre.images[(i * tm.n_a + row) * d + l].0[0])
                    .collect()
            })
            .collect();
        let ct = ring_sum(o, &ch, &images, d);
        for (l, &c) in ct.iter().enumerate() {
            let mut ks = Vec::with_capacity(m * d);
            for j in 0..m {
                let a = view(setup, m, d, row, j);
                ks.extend((0..d).map(|t| match t <= l {
                    true => a[l - t],
                    false => -a[l + d - t],
                }));
            }
            let off: Fp = ks.iter().fold(Fp::ZERO, |acc, &x| acc + x);
            let az = o.dot(&ks, &fx);
            let shift = o.constant(Fp2::from(-(zf * off)));
            let az = o.add(az, shift);
            o.assert_eq(az, c, IMAGES);
        }
    }
    let partials: Vec<Vec<Wire>> = (pre.partials.iter())
        .map(|e| e.iter().map(|x| x.0[0]).collect())
        .collect();
    let ce = ring_sum(o, &ch, &partials, d);
    // `ψ(a)·z = a.c0·z + a.c1·(X^{d/4} − X^{3d/4})·z`, `a = eq(ρ_pos, x)`.
    let eq_pos = eq_table(o, &pre.traced.rho_pos);
    let a: Vec<[Wire; 2]> = eq_pos.iter().map(|x| x.0.map(|c| o.red(c))).collect();
    let prods: Vec<[Vec<Wire>; 2]> = (a.iter().enumerate())
        .map(|(x, ax)| ax.map(|c| (0..d).map(|t| o.mul_w(c, f[x * d + t])).collect()))
        .collect();
    for (l, &c) in ce.iter().enumerate() {
        let at = |q: usize| match l >= q {
            true => (l - q, Fp::ONE),
            false => (l + d - q, -Fp::ONE),
        };
        let ((t1, s1), (t3, s3)) = (at(d / 4), at(3 * d / 4));
        let (mut ks, mut xs) = (Vec::new(), Vec::new());
        for (ax, px) in a.iter().zip(&prods) {
            ks.extend([Fp::ONE, s1, -s3, -zf, -(zf * (s1 - s3))]);
            xs.extend(base(&[px[0][l], px[1][t1], px[1][t3], ax[0], ax[1]]));
        }
        let az = o.dot(&ks, &xs);
        o.assert_eq(c, az, PARTIALS);
    }
    let lhs = evaluation(o, &pre);
    o.assert_eq(lhs, pre.traced.value, EVALUATION);
}

/// The terminal's messages up to its response as `before` reads them, its
/// images the last fold's successor, and the response decoded from its
/// Rice code.
fn lay_terminal(term: &Term, p: &Messages, w: &mut Lay) -> Result<Vec<i64>, Refusal> {
    let tm = &term.tm;
    check(
        p.tensor.rounds.len() + 1 == term.vars(),
        "the tensor reduction has the wrong rounds",
    )?;
    degrees(&p.tensor.rounds, 2)?;
    w.exts(&p.tensor.partials);
    w.rounds(&p.tensor.rounds);
    check(
        p.partials.len() == term.blocks(),
        "the terminal has the wrong partials",
    )?;
    check(
        p.partials.iter().all(|e| e.len() == tm.d_a),
        "a terminal partial has the wrong length",
    )?;
    p.partials.iter().for_each(|e| w.lanes(e));
    w.lanes(&[Fp::from_u64(p.nonce.into())]);
    check(
        p.quotients.is_empty() && p.setup == Scan::default(),
        "an Akita-G terminal carries a quotient or a scan",
    )?;
    let n = term.coefficients();
    let k = rice_k(tm);
    let max_unary = ((2 * isqrt(n as u128 * tm.s_max)) >> k) as usize + n;
    rice_decode(&p.response, n, k, max_unary).map_err(|e| Refusal::Plan(VerifyError::Opening(e)))
}

/// Akita-G's check of `proof` (`pcs_verify::verify_g`) into `o`, the batch
/// transcript `sp` at O3: `shards` the batch's as its plan reads them, the
/// prefix group's last with `prefix`, and `claims` theirs as the list holds
/// them but the prefix group's; `prefix` W's `ρ*` and `s*`, at whose first
/// coordinates the prefix columns open to the proof's two values. Refuses at
/// its plan what `verify_g` refuses before any message, or a message whose
/// count or length is not its schedule's.
pub fn verify_g(
    o: &mut Ops,
    mut sp: Sponge,
    setup: &[Fp],
    shards: &[Shard],
    mut claims: Vec<Claims>,
    prefix: Option<(&[X], X)>,
    proof: &Proof,
) -> Result<(), VerifyError> {
    match prefix {
        Some((rho, s)) => {
            let msg = "the opening has not two prefix values";
            check(proof.prefix.len() == 2, msg).map_err(refused)?;
            let v: Vec<X> = (proof.prefix.iter())
                .map(|x| X([o.tape(x.c0), o.tape(x.c1)]))
                .collect();
            o.append_ext(&mut sp, PCS_MESSAGE, &v);
            let at = bit(o, rho[rho.len() - 1], v[0], v[1]);
            o.assert_eq(at, s, PREFIX);
            let c = &shards.last().expect("the prefix group").commitments[0].0;
            let lanes = c.0.iter().flatten().map(|&x| o.lane(x)).collect();
            claims.push(Claims {
                point: rho[..rho.len() - 1].to_vec(),
                values: v,
                commitments: vec![lanes],
            });
        }
        None => {
            let msg = "the opening has prefix values";
            check(proof.prefix.is_empty(), msg).map_err(refused)?
        }
    }
    let s = Schedule::plan_in(Profile::G, &shapes(shards).map_err(refused)?)
        .map_err(|r| VerifyError::Opening(r.message()))?;
    let msg = "the setup is shorter than the schedule's views";
    check(setup.len() >= setup_need(&s), msg).map_err(refused)?;
    let msg = "the proof has the wrong folds";
    check(proof.folds.len() == s.folds(), msg).map_err(refused)?;
    let root = Plan::new(s.clone(), 0);
    let mut ins: Vec<In> = Vec::new();
    for (g, gr) in s.groups.iter().enumerate() {
        let (sh, c) = (&shards[gr.shard], &claims[gr.shard]);
        let columns = |r: &[(&Commitment, usize)]| r.iter().map(|c| c.1).sum::<usize>();
        let from = columns(&sh.commitments[..gr.commitments.start]);
        let to = from + columns(&sh.commitments[gr.commitments.clone()]);
        let lens = root.inputs(g).into_iter().map(|(_, len)| len);
        let lanes = c.commitments[gr.commitments.clone()].iter().zip(lens);
        ins.push(In {
            point: c.point.clone(),
            values: c.values[from..to].to_vec(),
            slices: lanes
                .flat_map(|(ws, len)| ws.chunks(len).map(base))
                .collect(),
        });
    }
    let mut last = None;
    for (h, f) in proof.folds.iter().enumerate() {
        let plan = Plan::new(s.clone(), h);
        if let Some(Passed {
            point,
            value,
            successor: Successor::Lanes(xs),
        }) = last.take()
        {
            let len = plan.inputs(0)[0].1;
            let slices = xs.chunks(len).map(<[X]>::to_vec).collect();
            ins = vec![In {
                point,
                values: vec![value],
                slices,
            }];
        }
        let mut lay = Lay::default();
        lay_fold(&plan, f, &mut lay).map_err(refused)?;
        frame(o, &lay.0);
        last = Some(fold(o, &plan, &mut sp, &ins, setup));
    }
    let term = Term::new(&s);
    let mut lay = Lay::default();
    let z = lay_terminal(&term, &proof.terminal, &mut lay).map_err(refused)?;
    frame(o, &lay.0);
    let last = last.expect("an opening has at least one fold");
    terminal(o, &term, &mut sp, &last, &z, setup);
    Ok(())
}

/// W's whole check, `verifier::verify_wrap`, into `o` over `record`, W's
/// record's lanes: the statement ([`statement::statement`]), then Akita-G
/// on its shards' claims and the prefix group at the record's `ρ*` and `s*`
/// (`reduce::open_batch`), in the batch transcript the statement leaves at
/// O3. A refusal is its plan's, before any op of the opening.
pub fn wrap(
    o: &mut Ops,
    vk: &VerifyingKey,
    block: &BlockProof,
    record: Vec<u64>,
) -> Result<(), VerifyError> {
    let statement = VerifyError::Statement;
    let prefix = vk.prefix.as_ref();
    let prefix = prefix.ok_or(statement("the key is not W's: it has no prefix group"))?;
    o.solve_over(record);
    let opening = statement::statement(o, vk, block)?;
    let public = &block.statement;
    let r = Record::read(&public.input, &public.output);
    let r = r.ok_or(statement("W's statement is not a record"))?;
    let most = opening
        .shards
        .iter()
        .map(|c| c.point.len().max(c.values.len()));
    let zeros = vec![Fp2::ZERO; most.max().unwrap_or(0).max(2)];
    let (mut shards, mut claims) = (Vec::new(), Vec::new());
    for ((i, proof), c) in block.shards.iter().enumerate().zip(&opening.shards) {
        let f = (vk.config.families.iter()).position(|(f, _)| *f == proof.family);
        let f = f.ok_or(statement("an opening batch's proof is of no config family"))?;
        let setup = &vk.setup_commitments[f];
        let lanes: Vec<Wire> = setup.0.iter().flatten().map(|&x| o.lane(x)).collect();
        let commitments: [(&Commitment, Vec<Wire>); 3] = [
            (&public.memory_commitments[i], c.memory.clone()),
            (&proof.witness_commitment, c.witness.clone()),
            (setup, lanes),
        ];
        let groups = commitments
            .into_iter()
            .zip(committed_groups(&vk.circuits[f].artifact));
        let (native, wires): (Vec<_>, Vec<_>) = groups
            .filter(|(_, columns)| *columns > 0)
            .map(|((c, ws), columns)| ((c, columns), ws))
            .unzip();
        shards.push(Shard {
            commitments: native,
            point: &zeros[..c.point.len()],
            values: &zeros[..c.values.len()],
        });
        claims.push(Claims {
            point: c.point.clone(),
            values: c.values.clone(),
            commitments: wires,
        });
    }
    shards.push(Shard {
        commitments: vec![(prefix, 2)],
        point: &r.claim.rho[..r.claim.rho.len() - 1],
        values: &zeros[..2],
    });
    let (setup, record) = (vk.pcs.prefix(), &opening.record);
    let prefix = Some((&record.rho[..], record.s));
    verify_g(
        o,
        opening.sponge,
        setup,
        &shards,
        claims,
        prefix,
        &block.openings[0].opening,
    )
}
