//! W's statement check (`docs/spec/recursion.md` §6.7): `verify_block` at
//! layer 256 up to its opening, as one op list of the node's own programs
//! run under [`Ops`] as a node runs a child's block (`crate::node::run`):
//! `BATCH_BEGIN`, a `STATEMENT`, `SHARD` and `SHARD_END` a position and
//! `WORDS` a public window's, `BATCH_END(ctx0)`, `OPEN(0, NODE)`'s steps and
//! `CLOSE(0, NODE)`, whose closing holds the block (C2–C5; C5 is B5).
//!
//! The list holds `R` between calls and lays each call's data as the run
//! does: a blob as the wires the call before left, the proof's lanes on the
//! data tape, W's key's lanes as constants — where `OPEN` digests them under
//! A64 (W13), `BATCH_BEGIN`'s identity and `kt`, each `SHARD`'s setup
//! digest and key path — and W's windows as its record's lanes. The opening is
//! Akita-G's, which [`Opening`] hands on: in its place the batch, every
//! position verified and no walk pending, moves to `END`, as `MERGE` leaves
//! it.

use constants::recursion::{phase, seal};
use constants::{K, MAX_LAYER};
use field::Fp;
use transcript::{Digest, RATE, WIDTH};
use verifier_core::{
    derive_global_phase, fam_digest, global_commit_bounded, key_entry, BlockProof, ClosingInputs,
    VerifyError, VerifyingKey, KEY_SLOTS, ZERO_DIGEST,
};

use super::{Ops, RecordWires, Sponge, Wire, X, ZERO};
use crate::builder::{Builder, Lane};
use crate::node::{batch, take, Blob, Left, Sink};
use crate::programs::frame::{self, initial_node, Record, NODE, ORDER};
use crate::programs::open::{run as open_run, Frame};
use crate::programs::shard::run::{self as shards, Step};
use crate::programs::shard::{self, Batch, Pending, G_S_AT, KEY_DEPTH};

/// What Akita-G discharges (V4c): W's record, `ρ*` and `s*` among it; the
/// batch transcript after O1 and every shard's O2; each shard's claims.
#[derive(Clone, Debug)]
pub struct Opening {
    pub record: RecordWires,
    pub sponge: Sponge,
    pub shards: Vec<ShardClaim>,
}

/// A shard's claims as `SHARD` computed them (step 8), its point and
/// values, on its memory commitment (the statement's) and its witness
/// commitment (the proof's), each's lanes as the list read them; its setup
/// commitment is W's key's.
#[derive(Clone, Debug)]
pub struct ShardClaim {
    pub family: u32,
    pub point: Vec<X>,
    pub values: Vec<X>,
    pub memory: Vec<Wire>,
    pub witness: Vec<Wire>,
}

/// W's statement check of `block` under `vk` into `o`, W's record its
/// windows' lanes: the opening's input; or the class a plan refuses the
/// block with before any op, as `verify_block` refuses it.
pub fn statement(
    o: &mut Ops,
    vk: &VerifyingKey,
    block: &BlockProof,
) -> Result<Opening, VerifyError> {
    let (public, layer) = (&block.statement, MAX_LAYER);
    let glob = derive_global_phase(vk, public, layer)?;
    block.check(vk)?;
    let n = block.shards.len() as u32;
    let starts = global_commit_bounded(vk, public, layer, K).1.starts;
    let start = match (&block.openings[..], starts.first()) {
        ([b], Some(s)) if b.start == 0 && b.end == n => *s,
        _ => return Err(VerifyError::Statement("W's block is one batch")),
    };
    let positions = shards::positions(&vk.config, public, &start, n);
    let io = [&public.input[..], &public.output[..]];
    let plan = shards::plan(vk, &positions, io, &glob, &block.shards, &start)?;
    let admitted = [vk.identity];
    let opens = open_run::plan(vk, &ClosingInputs::of(public), &admitted, NODE, layer)?;
    let record = o.record();
    let (levels, ledger) = (key_tree(o, vk), frame::ledger(0, 0));

    // R_0 of a node admitting W alone, its node blob constants.
    let node = initial_node(layer, &fam_digest(&admitted));
    let mut bl = Blobs {
        node: node.iter().map(|&x| o.lane(x)).collect(),
        ..Blobs::default()
    };
    let z = [X([ZERO; 2]); RATE];
    let node = o.sealed(seal::NODE, &node);
    let idle = o.base(phase::IDLE);
    o.hold(
        Record {
            phase: idle,
            node,
            ctx: [z; 2],
            batch: z,
        }
        .lanes(),
    );

    // BATCH_BEGIN(K): the block, [0, n), the walk's state at 0; W's key's
    // identity and root `kt` constants, the values closing holds them to (C2).
    let key = vk.identity.0.iter().chain(&levels[KEY_DEPTH][0]);
    let mut data: Vec<Wire> = key.map(|&x| o.lane(x)).collect();
    let mut taped: Vec<Fp> = (glob.memory.iter().chain([&glob.digest]))
        .flat_map(|g| [g.c0, g.c1])
        .collect();
    taped.extend([Fp::ZERO, Fp::from_u64(n.into())]);
    taped.extend(shards::sponge_lanes(&start.global));
    taped.extend(start.cursor.lanes());
    data.extend(taped.into_iter().map(|x| o.tape(x)));
    let left = call(o, &[&data], |o| batch::batch_begin(o, &ledger, K as usize));
    bl.node_left(o, &left);

    // Each position's calls, and the claims its SHARD computes.
    let (mut shards_out, mut memory, mut done) = (Vec::new(), Vec::new(), 0);
    for step in &plan {
        let pos = |o: &Ops, lanes: &[Wire], at: usize| o.known(lanes[at]).map(|x| x.to_u64() as u8);
        let mut parts = vec![bl.batch.clone()];
        let mut witness = Vec::new();
        match step {
            Step::Statement { data, .. } => {
                let data = tape(o, data);
                memory = data[2..].to_vec();
                parts.push(data);
            }
            Step::Shard { data, .. } => {
                let (i, mut data) = (shards_out.len(), data.clone());
                let f = positions[i].family as usize;
                let path = (0..KEY_DEPTH).flat_map(|d| levels[d][(f >> d) ^ 1]);
                data.splice(RATE..RATE * (1 + KEY_DEPTH), path.map(|x| x.to_u64()));
                // W's key's setup digest and path constants: their seals
                // and the root's check are the list's constants.
                let (key, rest) = data.split_at(RATE * (1 + KEY_DEPTH));
                let mut wires: Vec<Wire> = key.iter().map(|&x| o.lane(Fp::from_u64(x))).collect();
                wires.extend(tape(o, rest));
                let data = wires;
                let w = RATE * (1 + KEY_DEPTH) + 2;
                let lanes = block.shards[i]
                    .witness_commitment
                    .0
                    .iter()
                    .map(Vec::len)
                    .sum::<usize>();
                witness = data[w..w + lanes].to_vec();
                parts.extend([bl.pending.clone(), bl.cursor.clone(), data]);
                done = 0;
            }
            Step::ShardEnd => parts.push(bl.pending.clone()),
            Step::Words {
                string,
                lanes,
                words,
                ..
            } => {
                let window = match words.len() {
                    0 => Vec::new(),
                    m => o.window(*string == shard::OUTPUT_STRING)[7 * done / 4..][..m].to_vec(),
                };
                done += lanes;
                parts.extend([bl.pending.clone(), window]);
            }
        }
        let parts: Vec<&[Wire]> = parts.iter().map(Vec::as_slice).collect();
        let (left, computed) = match step {
            Step::Words {
                string,
                lanes,
                last,
                ..
            } => {
                let at = pos(o, &bl.pending, Pending::<()>::LANES - 1 - WIDTH);
                let at = at.expect("a walk carries its sponge's position");
                call(o, &parts, |o| {
                    (shard::words(o, &ledger, *string, *lanes, *last, at), None)
                })
            }
            _ => {
                let at = pos(o, &bl.batch, Batch::<()>::LANES - 1 - WIDTH);
                let at = at.expect("B carries its sponge's position");
                let g = pos(o, &bl.batch, G_S_AT).unwrap_or(start.global.at as u8);
                call(o, &parts, |o| shards::exec(o, &ledger, step, at, g))
            }
        };
        bl.batch = o.lanes_of(&left.batch);
        bl.pending = left
            .pending
            .as_deref()
            .map(|l| o.lanes_of(l))
            .unwrap_or_default();
        if let Some(c) = &left.cursor {
            bl.cursor = o.lanes_of(&c.iter().map(|&x| Lane::Base(x)).collect::<Vec<_>>());
        }
        if let Some(s) = computed {
            bl.walk = s.walk.as_deref().map(|l| o.lanes_of(l)).unwrap_or_default();
            shards_out.push(ShardClaim {
                family: positions[shards_out.len()].family,
                point: s.point,
                values: s.values,
                memory: memory.clone(),
                witness,
            });
        }
        if matches!(step, Step::ShardEnd) {
            bl.pending = std::mem::take(&mut bl.walk);
        }
    }

    // Akita-G's place: the batch at END, every position verified, no walk.
    let sponge = o.parked[&bl.batch[Batch::<()>::LANES - WIDTH..]].clone();
    let [b, s] = [2, 3].map(|j| X([bl.batch[j], ZERO]));
    o.assert_eq(s, b, ORDER);
    let pending = Batch::<()>::LANES - 1 - WIDTH - RATE;
    for &w in &bl.batch[pending..pending + RATE] {
        o.assert_zero(X([w, ZERO]), ORDER);
    }
    bl.batch[0] = o.lane(Fp::from_u64(batch::stage::END));
    let mut r = Record::from_lanes(o.held());
    let lanes: Vec<Lane<X>> = bl.batch.iter().map(|&w| Lane::Base(X([w, ZERO]))).collect();
    r.batch = frame::seal_lanes(o, seal::BATCH, &lanes);
    o.hold(r.lanes());
    let left = call(o, &[&bl.batch], |o| {
        batch::batch_end_to(o, &ledger, Sink::Ctx(0))
    });
    bl.node_left(o, &left);

    // OPEN(0, NODE): W's key's lanes constants, but the exit status, z_n
    // and the boundary, the statement's.
    let fr = Frame { ledger, ctx: 0 };
    let (mut walk, mut work, mut hand) = (Vec::new(), Vec::new(), Vec::new());
    for step in &opens {
        let data = step.data();
        let taped = |j: usize| match step {
            open_run::Step::Header { .. } => j == 0,
            open_run::Step::Key { .. } => j + 1 == data.len(),
            open_run::Step::Boundary { .. } => true,
            _ => false,
        };
        let data: Vec<Wire> = (0..data.len())
            .map(|j| {
                if taped(j) {
                    o.tape(data[j])
                } else {
                    o.lane(data[j])
                }
            })
            .collect();
        let parts: Vec<&[Wire]> = match step {
            open_run::Step::Header { .. } => vec![&bl.ctx, &data],
            open_run::Step::Boundary { .. } => vec![&walk, &data],
            open_run::Step::Admit { .. } => vec![&walk, &work, &bl.node, &data],
            open_run::Step::End => vec![&walk, &work, &hand, &bl.ctx],
            _ => vec![&walk, &work, &data],
        };
        let lanes: Vec<Fp> = walk
            .iter()
            .map(|&w| o.known(w).unwrap_or(Fp::ZERO))
            .collect();
        let at = open_run::positions(&lanes);
        let left = call(o, &parts, |o| step.run(o, &fr, at));
        walk = o.lanes_of(&left.walk);
        if let Some(l) = &left.work {
            work = o.lanes_of(l);
        }
        if let Some(l) = &left.hand {
            hand = o.lanes_of(l);
        }
        if let Some(l) = &left.context {
            (bl.ctx, work, hand) = (o.lanes_of(l), Vec::new(), Vec::new());
        }
    }

    // CLOSE(0, NODE): C2–C5.
    call(o, &[&bl.ctx], |o| take::close(o, &ledger));
    Ok(Opening {
        record,
        sponge,
        shards: shards_out,
    })
}

/// The node's blobs between calls, as wires.
#[derive(Default)]
struct Blobs {
    node: Vec<Wire>,
    batch: Vec<Wire>,
    pending: Vec<Wire>,
    cursor: Vec<Wire>,
    walk: Vec<Wire>,
    ctx: Vec<Wire>,
}

impl Blobs {
    /// What a node program left.
    fn node_left(&mut self, o: &mut Ops, left: &Left<X>) {
        for (blob, lanes) in &left.blobs {
            let lanes = o.lanes_of(lanes);
            match blob {
                Blob::Node => self.node = lanes,
                Blob::Batch => self.batch = lanes,
                Blob::Pending => self.pending = lanes,
                Blob::Cursor => self.cursor = lanes,
                Blob::Ctx(0) => self.ctx = lanes,
                other => panic!("W's check keeps no {other:?}"),
            }
        }
    }
}

/// The call of `body` on `R`'s place, then `parts`, at its data pointer.
fn call<T>(o: &mut Ops, parts: &[&[Wire]], body: impl FnOnce(&mut Ops) -> T) -> T {
    let mut lanes = vec![ZERO; Record::<()>::LANES];
    parts.iter().for_each(|p| lanes.extend_from_slice(p));
    o.frame(lanes);
    body(o)
}

fn tape(o: &mut Ops, data: &[u64]) -> Vec<Wire> {
    data.iter().map(|&x| o.tape(Fp::from_u64(x))).collect()
}

/// The key root's levels under the list's own seals, leaves first: the `kt`
/// and the paths `BATCH_BEGIN` and `SHARD` read, as `key_root` and
/// `key_path` make them under A64.
fn key_tree(o: &mut Ops, vk: &VerifyingKey) -> Vec<Vec<Digest>> {
    let seal = |o: &mut Ops, lanes: &[Fp]| {
        let d = o.sealed(seal::KEY, lanes);
        d.map(|x| o.known(x.0[0]).expect("a seal of constants is constant"))
    };
    let mut level: Vec<Digest> = (0..KEY_SLOTS as u32)
        .map(|f| key_entry(vk, f).map_or(ZERO_DIGEST, |e| seal(o, &e)))
        .collect();
    let mut levels = vec![level.clone()];
    while level.len() > 1 {
        level = level.chunks(2).map(|p| seal(o, &p.concat())).collect();
        levels.push(level.clone());
    }
    levels
}
