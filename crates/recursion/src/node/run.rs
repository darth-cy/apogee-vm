//! The node run natively, `docs/spec/recursion.md` §6.2: [`run`] runs §4's
//! steps over the items in order — `START`, each item's calls, a `FLIP`
//! after every phase call, `FINISH` — every one a [`Native`] call over one
//! RAM, the ledger's two slots and the public windows in it. It answers with
//! the journal `FINISH` wrote, the lists beside it, and every call's data and
//! record: the node's verifier without the VM, and the plan's source (§6.5).
//!
//! Each call's data is laid out here as an honest prover lays it — `R`, the
//! blobs the program reads, then its own lanes — from the items and the
//! state the calls before it left. Where an item cannot be laid out (a
//! statement, a proof or an opening of another shape than its key's), the
//! run refuses before the call with the native verifier's class
//! ([`Refusal::Plan`]); everything else is the programs' to refuse
//! ([`Refusal::Call`]).
//!
//! The native run takes no frame list: `START` copies zeros, and nothing
//! reads the frames natively. The plan (D8) builds the list from the calls.

use std::sync::Arc;

use constants::guest_memory::{ADVICE_ORIGIN, PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, GROUPING, SETUP_VARS};
use pcs_verify::SetupClaim;
use transcript::{RATE, WIDTH};
use verifier_core::{
    committed_groups, public_io_words, BlockClaim, BlockProof, GlobalChallenges, NodeInput,
    NodeJournal, NodeLists, OpeningBatch, ProgramIdentity, VerifyError, VerifyingKey,
};

use super::batch as steps;
use super::{
    claim_lanes, close, finish, flip, start, Blob, Layout, Left, CLAIM_LANES, INPUT_LANES,
    JOURNAL_LANES,
};
use crate::builder::LANE_BYTES;
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{self, initial_node, initial_record, native_lanes, Context, Record};
use crate::programs::open::{self, lanes as w, run::Step as OpenStep, Frame};
use crate::programs::opening::run::{check, lay_fold, refused, shapes, Lay};
use crate::programs::opening::{Kind, Plan, Root};
use crate::programs::shard::{self, run::Step as ShardStep, Batch};
use crate::programs::terminal::run::{lay_merge, lay_terminal, merge_transcript};
use crate::programs::terminal::Term;

pub use crate::programs::open::run::Refusal;

/// What a node verifies, in its order (`docs/spec/recursion.md` §6.5).
#[derive(Clone, Copy, Debug)]
pub enum Item<'a> {
    /// A base block under its key, verified whole: `OPEN(0, BASE)`, each
    /// opening batch sunk into `ctx0`, `CLOSE(0)`.
    Block {
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
    },
}

/// One call of the run: its program, the lanes at its data pointer as the
/// plan lays them, and `R` once it ran — `START`'s `R_0`; a `FLIP`'s and
/// `FINISH`'s the record they found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub program: String,
    pub data: Vec<Fp>,
    pub record: Record<Fp>,
}

/// A node's run: the journal `FINISH` wrote into the public output window,
/// the lists beside it, and every call in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub journal: NodeJournal,
    pub lists: NodeLists,
    pub calls: Vec<Call>,
}

/// The node of `input` over `items`, natively, in [`Layout::native`]: its
/// journal, lists and calls, or the first refusal.
pub fn run(input: &NodeInput, items: &[Item]) -> Result<Run, Refusal> {
    run_in(Layout::native(), input, items)
}

/// [`run`] in `layout`.
pub fn run_in(layout: Layout, input: &NodeInput, items: &[Item]) -> Result<Run, Refusal> {
    let setup = match items.first() {
        Some(Item::Block { vk, .. }) => vk.pcs.0.clone(),
        None => Arc::from(Vec::new()),
    };
    let mut r = Runner {
        native: Native::new(Tape::default()),
        layout,
        record: initial_record(&initial_node(input.layer, &input.fam())),
        node: initial_node(input.layer, &input.fam()),
        ctx: [Vec::new(), Vec::new()],
        batch: Vec::new(),
        pending: Vec::new(),
        claim: None,
        setup,
        calls: Vec::new(),
        claims: Vec::new(),
    };
    r.start(input)?;
    for item in items {
        match *item {
            Item::Block { vk, block } => {
                let claim = r.block(&input.admitted, vk, block)?;
                r.claims.push(claim);
            }
        }
    }
    let journal = r.finish()?;
    Ok(Run {
        journal,
        lists: NodeLists {
            claims: r.claims,
            segments: Vec::new(),
        },
        calls: r.calls,
    })
}

/// A call's lanes as the advice's bytes.
fn bytes_of(lanes: &[Fp]) -> Vec<u8> {
    lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect()
}

/// A record of values, as base lanes.
fn base_record(r: &Record<Fp2>) -> Record<Fp> {
    r.map(|v| {
        assert_eq!(v.c1, Fp::ZERO, "a record's lanes are base values");
        v.c0
    })
}

fn digest_of(d: &[Fp2; RATE]) -> transcript::Digest {
    d.map(|x| x.c0)
}

fn u(x: u64) -> Fp {
    Fp::from_u64(x)
}

/// The node's state between calls, as the advice re-supplies it: `R` and
/// each blob it seals, the running claim, and what the run has done.
struct Runner {
    native: Native,
    layout: Layout,
    record: Record<Fp>,
    node: Vec<Fp>,
    ctx: [Vec<Fp>; 2],
    batch: Vec<Fp>,
    pending: Vec<Fp>,
    claim: Option<SetupClaim>,
    /// The setup prefix a merge is proved over (`pcs::setup::merge`).
    setup: Arc<[Fp]>,
    calls: Vec<Call>,
    claims: Vec<BlockClaim>,
}

impl Runner {
    /// One call of `program` over `data` at `ADVICE_ORIGIN`.
    fn exec<T>(
        &mut self,
        program: &str,
        data: &[Fp],
        body: impl FnOnce(&mut Native) -> T,
    ) -> Result<T, Refusal> {
        self.native.tape_mut().advice = bytes_of(data);
        self.native
            .call(program, ADVICE_ORIGIN, body)
            .map_err(Refusal::Call)
    }

    /// A phase call done: it is recorded, then `FLIP` runs.
    fn done(&mut self, program: String, data: Vec<Fp>) -> Result<(), Refusal> {
        self.calls.push(Call {
            program,
            data,
            record: self.record,
        });
        let ledger = self.layout.ledger;
        self.exec("FLIP", &[], |b| flip(b, &ledger))?;
        self.calls.push(Call {
            program: "FLIP".into(),
            data: Vec::new(),
            record: self.record,
        });
        Ok(())
    }

    /// What a node program left: `R′` and each blob it rewrote.
    fn apply(&mut self, left: &Left<Fp2>) {
        self.record = base_record(&left.record);
        for (blob, lanes) in &left.blobs {
            let lanes = native_lanes(lanes);
            match *blob {
                Blob::Node => self.node = lanes,
                Blob::Ctx(k) => self.ctx[k] = lanes,
                Blob::Batch => self.batch = lanes,
                Blob::Pending => self.pending = lanes,
            }
        }
    }

    /// The lanes of `blob`, as the next call reads them.
    fn blob(&self, blob: Blob) -> &[Fp] {
        match blob {
            Blob::Node => &self.node,
            Blob::Ctx(k) => &self.ctx[k],
            Blob::Batch => &self.batch,
            Blob::Pending => &self.pending,
        }
    }

    /// A node program's call: `R`, the blobs `blobs` in order, then `data`.
    fn node_call(
        &mut self,
        program: String,
        blobs: &[Blob],
        data: &[Fp],
        body: impl FnOnce(&mut Native) -> Left<Fp2>,
    ) -> Result<(), Refusal> {
        let mut lanes = self.record.lanes();
        for &blob in blobs {
            lanes.extend_from_slice(self.blob(blob));
        }
        lanes.extend_from_slice(data);
        let left = self.exec(&program, &lanes, body)?;
        self.apply(&left);
        self.done(program, lanes)
    }

    // -- START and FINISH --------------------------------------------------------

    /// `START` over the public input window `input` fills, its frame list
    /// zeros behind the advice's length word.
    fn start(&mut self, input: &NodeInput) -> Result<(), Refusal> {
        let words = public_io_words(&input.to_bytes());
        for (i, &word) in words.iter().enumerate().take(2 * INPUT_LANES) {
            self.native.poke(PUBLIC_INPUT_ORIGIN + 4 * i as u32, word);
        }
        let frames = vec![Fp::ZERO; self.layout.prover_lanes()];
        let mut advice = ((4 + LANE_BYTES as usize * frames.len()) as u32)
            .to_le_bytes()
            .to_vec();
        advice.extend(bytes_of(&frames));
        self.native.tape_mut().advice = advice;
        let layout = self.layout;
        self.native
            .call("START", ADVICE_ORIGIN + 4, |b| start(b, &layout))
            .map_err(Refusal::Call)?;
        self.calls.push(Call {
            program: "START".into(),
            data: frames,
            record: self.record,
        });
        Ok(())
    }

    /// `FINISH`, then the journal it wrote, read back from the public output
    /// window.
    fn finish(&mut self) -> Result<NodeJournal, Refusal> {
        let mut data = self.record.lanes();
        data.extend_from_slice(&self.node);
        match &self.claim {
            Some(c) => data.extend(claim_lanes(c)),
            None => data.extend([Fp::ZERO; CLAIM_LANES]),
        }
        let ledger = self.layout.ledger;
        self.exec("FINISH", &data, |b| finish(b, &ledger))?;
        self.calls.push(Call {
            program: "FINISH".into(),
            data,
            record: self.record,
        });
        let bytes: Vec<u8> = (0..JOURNAL_LANES as u32)
            .flat_map(|j| {
                self.native
                    .peek_lane(PUBLIC_OUTPUT_ORIGIN + LANE_BYTES * j)
                    .to_le_bytes()
            })
            .collect();
        let len = u32::from_le_bytes(bytes[..4].try_into().expect("a word")) as usize;
        Ok(NodeJournal::from_bytes(&bytes[4..4 + len]).expect("FINISH writes a journal"))
    }

    // -- a base block ------------------------------------------------------------

    /// A base block verified whole: `OPEN(0, BASE)`, its batches into
    /// `ctx0`, `CLOSE(0)`; its claim.
    fn block(
        &mut self,
        admitted: &[ProgramIdentity],
        vk: &VerifyingKey,
        block: &BlockProof,
    ) -> Result<BlockClaim, Refusal> {
        let steps = open::run::plan(vk, &block.statement, admitted).map_err(Refusal::Plan)?;
        for step in &steps {
            self.open_step(0, step)?;
        }
        for batch in &block.openings {
            self.batch(vk, block, batch)?;
        }
        let ctx = Context::from_lanes(&self.ctx[0]);
        let ledger = self.layout.ledger;
        self.node_call("CLOSE(0)".into(), &[Blob::Ctx(0), Blob::Node], &[], |b| {
            close(b, &ledger, 0)
        })?;
        Ok(BlockClaim {
            identity: ProgramIdentity(digest_of(&ctx.identity)),
            io: digest_of(&ctx.io),
        })
    }

    /// One call of `OPEN(k)`, laid out as `open::run::Runner` lays it.
    fn open_step(&mut self, k: usize, step: &OpenStep) -> Result<(), Refusal> {
        let mut data = self.record.lanes();
        if !matches!(step, OpenStep::Header { .. }) {
            data.extend_from_slice(&self.ctx[k]);
        }
        if matches!(step, OpenStep::Admit { .. }) {
            data.extend_from_slice(&self.node);
        }
        data.extend(match step {
            OpenStep::Header { data, .. }
            | OpenStep::Identity { data, .. }
            | OpenStep::Admit { data, .. }
            | OpenStep::Family { data, .. }
            | OpenStep::Position { data, .. }
            | OpenStep::End { data } => data.clone(),
            OpenStep::Window { ids } => ids.clone(),
            OpenStep::Input { lanes, .. } | OpenStep::Output { lanes, .. } => lanes.clone(),
            OpenStep::Global => Vec::new(),
        });
        let work = &self.ctx[k];
        let at = |slot: usize| match work.len() {
            open::WORK_LANES => open::position(work, slot),
            _ => 0,
        };
        let [a, c, g] = [at(w::SP_A), at(w::SP_C), at(w::SP_G)];
        let fr = Frame {
            ledger: self.layout.ledger,
            ctx: k,
        };
        let base = frame::BASE;
        let out: frame::Out<Fp2> = self.exec(&step.name(), &data, |b| match step {
            OpenStep::Header { families, .. } => open::header(b, &fr, base, *families),
            OpenStep::Window { ids } => open::window(b, &fr, ids.len(), g),
            OpenStep::Identity { circuit, .. } => open::identity(b, &fr, circuit, a),
            OpenStep::Admit { families, .. } => open::admit(b, &fr, base, *families, a),
            OpenStep::Input { lanes, last } => open::string_in(b, &fr, lanes.len(), a, *last),
            OpenStep::Output { lanes, last } => open::string_out(b, &fr, lanes.len(), a, c, *last),
            OpenStep::Global => open::global(b, &fr, g),
            OpenStep::Family { family, .. } => open::family(b, &fr, *family),
            OpenStep::Position { circuit, .. } => open::position_shard(b, &fr, circuit, g),
            OpenStep::End { .. } => open::statement_end(b, &fr, g),
        })?;
        self.record = base_record(&out.record);
        self.ctx[k] = native_lanes(&out.blob);
        self.done(step.name(), data)
    }

    // -- a batch -------------------------------------------------------------------

    /// The batch transcript's position, which picks a `SHARD`, `FOLD` or
    /// `TERMINAL` call's variant.
    fn at(&self) -> u8 {
        u8::try_from(self.batch[Batch::<()>::LANES - 1 - WIDTH].to_u64())
            .expect("a carried position is at most 8")
    }

    /// One `SHARD` or `WORDS` call, laid out as `shard::run::Runner` lays it:
    /// what a `SHARD` computed.
    fn shard_step(&mut self, step: &ShardStep) -> Result<Option<shard::Shard<Fp2>>, Refusal> {
        let mut data = self.record.lanes();
        data.extend_from_slice(&self.batch);
        match step {
            ShardStep::Shard { data: d, .. } => data.extend(d.iter().map(|&x| u(x))),
            ShardStep::Words { words, .. } => {
                data.extend_from_slice(&self.pending);
                data.extend(words.iter().map(|&x| u(x)));
            }
        }
        let at = self.at();
        let ledger = self.layout.ledger;
        let name = step.name(at);
        let (left, computed) = self.exec(&name, &data, |b| match step {
            ShardStep::Shard { circuit, .. } => {
                let s = shard::shard(b, &ledger, circuit, at);
                (s.left.clone(), Some(s))
            }
            ShardStep::Words {
                string,
                lanes,
                last,
                ..
            } => (shard::words(b, &ledger, *string, *lanes, *last), None),
        })?;
        self.record = base_record(&left.record);
        self.batch = native_lanes(&left.batch);
        self.pending = left
            .pending
            .as_deref()
            .map(native_lanes)
            .unwrap_or_default();
        self.done(name, data)?;
        Ok(computed)
    }

    /// `BATCH(ctx0)` of opening batch `ob` of `block`: `BATCH_BEGIN`, its
    /// shards, its opening, `MERGE`, `BATCH_END(0)`.
    fn batch(
        &mut self,
        vk: &VerifyingKey,
        block: &BlockProof,
        ob: &OpeningBatch,
    ) -> Result<(), Refusal> {
        let public = &block.statement;
        let ledger = self.layout.ledger;
        let ctx = Context::from_lanes(&self.ctx[0]);
        let glob = GlobalChallenges {
            memory: core::array::from_fn(|j| ctx.glob[j]),
            digest: ctx.glob[5],
        };
        let (a, end) = (ob.start, ob.end);
        let proofs = block
            .shards
            .get(a as usize..end as usize)
            .filter(|p| !p.is_empty())
            .ok_or(Refusal::Plan(steps::BATCH_LEN))?;

        // BATCH_BEGIN, the honest advice: the context's block and cursor.
        let mut data: Vec<Fp> = digest_of(&ctx.identity).to_vec();
        for g in ctx.glob {
            data.extend([g.c0, g.c1]);
        }
        data.extend([u(a.into()), u(end.into())]);
        data.extend(digest_of(&ctx.chain));
        self.node_call("BATCH_BEGIN".into(), &[], &data, |b| {
            steps::batch_begin(b, &ledger)
        })?;

        // SHARD and WORDS.
        let plan = shard::run::plan(vk, public, &glob, proofs, a).map_err(Refusal::Plan)?;
        let mut computed = Vec::with_capacity(proofs.len());
        for step in &plan {
            if let Some(s) = self.shard_step(step)? {
                computed.push(s);
            }
        }

        // The opening's shards as `pcs_verify` reads them, and their kinds.
        let mut kinds = Vec::with_capacity(proofs.len());
        let mut parts = Vec::with_capacity(proofs.len());
        for (i, proof) in proofs.iter().enumerate() {
            let j = vk
                .config
                .families
                .iter()
                .position(|(f, _)| *f == proof.family)
                .expect("the shards' plan found the family");
            let circuit = &vk.circuits[j];
            let columns = committed_groups(&circuit.artifact);
            kinds.push(Kind {
                num_vars: circuit.artifact.trace_vars,
                columns,
            });
            let memory = &public.memory_commitments[a as usize + i];
            let commitments: Vec<_> = [memory, &proof.witness_commitment, &vk.setup_commitments[j]]
                .into_iter()
                .zip(columns)
                .filter(|(_, c)| *c > 0)
                .collect();
            parts.push(commitments);
        }
        let shards: Vec<pcs_verify::Shard> = parts
            .into_iter()
            .zip(&computed)
            .map(|(commitments, s)| pcs_verify::Shard {
                commitments,
                point: &s.point,
                values: &s.values,
            })
            .collect();
        self.opening(&kinds, &shards, &ob.opening)?;

        // BATCH_END into ctx0.
        self.node_call(
            "BATCH_END(0)".into(),
            &[Blob::Batch, Blob::Pending, Blob::Ctx(0)],
            &[],
            |b| steps::batch_end(b, &ledger, 0),
        )
    }

    /// The opening of `shards` of `kinds` by `proof`: `ROOT`, a `GROUP` a
    /// group, `ROOT_END`, a `FOLD` a later level, `TERMINAL`, then `MERGE`.
    fn opening(
        &mut self,
        kinds: &[Kind],
        shards: &[pcs_verify::Shard],
        proof: &verifier_core::Opening,
    ) -> Result<(), Refusal> {
        assert_eq!(
            GROUPING,
            Grouping::Shard,
            "a node's batches are grouped by shard"
        );
        let ledger = self.layout.ledger;
        let state = [Blob::Batch, Blob::Pending];
        shapes(shards)?;
        let root = Root::new(kinds, GROUPING).ok_or_else(|| refused("no table plans the batch"))?;
        let schedule = root.plan.schedule.clone();
        check(
            proof.folds.len() == schedule.folds(),
            "the proof has the wrong folds",
        )?;

        let mut wr = Lay::default();
        lay_fold(&root.plan, &proof.folds[0], &mut wr)?;
        let at = self.at();
        self.node_call(format!("ROOT({at})"), &state, &wr.0, |b| {
            steps::root(b, &ledger, &root, at)
        })?;

        for g in 0..root.groups() {
            let group = &schedule.groups[g];
            let sh = &shards[group.shard];
            let columns =
                |c: &[(&pcs_verify::Commitment, usize)]| c.iter().map(|c| c.1).sum::<usize>();
            let from = columns(&sh.commitments[..group.commitments.start]);
            let to = from + columns(&sh.commitments[group.commitments.clone()]);
            let mut wg = Lay::default();
            wg.exts(sh.point);
            wg.exts(&sh.values[from..to]);
            for (c, _) in &sh.commitments[group.commitments.clone()] {
                wg.lanes(&c.0.concat());
            }
            self.node_call(format!("GROUP({g})"), &state, &wg.0, |b| {
                steps::group(b, &ledger, &root, g)
            })?;
        }
        self.node_call("ROOT_END".into(), &state, &[], |b| {
            steps::root_end(b, &ledger, &root)
        })?;

        for h in 1..schedule.folds() {
            let plan = Plan::new(schedule.clone(), h);
            let mut wf = Lay::default();
            for p in &proof.folds[h - 1].successor {
                wf.lanes(p);
            }
            lay_fold(&plan, &proof.folds[h], &mut wf)?;
            let at = self.at();
            self.node_call(format!("FOLD({h}, {at})"), &state, &wf.0, |b| {
                steps::fold(b, &ledger, &schedule, h, at)
            })?;
        }

        let term = Term::new(&schedule);
        let last = proof.folds.last().expect("a proof has its folds");
        let mut wt = Lay::default();
        lay_terminal(&term, &last.successor, &proof.terminal, &mut wt)?;
        lay_merge(SETUP_VARS, &proof.terminal.merge, &mut wt)?;
        let at = self.at();
        self.node_call(format!("TERMINAL({at})"), &state, &wt.0, |b| {
            steps::terminal(b, &ledger, &schedule, at)
        })?;
        self.merge()
    }

    /// `MERGE` of the opening's claim, which `TERMINAL` left in `P`: the
    /// node's first claim, or merged into the running one by a merge the
    /// prover runs (`pcs::setup::merge`).
    fn merge(&mut self) -> Result<(), Refusal> {
        let p = &self.pending;
        let ext = |j: usize| Fp2 {
            c0: p[2 * j],
            c1: p[2 * j + 1],
        };
        let next = SetupClaim {
            rho: core::array::from_fn(ext),
            s: ext(SETUP_VARS),
        };
        let ledger = self.layout.ledger;
        let blobs = [Blob::Batch, Blob::Pending, Blob::Node];
        match self.claim {
            None => {
                self.node_call("MERGE(first)".into(), &blobs, &[], |b| {
                    steps::merge(b, &ledger, true)
                })?;
                self.claim = Some(next);
            }
            Some(running) => {
                let mut t = merge_transcript(&running, &next);
                let (m, merged) = pcs::setup::merge(&mut t, &self.setup, &[running, next]);
                let mut wm = Lay(claim_lanes(&running));
                lay_merge(SETUP_VARS, &m, &mut wm)?;
                self.node_call("MERGE".into(), &blobs, &wm.0, |b| {
                    steps::merge(b, &ledger, false)
                })?;
                self.claim = Some(merged);
            }
        }
        Ok(())
    }
}

/// The class of a run's refusal, or `Ok` for a run that accepted: what check
/// 1 of `docs/spec/recursion.md` §6.6 compares with `verify_block`'s.
pub fn verdict(run: &Result<Run, Refusal>) -> Result<(), VerifyError> {
    match run {
        Ok(_) => Ok(()),
        Err(r) => Err(*r.class()),
    }
}

/// A refused call's failure, where the run refused at a call.
pub fn failure(run: &Result<Run, Refusal>) -> Option<&Fail> {
    match run {
        Err(Refusal::Call(f)) => Some(f),
        _ => None,
    }
}
