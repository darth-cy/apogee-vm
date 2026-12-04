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
//! statement, a proof or an opening of another shape than its key's, a batch
//! its shape does not embed), the run refuses before the call with the
//! native verifier's class ([`Refusal::Plan`]); everything else is the
//! programs' to refuse ([`Refusal::Call`]).
//!
//! Every batch is opened under a shape of the class's **menu**
//! (`docs/spec/recursion.md` §5.1): `ROOT(𝔰)`, `PROFILE(𝔰)`, `GROUP(𝔰, g)`
//! and `ROOT_END(𝔰)` are that shape's, a padding position laid out as its
//! padding shard (`verifier_core::Padding`). A batch under no shape or under
//! one off the menu has no program: the run refuses it before `START`,
//! [`Refusal::Menu`].
//!
//! The native run takes no frame list: `START` copies zeros, and nothing
//! reads the frames natively. The plan (`crate::plan`) builds the list from
//! the calls, each named by `crate::table::names` as the table names its
//! program: an `OPEN` call by its context and positions, a batch's `ROOT`,
//! `PROFILE`, `GROUP` and `ROOT_END` by its shape's index in the menu, its
//! `FOLD` and `TERMINAL` by its root class. A walk of a child's claims or
//! segments runs in calls of powers of two, then an empty last call.
//!
//! A segment's sink is the item's where it names one, and otherwise the
//! honest prover's: `ctx1` where it is open for the segment's block, its
//! `identity` and `glob`, and the node's `segs` otherwise (§6.2).
//!
//! [`run_watched`] shows a test each call's lanes before the call runs on
//! them, to alter as a prover lying in the advice would (§6.6 item 2).

use std::ops::Range;
use std::sync::Arc;

use constants::guest_memory::{ADVICE_ORIGIN, PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use field::{Fp, Fp2};
use pcs_verify::params::{Grouping, GROUPING, SETUP_VARS};
use pcs_verify::SetupClaim;
use transcript::{Digest, RATE, WIDTH};
use verifier_core::node::legacy::{record_chain, NodeJournal, NodeLists, Segment};
use verifier_core::{
    committed_groups, derive_global_phase, public_io_words, BatchShape, BlockClaim, BlockProof,
    GlobalChallenges, NodeInput, OpeningBatch, Padding, ProgramIdentity, PublicInputs, ShardProof,
    VerifyError, VerifyingKey,
};

use super::batch as steps;
use super::take::{self, Seg, JOURNAL_WORDS};
use super::{
    claim_lanes, close, finish, flip, start, Blob, Layout, Left, Sink, CLAIM_LANES, INPUT_LANES,
    JOURNAL_LANES,
};
use crate::builder::LANE_BYTES;
use crate::native::{Fail, Native, Tape};
use crate::programs::frame::{self, initial_node, initial_record, native_lanes, Context, Record};
use crate::programs::open::{self, run::Step as OpenStep, Frame};
use crate::programs::opening::run::{check, lay_fold, refused, shapes, Lay};
use crate::programs::opening::{Kind, Plan, Root};
use crate::programs::response::{last_lanes, pieces, walk_lanes};
use crate::programs::shard::{self, run::Step as ShardStep, Batch};
use crate::programs::terminal::run::{lay_merge, lay_split, lay_walk, merge_transcript};
use crate::programs::terminal::Term;
use crate::table::{names, TAKE_SIZES};

pub use crate::programs::open::run::Refusal;

/// What a node verifies, in its order (`docs/spec/recursion.md` §6.2, §6.5).
#[derive(Clone, Copy, Debug)]
pub enum Item<'a> {
    /// A base block under its key, verified whole: `OPEN(0, BASE)`, each
    /// opening batch sunk into `ctx0`, `CLOSE(0)`.
    Block {
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
    },
    /// One opening batch of a base block, as a leaf takes it: `BATCH`, its
    /// segment sunk into `sink`, or as the run routes it where `None`. The
    /// statement lays out the shards' records; `glob` and `chain_a`, `h_a`,
    /// are the advice's, as the segment states them (`docs/spec/proof.md`
    /// §10.2). [`Item::batch_of`] makes one from a proved block.
    Batch {
        vk: &'a VerifyingKey,
        public: &'a PublicInputs,
        glob: GlobalChallenges,
        chain_a: Digest,
        shards: &'a [ShardProof],
        batch: &'a OpeningBatch,
        sink: Option<Sink>,
    },
    /// A child node's proof under its key, with the lists beside it:
    /// `OPEN(0, NODE)`, its batches into `ctx0`, `CLOSE(0, NODE)` and the
    /// takeover, its segments sunk into `sinks`, one a segment, or as the run
    /// routes them where `None`.
    Child {
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
        lists: &'a NodeLists,
        sinks: Option<&'a [Sink]>,
    },
    /// A closing's start: `OPEN(1, BASE)` of a base block's statement and
    /// key, its segments then sunk into `ctx1`.
    Open {
        vk: &'a VerifyingKey,
        public: &'a PublicInputs,
    },
    /// A closing's end: `CLOSE(1)`, the block's claim.
    Close,
}

impl<'a> Item<'a> {
    /// Opening batch `k` of `block` under `vk`, a leaf's item: the statement's
    /// `glob` at layer 0 and its record chain at the batch's start, routed.
    /// `derive_global_phase`'s refusal where it refuses the statement, and a
    /// batch not of the statement's shards `BATCH_LEN`.
    pub fn batch_of(
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
        k: usize,
    ) -> Result<Item<'a>, VerifyError> {
        let public = &block.statement;
        let glob = derive_global_phase(vk, public, 0)?;
        let batch = block.openings.get(k).ok_or(steps::BATCH_LEN)?;
        let (a, b) = (batch.start as usize, batch.end as usize);
        let shards = block
            .shards
            .get(a..b)
            .filter(|s| !s.is_empty())
            .ok_or(steps::BATCH_LEN)?;
        // Each position's roots, its proof's first two outputs: the
        // statement lists none.
        let roots = block
            .shards
            .iter()
            .map(|p| match p.outputs.get(..2) {
                Some(&[read, write]) => Ok([read, write]),
                _ => Err(steps::BATCH_LEN),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let chain_a = *record_chain(vk, public, &roots)
            .get(a)
            .ok_or(steps::BATCH_LEN)?;
        Ok(Item::Batch {
            vk,
            public,
            glob,
            chain_a,
            shards,
            batch,
            sink: None,
        })
    }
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

/// The node of `input` of a class whose menu is `menu` over `items`,
/// natively, in [`Layout::native`]: its journal, lists and calls, or the
/// first refusal.
pub fn run(input: &NodeInput, menu: &[Vec<Kind>], items: &[Item]) -> Result<Run, Refusal> {
    run_in(Layout::native(), input, menu, items)
}

/// The batches `items` open, in order: each block's and child's, and each
/// batch item.
fn opened<'a>(items: &[Item<'a>]) -> Vec<&'a OpeningBatch> {
    let mut out = Vec::new();
    for item in items {
        match *item {
            Item::Block { block, .. } | Item::Child { block, .. } => {
                out.extend(block.openings.iter());
            }
            Item::Batch { batch, .. } => out.push(batch),
            Item::Open { .. } | Item::Close => {}
        }
    }
    out
}

/// The shape `batch` is opened under, where it is one of `menu`'s: what
/// `ROOT(𝔰)`, `GROUP(𝔰, g)` and `ROOT_END(𝔰)` are compiled for. The format
/// opens every batch as its shards stand, under no shape
/// (`docs/spec/proof.md` §5.1), so no batch is on a menu: these programs are
/// the fixed statement order's, which the K-shard stage 3 replaces with the
/// generic opening, and every batch is [`Refusal::Menu`] here.
pub fn on_menu<'b>(menu: &[Vec<Kind>], batch: &'b OpeningBatch) -> Result<&'b BatchShape, Refusal> {
    let _ = (menu, batch);
    Err(Refusal::Menu(None))
}

/// [`run`] in `layout`.
pub fn run_in(
    layout: Layout,
    input: &NodeInput,
    menu: &[Vec<Kind>],
    items: &[Item],
) -> Result<Run, Refusal> {
    run_with(layout, input, menu, items, None)
}

/// What [`run_watched`] shows of each call before it runs: the call's index
/// in [`Run::calls`], its program, and the lanes laid out at its data
/// pointer, which the watcher may change in place, as a prover lying in the
/// advice would.
pub type Watch = Box<dyn FnMut(usize, &str, &mut [Fp])>;

/// [`run_in`], every call but `START` shown to `watch` before it runs and
/// run on the lanes `watch` leaves (`docs/spec/recursion.md` §6.6 item 2):
/// a test lays out the advice of a run that refuses from the calls `watch`
/// saw, the refused one last, and holds the RX run of an altered advice to
/// the native one. [`Run::calls`] holds the lanes each call ran on.
pub fn run_watched(
    layout: Layout,
    input: &NodeInput,
    menu: &[Vec<Kind>],
    items: &[Item],
    watch: Watch,
) -> Result<Run, Refusal> {
    run_with(layout, input, menu, items, Some(watch))
}

/// [`run_in`], each call shown to `watch` where there is one.
fn run_with(
    layout: Layout,
    input: &NodeInput,
    menu: &[Vec<Kind>],
    items: &[Item],
    watch: Option<Watch>,
) -> Result<Run, Refusal> {
    // A batch no program of the class verifies, before any call.
    for batch in opened(items) {
        on_menu(menu, batch)?;
    }
    let setup = items
        .iter()
        .find_map(|item| match item {
            Item::Block { vk, .. }
            | Item::Batch { vk, .. }
            | Item::Child { vk, .. }
            | Item::Open { vk, .. } => Some(vk.pcs.0.clone()),
            Item::Close => None,
        })
        .unwrap_or_else(|| Arc::from(Vec::new()));
    let mut r = Runner {
        native: Native::new(Tape::default()),
        layout,
        menu: menu.to_vec(),
        record: initial_record(&initial_node(input.layer, &input.fam())),
        node: initial_node(input.layer, &input.fam()),
        ctx: [Vec::new(), Vec::new()],
        batch: Vec::new(),
        work: Vec::new(),
        hand: Vec::new(),
        pending: Vec::new(),
        side: Vec::new(),
        walk: Vec::new(),
        claim: None,
        setup,
        calls: Vec::new(),
        claims: Vec::new(),
        segments: Vec::new(),
        watch,
        laid: None,
    };
    r.start(input)?;
    for item in items {
        match *item {
            Item::Block { vk, block } => {
                let claim = r.block(&input.admitted, vk, block)?;
                r.claims.push(claim);
            }
            Item::Batch {
                vk,
                public,
                glob,
                chain_a,
                shards,
                batch,
                sink,
            } => {
                let head = Head {
                    identity: vk.identity.0,
                    glob,
                    chain_a,
                };
                let sink = sink.unwrap_or_else(|| r.route(&head.identity, &glob));
                r.batch(vk, public, &head, shards, batch, sink)?;
            }
            Item::Child {
                vk,
                block,
                lists,
                sinks,
            } => r.child(&input.admitted, vk, block, lists, sinks)?,
            Item::Open { vk, public } => {
                let steps = open::run::plan(vk, public, &input.admitted).map_err(Refusal::Plan)?;
                for step in &steps {
                    r.open_step(1, step)?;
                }
            }
            Item::Close => {
                let claim = r.close_base(1)?;
                r.claims.push(claim);
            }
        }
    }
    let journal = r.finish()?;
    Ok(Run {
        journal,
        lists: NodeLists {
            claims: r.claims,
            segments: r.segments,
        },
        calls: r.calls,
    })
}

/// What `BATCH_BEGIN` reads: the block's identity, `glob` and the record
/// chain at the batch's start.
#[derive(Clone, Copy, Debug)]
struct Head {
    identity: Digest,
    glob: GlobalChallenges,
    chain_a: Digest,
}

impl Head {
    /// An open context's: its block and its cursor's chain.
    fn of(ctx: &[Fp]) -> Head {
        let c = Context::from_lanes(ctx);
        Head {
            identity: digest_of(&c.identity),
            glob: GlobalChallenges {
                memory: core::array::from_fn(|j| c.glob[j]),
                digest: c.glob[5],
            },
            chain_a: digest_of(&c.chain),
        }
    }
}

/// `n` entries as a walk's calls take them: [`TAKE_SIZES`], powers of two
/// up to `TAKE_MAX`, largest first.
fn powers(mut n: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for size in TAKE_SIZES {
        while n >= size {
            out.push(size);
            n -= size;
        }
    }
    out
}

/// A walk of `n` entries (`docs/spec/recursion.md` §4.4): calls of powers of
/// two, then one empty last call that holds the chain and the count, so the
/// table holds a walk's programs at six sizes and its end. Each call's range
/// and whether it is the last.
fn walk(n: usize) -> Vec<(Range<usize>, bool)> {
    let mut out = Vec::new();
    let mut at = 0;
    for size in powers(n) {
        out.push((at..at + size, false));
        at += size;
    }
    out.push((n..n, true));
    out
}

/// A walk of segments to `sinks`: each run of one sink in calls of powers of
/// two, then the empty last call, into `segs`. Each call's range, sink and
/// whether it is the last.
fn runs(sinks: &[Sink]) -> Vec<(Range<usize>, Sink, bool)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < sinks.len() {
        let mut end = at + 1;
        while end < sinks.len() && sinks[end] == sinks[at] {
            end += 1;
        }
        for size in powers(end - at) {
            out.push((at..at + size, sinks[at], false));
            at += size;
        }
    }
    out.push((at..at, Sink::Segs, true));
    out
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
    /// The class's menu, whose index names a shape's programs.
    menu: Vec<Vec<Kind>>,
    record: Record<Fp>,
    node: Vec<Fp>,
    ctx: [Vec<Fp>; 2],
    /// The blob `R.batch` seals: the batch blob while a batch runs, the walk
    /// blob while `OPEN` does (`docs/spec/recursion.md` §3.4).
    batch: Vec<Fp>,
    /// `OPEN`'s work blob, which its walk blob seals, and the hand-off
    /// `BOUNDARY` left beside it.
    work: Vec<Fp>,
    hand: Vec<Fp>,
    pending: Vec<Fp>,
    side: Vec<Fp>,
    /// A public window's walk blob, from its `SHARD` until its `SHARD_END`.
    walk: Vec<Fp>,
    claim: Option<SetupClaim>,
    /// The setup prefix a merge is proved over (`pcs::setup::merge`).
    setup: Arc<[Fp]>,
    calls: Vec<Call>,
    claims: Vec<BlockClaim>,
    segments: Vec<Segment>,
    /// [`run_watched`]'s watcher, shown each call before it runs.
    watch: Option<Watch>,
    /// The lanes the call in progress runs on, where the watcher saw them:
    /// what its [`Call`] keeps.
    laid: Option<Vec<Fp>>,
}

impl Runner {
    /// One call of `program` over `data` at `ADVICE_ORIGIN`, or over what
    /// the watcher made of it where there is one.
    fn exec<T>(
        &mut self,
        program: &str,
        data: &[Fp],
        body: impl FnOnce(&mut Native) -> T,
    ) -> Result<T, Refusal> {
        let advice = match self.watch.as_mut() {
            None => bytes_of(data),
            Some(watch) => {
                let mut laid = data.to_vec();
                watch(self.calls.len(), program, &mut laid);
                let advice = bytes_of(&laid);
                self.laid = Some(laid);
                advice
            }
        };
        self.native.tape_mut().advice = advice;
        self.native
            .call(program, ADVICE_ORIGIN, body)
            .map_err(Refusal::Call)
    }

    /// A phase call done: it is recorded, then `FLIP` runs.
    fn done(&mut self, program: String, data: Vec<Fp>) -> Result<(), Refusal> {
        self.calls.push(Call {
            program,
            data: self.laid.take().unwrap_or(data),
            record: self.record,
        });
        let ledger = self.layout.ledger;
        self.exec(names::FLIP, &[], |b| flip(b, &ledger))?;
        self.calls.push(Call {
            program: names::FLIP.into(),
            data: self.laid.take().unwrap_or_default(),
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
                Blob::Side => self.side = lanes,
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
            Blob::Side => &self.side,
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
            .call(names::START, ADVICE_ORIGIN + 4, |b| start(b, &layout))
            .map_err(Refusal::Call)?;
        self.calls.push(Call {
            program: names::START.into(),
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
        self.exec(names::FINISH, &data, |b| finish(b, &ledger))?;
        self.calls.push(Call {
            program: names::FINISH.into(),
            data: self.laid.take().unwrap_or(data),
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
        self.batches(vk, block)?;
        self.close_base(0)
    }

    /// Every opening batch of `block`, the block `ctx0` holds, into `ctx0`:
    /// first B3 for all of them, each shape embedding its batch, as
    /// `verify_block` holds them before any shard.
    fn batches(&mut self, vk: &VerifyingKey, block: &BlockProof) -> Result<(), Refusal> {
        block.check(vk).map_err(Refusal::Plan)?;
        for ob in &block.openings {
            let proofs = block
                .shards
                .get(ob.start as usize..ob.end as usize)
                .filter(|p| !p.is_empty())
                .ok_or(Refusal::Plan(steps::BATCH_LEN))?;
            let head = Head::of(&self.ctx[0]);
            self.batch(vk, &block.statement, &head, proofs, ob, Sink::Ctx(0))?;
        }
        Ok(())
    }

    /// `CLOSE(k)` of the `BASE` context `ctx_k`: its claim.
    fn close_base(&mut self, k: usize) -> Result<BlockClaim, Refusal> {
        if self.ctx[k].len() != Context::<()>::LANES {
            return Err(Refusal::Plan(frame::ORDER));
        }
        let ctx = Context::from_lanes(&self.ctx[k]);
        let ledger = self.layout.ledger;
        self.node_call(names::close(k), &[Blob::Ctx(k), Blob::Node], &[], |b| {
            close(b, &ledger, k)
        })?;
        Ok(BlockClaim {
            identity: ProgramIdentity(digest_of(&ctx.identity)),
            io: digest_of(&ctx.io),
        })
    }

    /// The honest sink of a segment of `identity` under `glob`: `ctx1` where
    /// it is open for that block, the node's `segs` otherwise.
    fn route(&self, identity: &Digest, glob: &GlobalChallenges) -> Sink {
        if self.ctx[1].len() == Context::<()>::LANES {
            let h = Head::of(&self.ctx[1]);
            if h.identity == *identity && h.glob == *glob {
                return Sink::Ctx(1);
            }
        }
        Sink::Segs
    }

    // -- a child ---------------------------------------------------------------------

    /// A child node's proof: `OPEN(0, NODE)` at the layer its input names,
    /// its batches into `ctx0`, `CLOSE(0, NODE)`, `TAKE` over its journal,
    /// `MERGE` of its claim, then its lists' walks.
    fn child(
        &mut self,
        admitted: &[ProgramIdentity],
        vk: &VerifyingKey,
        block: &BlockProof,
        lists: &NodeLists,
        sinks: Option<&[Sink]>,
    ) -> Result<(), Refusal> {
        let public = &block.statement;
        let layer = public
            .input
            .get(..4)
            .map_or(0, |w| u32::from_le_bytes(w.try_into().expect("four bytes")));
        let steps = open::run::plan_node(vk, public, admitted, layer).map_err(Refusal::Plan)?;
        for step in &steps {
            self.open_step(0, step)?;
        }
        self.batches(vk, block)?;

        let ledger = self.layout.ledger;
        let state = [Blob::Ctx(0), Blob::Node];
        self.node_call(names::CLOSE_NODE.into(), &state, &[], |b| {
            take::close(b, &ledger)
        })?;
        let words = open::run::words(&public.output, JOURNAL_WORDS);
        self.node_call(names::TAKE.into(), &state, &words, |b| {
            take::take(b, &ledger)
        })?;
        let journal =
            NodeJournal::from_bytes(&public.output).map_err(|_| Refusal::Plan(take::JOURNAL))?;
        self.take_merge(&journal.setup)?;

        for (range, last) in walk(lists.claims.len()) {
            let n = range.len();
            let data: Vec<Fp> = lists.claims[range].iter().flat_map(|c| c.lanes()).collect();
            self.node_call(names::take_claims(n, last), &state, &data, |b| {
                take::claims(b, &ledger, n, last)
            })?;
        }
        self.claims.extend_from_slice(&lists.claims);

        let routed: Vec<Sink> = match sinks {
            Some(s) => s.to_vec(),
            None => lists
                .segments
                .iter()
                .map(|s| self.route(&s.identity.0, &s.glob))
                .collect(),
        };
        assert_eq!(
            routed.len(),
            lists.segments.len(),
            "a sink for every segment"
        );
        for (range, sink, last) in runs(&routed) {
            let n = range.len();
            let into = match sink {
                Sink::Segs => Blob::Node,
                Sink::Ctx(k) => Blob::Ctx(k),
            };
            let segments = &lists.segments[range];
            let data: Vec<Fp> = segments.iter().flat_map(|s| s.lanes()).collect();
            let name = names::take_segments(n, sink, last);
            self.node_call(name, &[Blob::Ctx(0), into], &data, |b| {
                take::segments(b, &ledger, n, sink, last)
            })?;
            if sink == Sink::Segs {
                self.segments.extend_from_slice(segments);
            }
        }
        Ok(())
    }

    /// The takeover's `MERGE` of the journal's claim `next`: the node's
    /// first claim, or merged into the running one.
    fn take_merge(&mut self, next: &SetupClaim) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let mut data = claim_lanes(next);
        data.extend_from_slice(&self.node);
        match self.claim {
            None => {
                self.node_call(
                    names::take_merge(true).into(),
                    &[Blob::Ctx(0)],
                    &data,
                    |b| take::merge(b, &ledger, true),
                )?;
                self.claim = Some(*next);
            }
            Some(running) => {
                let mut t = merge_transcript(&running, next);
                let (m, merged) = pcs::setup::merge(&mut t, &self.setup, &[running, *next]);
                let mut wm = Lay(claim_lanes(&running));
                lay_merge(SETUP_VARS, &m, &mut wm)?;
                data.extend(wm.0);
                self.node_call(
                    names::take_merge(false).into(),
                    &[Blob::Ctx(0)],
                    &data,
                    |b| take::merge(b, &ledger, false),
                )?;
                self.claim = Some(merged);
            }
        }
        Ok(())
    }

    /// One call of `OPEN(k)`, laid out as `open::run::Runner` lays it: the
    /// walk blob in `R.batch`'s place, `ctx_k` written by `STATEMENT_END`.
    fn open_step(&mut self, k: usize, step: &OpenStep) -> Result<(), Refusal> {
        let data = step.advice(
            &self.record,
            &self.batch,
            &self.work,
            &self.node,
            &self.hand,
        );
        let [a, c, g] = open::run::positions(&self.batch, &self.work);
        let fr = Frame {
            ledger: self.layout.ledger,
            ctx: k,
        };
        let name = step.program(k, [a, c, g]);
        let out: open::Left<Fp2> = self.exec(&name, &data, |b| step.run(b, &fr, [a, c, g]))?;
        self.record = base_record(&out.record);
        self.batch = native_lanes(&out.walk);
        if let Some(work) = &out.work {
            self.work = native_lanes(work);
        }
        if let Some(hand) = &out.hand {
            self.hand = native_lanes(hand);
        }
        if let Some(ctx) = &out.context {
            self.ctx[k] = native_lanes(ctx);
            self.work.clear();
            self.hand.clear();
        }
        self.done(name, data)
    }

    // -- a batch -------------------------------------------------------------------

    /// The batch transcript's position, which picks a `SHARD_END`, `ROOT`,
    /// `FOLD` or `TERMINAL` call's variant.
    fn at(&self) -> u8 {
        u8::try_from(self.batch[Batch::<()>::LANES - 1 - WIDTH].to_u64())
            .expect("a carried position is at most 8")
    }

    /// One `SHARD`, `SHARD_END` or `WORDS` call, laid out as
    /// `shard::run::Runner` lays it: what a `SHARD` computed.
    fn shard_step(&mut self, step: &ShardStep) -> Result<Option<shard::Shard<Fp2>>, Refusal> {
        let mut data = self.record.lanes();
        data.extend_from_slice(&self.batch);
        match step {
            ShardStep::Shard { data: d, .. } => data.extend(d.iter().map(|&x| u(x))),
            ShardStep::ShardEnd => data.extend_from_slice(&self.pending),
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
                let s = shard::shard(b, &ledger, circuit);
                (s.left.clone(), Some(s))
            }
            ShardStep::ShardEnd => (shard::shard_end(b, &ledger, at), None),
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
        if let Some(s) = &computed {
            self.walk = s.walk.as_deref().map(native_lanes).unwrap_or_default();
        }
        if matches!(step, ShardStep::ShardEnd) {
            self.pending = std::mem::take(&mut self.walk);
        }
        self.done(name, data)?;
        Ok(computed)
    }

    /// `BATCH(sink)` of opening batch `ob`, its shards `proofs`, of the
    /// block of statement `public` under `vk`: `BATCH_BEGIN` from `head`, its
    /// shards, its opening, `MERGE`, `BATCH_END(sink)`.
    fn batch(
        &mut self,
        vk: &VerifyingKey,
        public: &PublicInputs,
        head: &Head,
        proofs: &[ShardProof],
        ob: &OpeningBatch,
        sink: Sink,
    ) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let glob = head.glob;
        let (a, end) = (ob.start, ob.end);
        if proofs.is_empty() || proofs.len() as u64 != u64::from(end.wrapping_sub(a)) {
            return Err(Refusal::Plan(steps::BATCH_LEN));
        }
        // The shape the fixed order's programs open the batch under: none,
        // the format having none ([`on_menu`]).
        let shape = on_menu(&[], ob)?;
        let statement = |why| Refusal::Plan(VerifyError::Statement(why));
        let kinds = proofs
            .iter()
            .map(|p| Kind::of_family(vk, p.family))
            .collect::<Option<Vec<Kind>>>()
            .ok_or(statement("an opening batch's proof is of no config family"))?;
        shape.embeds(&kinds).map_err(statement)?;

        // BATCH_BEGIN: the block and the chain at a.
        let mut data: Vec<Fp> = head.identity.to_vec();
        for g in glob.memory.iter().chain([&glob.digest]) {
            data.extend([g.c0, g.c1]);
        }
        data.extend([u(a.into()), u(end.into())]);
        data.extend(head.chain_a);
        self.node_call(names::BATCH_BEGIN.into(), &[], &data, |b| {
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

        // The opening's positions as `pcs_verify` reads them
        // (`verify_opening_batch`'s list): each marked one the next shard,
        // its commitments by its circuit's groups, and every other its
        // kind's padding shard, formed once the planner plans the shape.
        let mut parts = Vec::with_capacity(proofs.len());
        for (i, proof) in proofs.iter().enumerate() {
            let j = vk
                .config
                .families
                .iter()
                .position(|(f, _)| *f == proof.family)
                .expect("the shards' plan found the family");
            let columns = committed_groups(&vk.circuits[j].artifact);
            let memory = &public.memory_commitments[a as usize + i];
            let commitments: Vec<_> = [memory, &proof.witness_commitment, &vk.setup_commitments[j]]
                .into_iter()
                .zip(columns)
                .filter(|(_, c)| *c > 0)
                .collect();
            parts.push(commitments);
        }
        let padding = Padding::new(shape).ok_or_else(|| refused("no table plans the batch"))?;
        let mut marked =
            parts
                .into_iter()
                .zip(&computed)
                .map(|(commitments, s)| pcs_verify::Shard {
                    commitments,
                    point: &s.point,
                    values: &s.values,
                });
        let positions: Vec<pcs_verify::Shard> = shape
            .kinds
            .iter()
            .zip(&shape.mask)
            .map(|(kind, &m)| match m {
                true => marked.next().expect("the shape marks one position a shard"),
                false => padding.shard(kind),
            })
            .collect();
        self.opening(shape, &positions, &ob.opening)?;

        // BATCH_END into its sink.
        let (name, into) = match sink {
            Sink::Ctx(k) => (names::batch_end(sink), Blob::Ctx(k)),
            Sink::Segs => (names::batch_end(sink), Blob::Node),
        };
        let segment = Seg::of(&Batch::from_lanes(&self.batch)).segment();
        self.node_call(name, &[Blob::Batch, Blob::Pending, into], &[], |b| {
            steps::batch_end_to(b, &ledger, sink)
        })?;
        if sink == Sink::Segs {
            self.segments.push(segment);
        }
        Ok(())
    }

    /// The opening by `proof` of `positions` under `shape`, a shard or a
    /// padding shard a position: `ROOT(𝔰)` with O2a's mask lanes,
    /// `PROFILE(𝔰)`, a `GROUP(𝔰, g)` a position with its mask bit,
    /// `ROOT_END(𝔰)`, a `FOLD` a later level, `TERMINAL`, the response's
    /// walk, then `MERGE`.
    fn opening(
        &mut self,
        shape: &BatchShape,
        positions: &[pcs_verify::Shard],
        proof: &verifier_core::Opening,
    ) -> Result<(), Refusal> {
        assert_eq!(
            GROUPING,
            Grouping::Shard,
            "a node's batches are grouped by shard"
        );
        let ledger = self.layout.ledger;
        let state = [Blob::Batch, Blob::Pending];
        shapes(positions)?;
        let root =
            Root::new(&shape.kinds, GROUPING).ok_or_else(|| refused("no table plans the batch"))?;
        let schedule = root.plan.schedule.clone();
        check(
            proof.folds.len() == schedule.folds(),
            "the proof has the wrong folds",
        )?;
        // The names: the shape's index in the menu, the tail's root class.
        let s = self
            .menu
            .iter()
            .position(|k| *k == shape.kinds)
            .expect("the run holds every batch to the menu first");
        let mu = steps::root_class(&schedule).trailing_zeros();

        let mut wr = Lay::default();
        let mask: Vec<Fp> = shape
            .mask_lanes()
            .into_iter()
            .map(|l| u(l.into()))
            .collect();
        wr.lanes(&mask);
        lay_fold(&root.plan, &proof.folds[0], &mut wr)?;
        let at = self.at();
        self.node_call(names::root(s, at), &state, &wr.0, |b| {
            steps::root(b, &ledger, &root, at)
        })?;
        self.node_call(names::profile(s), &state, &[], |b| {
            steps::profile(b, &ledger, &root)
        })?;
        let grouped = [Blob::Batch, Blob::Pending, Blob::Side];

        for g in 0..root.groups() {
            let group = &schedule.groups[g];
            let sh = &positions[group.shard];
            let columns =
                |c: &[(&pcs_verify::Commitment, usize)]| c.iter().map(|c| c.1).sum::<usize>();
            let from = columns(&sh.commitments[..group.commitments.start]);
            let to = from + columns(&sh.commitments[group.commitments.clone()]);
            let mut wg = Lay::default();
            wg.lanes(&[u(shape.mask[group.shard].into())]);
            wg.exts(sh.point);
            wg.exts(&sh.values[from..to]);
            for (c, _) in &sh.commitments[group.commitments.clone()] {
                wg.lanes(&c.0.concat());
            }
            self.node_call(names::group(s, g), &grouped, &wg.0, |b| {
                steps::group(b, &ledger, &root, g)
            })?;
        }
        self.node_call(names::root_end(s), &state, &[], |b| {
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
            self.node_call(names::fold(mu, h, at), &state, &wf.0, |b| {
                steps::fold(b, &ledger, &schedule, h, at)
            })?;
        }

        let term = Term::new(&schedule);
        let last = proof.folds.last().expect("a proof has its folds");
        let mut wt = Lay::default();
        lay_split(&term, &last.successor, &proof.terminal, &mut wt)?;
        lay_merge(SETUP_VARS, &proof.terminal.merge, &mut wt)?;
        let walk = lay_walk(&term, &proof.terminal)?;
        let at = self.at();
        self.node_call(names::terminal(mu, at), &state, &wt.0, |b| {
            steps::terminal(b, &ledger, &schedule, at)
        })?;

        // The response's walk: its bulk pieces, then its end.
        let (bits, k, _) = term.lanes();
        let (bulk, r) = pieces(term.tm.m, k);
        for (&n, data) in bulk.iter().zip(&walk) {
            self.node_call(names::response(bits, n), &state, data, |b| {
                steps::response(b, &ledger, bits, n)
            })?;
        }
        let data = walk.last().expect("the walk's end");
        debug_assert_eq!(data.len(), walk_lanes(bits, last_lanes(k, r)));
        self.node_call(names::response_end(bits, r), &grouped, data, |b| {
            steps::response_end(b, &ledger, bits, r)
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
                self.node_call(names::merge(true).into(), &blobs, &[], |b| {
                    steps::merge(b, &ledger, true)
                })?;
                self.claim = Some(next);
            }
            Some(running) => {
                let mut t = merge_transcript(&running, &next);
                let (m, merged) = pcs::setup::merge(&mut t, &self.setup, &[running, next]);
                let mut wm = Lay(claim_lanes(&running));
                lay_merge(SETUP_VARS, &m, &mut wm)?;
                self.node_call(names::merge(false).into(), &blobs, &wm.0, |b| {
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
