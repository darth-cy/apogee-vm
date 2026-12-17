//! The node run natively, `docs/spec/recursion.md` §6.2: [`run_in`] runs
//! §4's steps over the items in order — `START`, each item's calls, a
//! `FLIP` after every phase call, `FINISH` — every one a [`Native`] call
//! over one RAM, the ledger's two slots and the public windows in it. It
//! answers with the journal `FINISH` wrote, the lists beside it, and every
//! call's data and record: the node's verifier without the VM, and the
//! plan's source (§6.5).
//!
//! Each call's data is laid out here as an honest prover lays it — `R`, the
//! blobs the program reads, then its own lanes — from the items and the
//! state the calls before it left. Where an item cannot be laid out (a
//! proof or an opening of another shape than its key's, a position of a
//! family the key lacks), the run refuses before the call with the native
//! verifier's class ([`Refusal::Plan`]); everything else is the programs'
//! to refuse ([`Refusal::Call`]).
//!
//! A leaf's item is one opening batch as its handoff carries it
//! ([`LeafBatch`]): `BATCH_BEGIN(K)` from its boundary state, a
//! `STATEMENT`, its `SHARD` and that `SHARD_END` a position (and a public
//! window's `WORDS`), the generic opening (`OPENINGS`, `ROOT(μ)`,
//! `PROFILE`, a `GROUP(κ)` a shard, an `OPENSLICE` an opening slice,
//! `ROOT_END(μ)`), the tail of `μ` (`FOLD`, `TERMINAL`, the response's
//! walk), `MERGE` and `BATCH_END(segs)`: its segment is open, a leaf closing
//! no block (§4.4). A join's items, its children and its closings, are stage
//! 4b's.
//!
//! The native run takes no frame list: `START` copies zeros, and nothing
//! reads the frames natively. The plan (`crate::plan`) builds the list from
//! the calls, each named by `crate::table::names` as the leaf's table names
//! its program.
//!
//! In the RX tests alone (`rx`, `#[cfg(test)]`), a watcher is shown each
//! call's lanes before the call runs on them, to alter as a prover lying in
//! the advice would (§6.6 item 2).

use std::sync::Arc;

use constants::guest_memory::{ADVICE_ORIGIN, PUBLIC_INPUT_ORIGIN, PUBLIC_OUTPUT_ORIGIN};
use constants::MAX_LAYER;
use field::{Fp, Fp2};
use pcs_verify::params::SETUP_VARS;
use pcs_verify::SetupClaim;
use transcript::{Digest, Suite, RATE};
use verifier_core::wrap::Record as WrapRecord;
use verifier_core::{
    committed_groups, derive_global_phase, global_commit_bounded, key_root, public_io_words,
    BlockProof, BoundaryState, ClosingInputs, GlobalChallenges, NodeInput, NodeJournal, NodeLists,
    OpeningBatch, ShardProof, VerifyError, VerifyingKey,
};

use super::batch as steps;
use super::take::{self, Seg};
use super::{
    claim_lanes, finish, flip, start, wrap, Blob, Layout, Left, Sink, CLAIM_LANES, INPUT_LANES,
    JOURNAL_LANES,
};
use crate::builder::LANE_BYTES;
use crate::native::{Native, Tape};
use crate::programs::frame::{initial_node, initial_record, native_lanes, Record, BASE, NODE};
use crate::programs::open::run as open_run;
use crate::programs::open::Frame as OpenFrame;
use crate::programs::opening::generic::KindAt;
use crate::programs::opening::run::{check, lay_fold, refused, shapes, Lay};
use crate::programs::opening::{Kind, Plan};
use crate::programs::response::{last_lanes, pieces, walk_lanes};
use crate::programs::shard::run::{self as shards, Position, Step as ShardStep};
use crate::programs::shard::{self, Batch};
use crate::programs::terminal::run::{lay_merge, lay_split, lay_walk, merge_transcript};
use crate::programs::terminal::Term;
use crate::table::{names, Leaf, OPENINGS_PIECES, TAIL_AT};

pub use crate::programs::open::run::Refusal;

/// One opening batch `[a, b)` as a leaf takes it from its handoff
/// (`docs/spec/orchestration.md` §2, `prover::BatchReady`): its block's key
/// and `glob`, its positions, the boundary state at `a`, the strings where
/// it holds their public windows, its shard proofs and its opening.
#[derive(Clone, Debug)]
pub struct LeafBatch<'a> {
    pub vk: &'a VerifyingKey,
    pub glob: GlobalChallenges,
    pub positions: Vec<Position>,
    pub start: BoundaryState,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub shards: &'a [ShardProof],
    pub opening: &'a OpeningBatch,
}

impl<'a> LeafBatch<'a> {
    /// Opening batch `j` of `block` under `vk`, its batches the runs of `K`:
    /// its handoff, the statement's `glob` at layer 0 and its boundary state
    /// at the batch's start from one pass over the statement.
    /// `derive_global_phase`'s refusal where it refuses the statement, and a
    /// batch not of the statement's shards `BATCH_LEN`.
    pub fn of_block(
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
        j: usize,
    ) -> Result<LeafBatch<'a>, VerifyError> {
        LeafBatch::of_block_at(vk, block, j, 0)
    }

    /// A child node's block as its one batch (`docs/spec/orchestration.md`
    /// §1.1): its statement at the child's `layer`, every shard of it, a
    /// node's statement being at most `K` positions.
    pub fn of_node(
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
        layer: u32,
    ) -> Result<LeafBatch<'a>, VerifyError> {
        LeafBatch::of_block_at(vk, block, 0, layer)
    }

    /// A handed-over batch (`prover::BatchReady`) under its block's key
    /// `vk`, which the handoff names by its handle.
    pub fn of_handoff(vk: &'a VerifyingKey, ready: &'a prover::BatchReady) -> LeafBatch<'a> {
        LeafBatch {
            vk,
            glob: ready.glob,
            positions: ready
                .positions
                .iter()
                .map(|p| Position {
                    family: p.family,
                    window: p.window,
                    memory: p.memory.clone(),
                })
                .collect(),
            start: ready.start,
            input: ready.strings.input.clone().unwrap_or_default(),
            output: ready.strings.output.clone().unwrap_or_default(),
            shards: &ready.shards,
            opening: &ready.opening,
        }
    }

    /// [`LeafBatch::of_block`] of a statement at `layer`; layer 256's
    /// refused, RX running only A64 (`docs/spec/transcript.md`, Suites).
    fn of_block_at(
        vk: &'a VerifyingKey,
        block: &'a BlockProof,
        j: usize,
        layer: u32,
    ) -> Result<LeafBatch<'a>, VerifyError> {
        if Suite::at(layer) != Suite::A64 {
            return Err(VerifyError::Statement("RX runs only A64, never P2BN254"));
        }
        let public = &block.statement;
        let glob = derive_global_phase(vk, public, layer)?;
        let batch = block.openings.get(j).ok_or(steps::BATCH_LEN)?;
        let (a, b) = (batch.start as usize, batch.end as usize);
        let shards = block
            .shards
            .get(a..b)
            .filter(|s| !s.is_empty())
            .ok_or(steps::BATCH_LEN)?;
        let (_, boundaries) = global_commit_bounded(vk, public, layer, constants::K);
        let start = *boundaries
            .starts
            .iter()
            .find(|s| s.position as usize == a)
            .ok_or(steps::BATCH_LEN)?;
        let positions = shards::positions(&vk.config, public, &start, batch.end);
        let holds = |f: u32| public.order[a..b].contains(&f);
        Ok(LeafBatch {
            vk,
            glob,
            positions,
            start,
            input: if holds(constants::family::PUBLIC_INPUT) {
                public.input.clone()
            } else {
                Vec::new()
            },
            output: if holds(constants::family::PUBLIC_OUTPUT) {
                public.output.clone()
            } else {
                Vec::new()
            },
            shards,
            opening: batch,
        })
    }
}

/// What a node verifies, in its order (`docs/spec/recursion.md` §6.2,
/// §6.5): a leaf's one opening batch, or a join's children.
#[derive(Clone, Debug)]
// A node's items are few and borrowed whole by the run: their sizes are
// not worth a box.
#[allow(clippy::large_enum_variant)]
pub enum Item<'a> {
    Batch(LeafBatch<'a>),
    Child(Child<'a>),
}

/// A join's child (`docs/spec/recursion.md` §4.4): its proof as the one
/// batch of its block — its statement under its class's key, verified whole
/// — with that statement's closing inputs, its public input and journal,
/// and its open segments in order.
#[derive(Clone, Debug)]
pub struct Child<'a> {
    pub batch: LeafBatch<'a>,
    pub closing: ClosingInputs,
    pub input: NodeInput,
    pub journal: NodeJournal,
    pub segments: Vec<verifier_core::Segment>,
}

/// A block a join closes (`docs/spec/recursion.md` §4.4), in block order:
/// its key, its closing inputs and the claims chain before its claim, which
/// the join's first claim starts from.
#[derive(Clone, Debug)]
pub struct Closing<'a> {
    pub vk: &'a VerifyingKey,
    pub inputs: ClosingInputs,
    pub h_before: Digest,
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
    /// `None` for W's, whose output is its record's tail.
    pub journal: Option<NodeJournal>,
    pub lists: NodeLists,
    pub calls: Vec<Call>,
}

/// The node of `input` over `items` at the leaf's parameters `leaf`,
/// natively, in `layout`: its journal, lists and calls, or the first
/// refusal.
pub fn run_in(
    layout: Layout,
    input: &NodeInput,
    leaf: &Leaf,
    items: &[Item],
) -> Result<Run, Refusal> {
    Runner::new(layout, input, items).run(input, leaf, items, &[])
}

/// The node of `input` over `items`, a join's closing the blocks of
/// `closings` among its children's segments (`docs/spec/recursion.md`
/// §4.4), natively, in `layout`.
pub fn run_join_in(
    layout: Layout,
    input: &NodeInput,
    leaf: &Leaf,
    children: &[Item],
    closings: &[Closing],
) -> Result<Run, Refusal> {
    Runner::new(layout, input, children).run(input, leaf, children, closings)
}

/// W's run (`docs/spec/recursion.md` §4.7), natively, in `layout`: its
/// `START` over `record`'s windows, its one child `top`'s calls as a join
/// makes them, then its `FINISH` over `record` with the claim they merged,
/// which it answers beside the run.
pub fn run_wrap_in(
    layout: Layout,
    record: &WrapRecord,
    leaf: &Leaf,
    top: &Item,
) -> Result<(Run, WrapRecord), Refusal> {
    let Item::Child(child) = top else {
        panic!("W's one item is a child");
    };
    let input = NodeInput {
        layer: MAX_LAYER,
        admitted: child.input.admitted.clone(),
    };
    let mut runner = Runner::new(layout, &input, core::slice::from_ref(top));
    runner.wrap_windows(record);
    runner.start_with(wrap::start)?;
    runner.child(leaf, &input, child, &[])?;
    let claim = runner.claim.expect("a child's claims merged");
    let record = WrapRecord {
        claim,
        ..record.clone()
    };
    runner.wrap_windows(&record);
    let [_, output] = record.windows().expect("a record within its windows");
    let mut data = runner.record.lanes();
    data.extend_from_slice(&runner.node);
    data.extend(claim_lanes(&claim));
    data.extend(
        output[4..]
            .chunks(8)
            .map(|c| u(u64::from_le_bytes(c.try_into().unwrap()))),
    );
    for len in [record.input.len(), record.journal.len()] {
        let lanes = 2 + len.div_ceil(7);
        let m = (lanes - 1) / RATE;
        data.extend([u(m as u64), u((lanes - RATE * m) as u64)]);
    }
    let ledger = layout.ledger;
    runner.exec(names::FINISH, &data, |b| wrap::finish(b, &ledger))?;
    let data = runner.ran_on(data);
    runner.calls.push(Call {
        program: names::FINISH.into(),
        data,
        record: runner.record,
    });
    let run = Run {
        journal: None,
        lists: NodeLists {
            segments: runner.segments,
        },
        calls: runner.calls,
    };
    Ok((run, record))
}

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

fn u(x: u64) -> Fp {
    Fp::from_u64(x)
}

/// What a test's watcher is shown of each call but `START` before it runs
/// (`docs/spec/recursion.md` §6.6 item 2): the call's index in
/// [`Run::calls`], its program, and the lanes laid out at its data pointer,
/// which the watcher may change in place, as a prover lying in the advice
/// would. The call runs on the lanes the watcher leaves, and [`Run::calls`]
/// holds them.
#[cfg(test)]
type Watch = Box<dyn FnMut(usize, &str, &mut [Fp])>;

/// The node's state between calls, as the advice re-supplies it: `R` and
/// each blob it seals, the running claim, and what the run has done.
struct Runner {
    native: Native,
    layout: Layout,
    record: Record<Fp>,
    node: Vec<Fp>,
    /// The batch blob `R.batch` seals while a batch runs.
    batch: Vec<Fp>,
    pending: Vec<Fp>,
    side: Vec<Fp>,
    /// The cursor's lanes beside the batch blob, under its `w_s`.
    cursor: Vec<Fp>,
    /// A public window's walk blob, from its `SHARD` until its `SHARD_END`.
    walk: Vec<Fp>,
    claim: Option<SetupClaim>,
    /// The setup prefix a merge is proved over (`pcs::setup::merge`).
    setup: Arc<[Fp]>,
    calls: Vec<Call>,
    segments: Vec<verifier_core::Segment>,
    /// A test's watcher, shown each call before it runs ([`Watch`]).
    #[cfg(test)]
    watch: Option<Watch>,
    /// The lanes the call in progress runs on, where the watcher saw them:
    /// what its [`Call`] keeps.
    #[cfg(test)]
    laid: Option<Vec<Fp>>,
    /// The two block contexts' blobs, `ctx0` a child's context or its
    /// takeover form.
    ctx: [Vec<Fp>; 2],
    /// The segment `ctx1` holds, merged.
    held: Option<verifier_core::Segment>,
    /// The join's closings taken so far, in block order.
    closed: usize,
}

impl Runner {
    /// The node of `input` over `items` in `layout`, before `START`.
    fn new(layout: Layout, input: &NodeInput, items: &[Item]) -> Runner {
        let setup = items
            .iter()
            .map(|item| match item {
                Item::Batch(b) => b.vk.pcs.prefix().clone(),
                Item::Child(c) => c.batch.vk.pcs.prefix().clone(),
            })
            .next()
            .unwrap_or_else(|| Arc::from(Vec::new()));
        let node = initial_node(input.layer, &input.fam());
        Runner {
            native: Native::new(Tape::default()),
            layout,
            record: initial_record(&node),
            node,
            batch: Vec::new(),
            pending: Vec::new(),
            side: Vec::new(),
            cursor: Vec::new(),
            walk: Vec::new(),
            claim: None,
            setup,
            calls: Vec::new(),
            segments: Vec::new(),
            #[cfg(test)]
            watch: None,
            #[cfg(test)]
            laid: None,
            ctx: [Vec::new(), Vec::new()],
            held: None,
            closed: 0,
        }
    }

    /// `START`, the calls of `items`, a join's closing the blocks of
    /// `closings`, `PASS` and `FINISH`: the run, or its first refusal.
    fn run(
        mut self,
        input: &NodeInput,
        leaf: &Leaf,
        items: &[Item],
        closings: &[Closing],
    ) -> Result<Run, Refusal> {
        self.start(input)?;
        for item in items {
            match item {
                Item::Batch(batch) => self.batch(leaf, batch, Sink::Segs)?,
                Item::Child(child) => self.child(leaf, input, child, closings)?,
            }
        }
        self.pass()?;
        let journal = Some(self.finish()?);
        Ok(Run {
            journal,
            lists: NodeLists {
                segments: self.segments,
            },
            calls: self.calls,
        })
    }

    /// One call of `program` over `data` at `ADVICE_ORIGIN`, or, in a test,
    /// over what the watcher made of it.
    fn exec<T>(
        &mut self,
        program: &str,
        data: &[Fp],
        body: impl FnOnce(&mut Native) -> T,
    ) -> Result<T, Refusal> {
        #[cfg(test)]
        let laid = self.watch.as_mut().map(|watch| {
            let mut laid = data.to_vec();
            watch(self.calls.len(), program, &mut laid);
            laid
        });
        #[cfg(test)]
        let data = laid.as_deref().unwrap_or(data);
        self.native.tape_mut().advice = bytes_of(data);
        #[cfg(test)]
        {
            self.laid = laid;
        }
        self.native
            .call(program, ADVICE_ORIGIN, body)
            .map_err(Refusal::Call)
    }

    /// The lanes the last call ran on: `data`, or, in a test, what the
    /// watcher made of it.
    fn ran_on(&mut self, data: Vec<Fp>) -> Vec<Fp> {
        #[cfg(test)]
        if let Some(laid) = self.laid.take() {
            return laid;
        }
        data
    }

    /// A phase call done: it is recorded, then `FLIP` runs.
    fn done(&mut self, program: String, data: Vec<Fp>) -> Result<(), Refusal> {
        let data = self.ran_on(data);
        self.calls.push(Call {
            program,
            data,
            record: self.record,
        });
        let ledger = self.layout.ledger;
        self.exec(names::FLIP, &[], |b| flip(b, &ledger))?;
        let data = self.ran_on(Vec::new());
        self.calls.push(Call {
            program: names::FLIP.into(),
            data,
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
                Blob::Batch => self.batch = lanes,
                Blob::Pending => self.pending = lanes,
                Blob::Side => self.side = lanes,
                Blob::Cursor => self.cursor = lanes,
                Blob::Ctx(k) => self.ctx[k] = lanes,
            }
        }
    }

    /// The lanes of `blob`, as the next call reads them.
    fn blob(&self, blob: Blob) -> &[Fp] {
        match blob {
            Blob::Node => &self.node,
            Blob::Batch => &self.batch,
            Blob::Pending => &self.pending,
            Blob::Side => &self.side,
            Blob::Cursor => &self.cursor,
            Blob::Ctx(k) => &self.ctx[k],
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
        self.start_with(start)
    }

    /// The `START` program `body` over the frames, its input window poked.
    fn start_with(&mut self, body: fn(&mut Native, &Layout)) -> Result<(), Refusal> {
        let frames = vec![Fp::ZERO; self.layout.prover_lanes()];
        let mut advice = ((4 + LANE_BYTES as usize * frames.len()) as u32)
            .to_le_bytes()
            .to_vec();
        advice.extend(bytes_of(&frames));
        self.native.tape_mut().advice = advice;
        let layout = self.layout;
        self.native
            .call(names::START, ADVICE_ORIGIN + 4, |b| body(b, &layout))
            .map_err(Refusal::Call)?;
        self.calls.push(Call {
            program: names::START.into(),
            data: frames,
            record: self.record,
        });
        Ok(())
    }

    /// W's input window, `record`'s.
    fn wrap_windows(&mut self, record: &WrapRecord) {
        let [input, _] = record.windows().expect("a record within its windows");
        for (i, word) in public_io_words(&input).into_iter().enumerate() {
            self.native.poke(PUBLIC_INPUT_ORIGIN + 4 * i as u32, word);
        }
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
        let data = self.ran_on(data);
        self.calls.push(Call {
            program: names::FINISH.into(),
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

    // -- a batch -------------------------------------------------------------------

    /// One `STATEMENT`, `SHARD`, `SHARD_END` or `WORDS` call, laid out as
    /// `shard::run` lays it: what a `SHARD` computed.
    fn shard_step(&mut self, step: &ShardStep) -> Result<Option<shard::Shard<Fp2>>, Refusal> {
        let data = shards::lay(&self.record, &self.batch, &self.pending, &self.cursor, step);
        let (at, g) = (
            shards::batch_at(&self.batch),
            shards::global_at(&self.batch),
        );
        let ledger = self.layout.ledger;
        let name = step.name(at, g);
        let (left, computed) =
            self.exec(&name, &data, |b| shards::exec(b, &ledger, step, at, g))?;
        self.record = base_record(&left.record);
        self.batch = native_lanes(&left.batch);
        self.pending = left
            .pending
            .as_deref()
            .map(native_lanes)
            .unwrap_or_default();
        if let Some(cursor) = &left.cursor {
            self.cursor = cursor.iter().map(|x| x.c0).collect();
        }
        if let Some(s) = &computed {
            self.walk = s.walk.as_deref().map(native_lanes).unwrap_or_default();
        }
        if matches!(step, ShardStep::ShardEnd) {
            self.pending = std::mem::take(&mut self.walk);
        }
        self.done(name, data)?;
        Ok(computed)
    }

    /// `BATCH(sink)` of `item` at the leaf's parameters: `BATCH_BEGIN(K)`
    /// from its boundary state, its positions, its opening, `MERGE`,
    /// `BATCH_END(sink)`.
    fn batch(&mut self, leaf: &Leaf, item: &LeafBatch, sink: Sink) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let (vk, glob, start) = (item.vk, &item.glob, &item.start);
        let (a, end) = (item.opening.start, item.opening.end);
        let n = item.shards.len();
        if n == 0
            || n > leaf.k
            || n as u64 != u64::from(end.wrapping_sub(a))
            || item.positions.len() != n
            || start.position != a
        {
            return Err(Refusal::Plan(steps::BATCH_LEN));
        }

        // BATCH_BEGIN(K): the block, the range, the walk's state at a.
        let mut data: Vec<Fp> = vk.identity.0.to_vec();
        data.extend(key_root(vk));
        for g in glob.memory.iter().chain([&glob.digest]) {
            data.extend([g.c0, g.c1]);
        }
        data.extend([u(a.into()), u(end.into())]);
        data.extend(shards::sponge_lanes(&start.global));
        data.extend(start.cursor.lanes());
        let k = leaf.k;
        self.node_call(names::batch_begin(k), &[], &data, |b| {
            steps::batch_begin(b, &ledger, k)
        })?;

        // STATEMENT, SHARD, SHARD_END and WORDS.
        let plan = shards::plan(
            vk,
            &item.positions,
            [&item.input, &item.output],
            glob,
            item.shards,
            start,
        )
        .map_err(Refusal::Plan)?;
        let mut computed = Vec::with_capacity(n);
        for step in &plan {
            if let Some(s) = self.shard_step(step)? {
                computed.push(s);
            }
        }

        // The opening's shards as `pcs_verify` reads them: each its
        // commitments by its circuit's groups, its point and values.
        let mut parts = Vec::with_capacity(n);
        for (position, proof) in item.positions.iter().zip(item.shards) {
            let j = vk
                .config
                .families
                .iter()
                .position(|(f, _)| *f == proof.family)
                .expect("the shards' plan found the family");
            let columns = committed_groups(&vk.circuits[j].artifact);
            let commitments: Vec<_> = [
                &position.memory,
                &proof.witness_commitment,
                &vk.setup_commitments[j],
            ]
            .into_iter()
            .zip(columns)
            .filter(|(_, c)| *c > 0)
            .collect();
            parts.push(commitments);
        }
        let opened: Vec<pcs_verify::Shard> = parts
            .into_iter()
            .zip(&computed)
            .map(|(commitments, s)| pcs_verify::Shard {
                commitments,
                point: &s.point,
                values: &s.values,
            })
            .collect();
        let kinds = item
            .shards
            .iter()
            .map(|p| Kind::of_family(vk, p.family).and_then(|k| KindAt::of(&k)))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| refused("no table plans the batch"))?;
        self.opening(leaf, &opened, &kinds, &item.opening.opening)?;

        // BATCH_END into its sink.
        let segment = Seg::of(&Batch::from_lanes(&self.batch)).segment();
        self.node_call(
            names::batch_end(sink),
            &[Blob::Batch, Blob::Pending, Blob::Node],
            &[],
            |b| steps::batch_end_to(b, &ledger, sink),
        )?;
        if sink == Sink::Segs {
            self.segments.push(segment);
        }
        Ok(())
    }

    /// The opening `proof` of `opened`, one shard a group, by the generic
    /// root: the `OPENINGS` walk, `ROOT(μ)`, `PROFILE`, a `GROUP(κ)` a
    /// shard, an `OPENSLICE` a slice, `ROOT_END(μ)`; then the tail of `μ`, a
    /// `FOLD` a later level, `TERMINAL`, the response's walk, and `MERGE`.
    fn opening(
        &mut self,
        leaf: &Leaf,
        opened: &[pcs_verify::Shard],
        kinds: &[KindAt],
        proof: &verifier_core::Opening,
    ) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let state = [Blob::Batch, Blob::Pending];
        let sided = [Blob::Batch, Blob::Pending, Blob::Side];
        let shapes = shapes(opened)?;
        let schedule = pcs_verify::Schedule::new(&shapes)
            .ok_or_else(|| refused("no table plans the batch"))?;
        check(
            proof.folds.len() == schedule.folds(),
            "the proof has the wrong folds",
        )?;
        let own = Plan::new(schedule.clone(), 0);
        let mu = own.mu();
        let (plan, band) = leaf
            .roots
            .get(&mu)
            .cloned()
            .ok_or_else(|| refused("no table plans the batch"))?;

        // OPENINGS: the root's payloads, in pieces, largest first.
        let f0 = &proof.folds[0];
        let mut all = Lay::default();
        lay_fold(&own, f0, &mut all)?;
        let lanes: usize = f0.opening.iter().map(Vec::len).sum();
        let mut left = f0.opening.len();
        let mut at_payload = 0usize;
        let mut first = true;
        while left > 0 {
            let n = *OPENINGS_PIECES
                .iter()
                .rev()
                .find(|&&p| p <= left)
                .expect("a piece of one payload");
            let data: Vec<Fp> = f0.opening[at_payload..at_payload + n].concat();
            let at = shards::batch_at(&self.batch);
            let blobs: &[Blob] = if first { &[Blob::Batch] } else { &state };
            let f = first;
            self.node_call(names::openings(at, n, f), blobs, &data, |b| {
                steps::openings(b, &ledger, at, n, f)
            })?;
            first = false;
            left -= n;
            at_payload += n;
        }

        // ROOT(μ): the root fold's messages past its payloads.
        let at = shards::batch_at(&self.batch);
        let g = &leaf.generic;
        self.node_call(names::root_mu(mu, at), &state, &all.0[lanes..], |b| {
            steps::root_mu_phase(b, &ledger, g, &plan, at, band)
        })?;
        self.node_call(names::PROFILE.into(), &state, &[], |b| {
            steps::profile_generic(b, &ledger, g)
        })?;

        // A GROUP(κ) a shard.
        for (sh, k) in opened.iter().zip(kinds) {
            let mut wg = Lay::default();
            wg.exts(sh.point);
            wg.exts(sh.values);
            for (c, _) in &sh.commitments {
                wg.lanes(&c.0.concat());
            }
            self.node_call(names::group_kind(&k.kind), &sided, &wg.0, |b| {
                steps::group_generic(b, &ledger, g, k)
            })?;
        }
        // An OPENSLICE an opening slice.
        for (o, payload) in f0.opening.iter().enumerate() {
            let f = o == 0;
            self.node_call(names::openslice(f), &sided, payload, |b| {
                steps::slice_generic(b, &ledger, g, f)
            })?;
        }
        let terminal = own.terminal_next();
        self.node_call(names::root_end_mu(mu), &sided, &[], |b| {
            steps::root_end_generic(b, &ledger, g, mu, terminal)
        })?;

        // The tail of μ: the table's, a function of μ alone (R10).
        let tail = plan.schedule.clone();
        let mu32 = mu as u32;
        for h in 1..schedule.folds() {
            let fold_plan = Plan::new(schedule.clone(), h);
            let mut wf = Lay::default();
            for p in &proof.folds[h - 1].successor {
                wf.lanes(p);
            }
            lay_fold(&fold_plan, &proof.folds[h], &mut wf)?;
            let at = shards::batch_at(&self.batch);
            debug_assert_eq!(at, TAIL_AT, "a fold resumes the batch sponge at the tail's");
            let sched = tail.clone();
            self.node_call(names::fold(mu32, h, at), &state, &wf.0, |b| {
                steps::fold(b, &ledger, &sched, h, at)
            })?;
        }

        let term = Term::new(&tail);
        let last = proof.folds.last().expect("a proof has its folds");
        let mut wt = Lay::default();
        lay_split(&term, &last.successor, &proof.terminal, &mut wt)?;
        lay_merge(SETUP_VARS, &proof.terminal.merge, &mut wt)?;
        let walk = lay_walk(&term, &proof.terminal)?;
        let at = shards::batch_at(&self.batch);
        self.node_call(names::terminal(mu32, at), &state, &wt.0, |b| {
            steps::terminal(b, &ledger, &tail, at)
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
        self.node_call(names::response_end(bits, r), &sided, data, |b| {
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

impl Runner {
    // -- a join ---------------------------------------------------------------------

    /// `OPEN(k, kind)` of a block under `vk` from its closing inputs, a
    /// child's at `layer`: its steps (`open::run::plan`) over the context
    /// `ctx_k` holds, each named as the table names it.
    fn open(
        &mut self,
        k: usize,
        kind: u64,
        vk: &VerifyingKey,
        inputs: &ClosingInputs,
        admitted: &[verifier_core::ProgramIdentity],
        layer: u32,
    ) -> Result<(), Refusal> {
        let steps = open_run::plan(vk, inputs, admitted, kind, layer).map_err(Refusal::Plan)?;
        let fr = OpenFrame {
            ledger: self.layout.ledger,
            ctx: k,
        };
        let mut blobs = open_run::Blobs {
            node: self.node.clone(),
            ctx: self.ctx[k].clone(),
            ..open_run::Blobs::default()
        };
        for step in &steps {
            let data = step.advice(&self.record, &blobs);
            let at = open_run::positions(&blobs.walk);
            let name = step.program(k, at);
            let left = self.exec(&name, &data, |b| step.run(b, &fr, at))?;
            self.record = base_record(&left.record);
            blobs.apply(&left);
            self.done(name, data)?;
        }
        self.ctx[k] = blobs.ctx;
        Ok(())
    }

    /// The node blob's claims so far.
    fn nblocks(&self) -> u64 {
        super::Node::from_lanes(&self.node).nblocks.to_u64()
    }

    /// `OPEN(1, BASE)` and `CLOSE(1, BASE)` of the block `ctx1` holds, its
    /// merge covering it.
    fn close_base(
        &mut self,
        closing: &Closing,
        admitted: &[verifier_core::ProgramIdentity],
    ) -> Result<(), Refusal> {
        self.open(1, BASE, closing.vk, &closing.inputs, admitted, 0)?;
        let first = self.nblocks() == 0;
        let data: Vec<Fp> = match first {
            true => closing.h_before.to_vec(),
            false => Vec::new(),
        };
        let ledger = self.layout.ledger;
        self.node_call(
            names::close(first).into(),
            &[Blob::Ctx(1), Blob::Node],
            &data,
            |b| super::close(b, &ledger, first),
        )?;
        self.held = None;
        Ok(())
    }

    /// `PASS` of the segment `ctx1` holds, if it holds one: up into `segs`.
    fn pass(&mut self) -> Result<(), Refusal> {
        let Some(segment) = self.held.take() else {
            return Ok(());
        };
        let ledger = self.layout.ledger;
        self.node_call(names::PASS.into(), &[Blob::Ctx(1), Blob::Node], &[], |b| {
            take::pass(b, &ledger)
        })?;
        self.segments.push(segment);
        Ok(())
    }

    /// `TAKE_SEGMENTS` of a child's segment into `ctx1`, beginning it or
    /// extending it by the merge; then, where the merge covers the next
    /// block this join closes — `close_segments` accepts it — its closing.
    fn sink(
        &mut self,
        segment: &verifier_core::Segment,
        closings: &[Closing],
        admitted: &[verifier_core::ProgramIdentity],
    ) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let into = match self.held {
            None => take::Into::First,
            Some(_) => take::Into::Next,
        };
        let blobs: &[Blob] = match into {
            take::Into::First => &[Blob::Ctx(0)],
            _ => &[Blob::Ctx(0), Blob::Ctx(1)],
        };
        self.node_call(names::take_segments(into), blobs, &segment.lanes(), |b| {
            take::segments(b, &ledger, into)
        })?;
        let merged = match self.held.take() {
            None => segment.clone(),
            Some(held) => verifier_core::merge_segments(&held, segment).map_err(Refusal::Plan)?,
        };
        let covered = closings.get(self.closed).filter(|c| {
            verifier_core::close_segments(admitted, c.vk, &c.inputs, std::slice::from_ref(&merged))
                .is_ok()
        });
        self.held = Some(merged);
        if let Some(closing) = covered {
            self.closed += 1;
            self.close_base(closing, admitted)?;
        }
        Ok(())
    }

    /// A join's child (`docs/spec/recursion.md` §4.4): `BATCH(ctx0)` of its
    /// proof, `OPEN(0, NODE)` and `CLOSE(0, NODE)` of its block, `TAKE` and
    /// `MERGE`, then its lists in block order — a segment from `a > 0`, its
    /// link, a segment from `0` — closing each block its merge covers and
    /// passing up the one before a block begins; `TAKE_END` last.
    fn child(
        &mut self,
        leaf: &Leaf,
        input: &NodeInput,
        child: &Child,
        closings: &[Closing],
    ) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let admitted = &input.admitted;
        self.batch(leaf, &child.batch, Sink::Ctx(0))?;
        self.open(
            0,
            NODE,
            child.batch.vk,
            &child.closing,
            admitted,
            child.input.layer,
        )?;
        self.node_call(names::CLOSE_NODE.into(), &[Blob::Ctx(0)], &[], |b| {
            take::close(b, &ledger)
        })?;
        let mut words = public_words(&child.input.to_bytes());
        words.extend(public_words(&child.journal.to_bytes()));
        self.node_call(
            names::TAKE.into(),
            &[Blob::Ctx(0), Blob::Node],
            &words,
            |b| take::take(b, &ledger),
        )?;
        self.take_merge(child.journal.setup)?;

        let (late, from_zero): (Vec<_>, Vec<_>) = child.segments.iter().partition(|s| s.a > 0);
        for segment in late {
            self.sink(segment, closings, admitted)?;
        }
        let link = match (child.journal.nblocks, self.nblocks()) {
            (0, _) => take::Link::None,
            (_, 0) => take::Link::First,
            _ => take::Link::Next,
        };
        self.node_call(
            names::take_claims(link),
            &[Blob::Ctx(0), Blob::Node],
            &[],
            |b| take::claims(b, &ledger, link),
        )?;
        for segment in from_zero {
            self.pass()?;
            self.sink(segment, closings, admitted)?;
        }
        self.node_call(names::TAKE_END.into(), &[Blob::Ctx(0)], &[], |b| {
            take::take_end(b, &ledger)
        })
    }

    /// The takeover's `MERGE` of a child's journal claim `next`: the node's
    /// first claim, or merged into the running one by a merge the prover
    /// runs (`pcs::setup::merge`).
    fn take_merge(&mut self, next: SetupClaim) -> Result<(), Refusal> {
        let ledger = self.layout.ledger;
        let blobs = [Blob::Ctx(0)];
        let mut data = claim_lanes(&next);
        data.extend_from_slice(&self.node);
        match self.claim {
            None => {
                self.node_call(names::take_merge(true).into(), &blobs, &data, |b| {
                    take::merge(b, &ledger, true)
                })?;
                self.claim = Some(next);
            }
            Some(running) => {
                let mut t = merge_transcript(&running, &next);
                let (m, merged) = pcs::setup::merge(&mut t, &self.setup, &[running, next]);
                let mut wm = Lay(claim_lanes(&running));
                lay_merge(SETUP_VARS, &m, &mut wm)?;
                data.extend(wm.0);
                self.node_call(names::take_merge(false).into(), &blobs, &data, |b| {
                    take::merge(b, &ledger, false)
                })?;
                self.claim = Some(merged);
            }
        }
        Ok(())
    }
}

/// The words of `bytes`, four bytes each, little-endian, as values.
fn public_words(bytes: &[u8]) -> Vec<Fp> {
    bytes
        .chunks(4)
        .map(|c| {
            let mut w = [0u8; 4];
            w[..c.len()].copy_from_slice(c);
            u(u32::from_le_bytes(w).into())
        })
        .collect()
}

#[cfg(test)]
mod rx;
