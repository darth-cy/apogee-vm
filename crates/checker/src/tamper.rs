//! The tamper-twin harness: re-prove a statement with a witness or a
//! boundary changed, as an honest prover would prove the changed witness, and
//! verify one shard of it through `verifier::verify_shard`, or the whole block
//! through `verifier::verify_block`. Every shard is opened alone, in the batch
//! `[p, p + 1)` for its position `p` (`docs/spec/proof.md` §5.1): the opening
//! `verify_shard` takes with it, and a block's partition like any other. The
//! statement is an app's, proved and verified at layer 0 (`docs/spec/proof.md`
//! §2).
//!
//! **A multiset fault is the block's.** The memory argument reads every
//! shard's roots, each its own proof's outputs, so `verify_shard` runs no
//! step 10b: a tamper that breaks only the read/write multiset verifies as a
//! shard, and [`TamperHarness::assert_block_rejects`] is where its
//! `MemoryArgument` is asserted (`docs/spec/proof.md` §6).
//!
//! "As an honest prover would" is the whole method. A tampered cell is written
//! into the columns the honest fill produced; each channel's multiplicities are
//! then recounted over the tampered columns, **channel by channel**, unless that
//! channel's multiplicity column is itself tampered or its recount is
//! impossible — a tuple its table does not hold — in which case that channel
//! keeps its honest counts and every other channel is still recounted; a
//! tampered `M` cell's shard is recommitted and a boundary change made, each in
//! a new global commit phase, which moves every challenge; and every shard of
//! the new statement is proved again. A tampered `S` cell cannot be
//! recommitted — the key fixes it — so its shard's opening is what refuses it.
//! So the proof that reaches the verifier is the best one the tampered witness
//! has, and the class of the check that refuses it is the class of what the
//! tamper broke (`docs/spec/proof.md` §6). A tamper that breaks nothing
//! verifies, and the harness says so.

use std::mem::discriminant;
use std::slice;

use constraints::PolyAddress;
use field::Fp;
use gkr_verify::BoundaryFinals;
use poly::{MultilinearPoly, PolyBacking};
use program::FamilyId;
use prover::{
    global_commit_phase, memory_commitment_of, open_batch, prove_shard_columns, shard_columns,
    statement_inputs, GlobalCommitState, ProverSetup, ProvingContext, StatementInputs,
};
use trace::{build_multiplicities, TraceArchive};
use verifier::{verify_block, verify_shard, OpeningBatch, PublicInputs, ShardProof, VerifyError};
use verifier_core::{order_shards, BlockProof};

/// One committed cell of one shard, and the value it is set to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    pub family: FamilyId,
    pub shard: u32,
    pub address: PolyAddress,
    pub row: usize,
    pub value: Fp,
}

/// A tamper: cells rewritten in the witness, and optionally the statement's
/// boundary scalars replaced — the public exit status staying the honest one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tamper {
    pub cells: Vec<Cell>,
    pub boundary: Option<BoundaryFinals>,
}

/// An honest statement, proved once, and the means to prove it again changed.
pub struct TamperHarness<'a> {
    setup: &'a ProverSetup,
    archive: &'a TraceArchive,
    inputs: StatementInputs,
    global: GlobalCommitState,
    proofs: Vec<ShardProof>,
    /// Each shard's opening batch, the shard alone, in statement order.
    openings: Vec<OpeningBatch>,
    public: PublicInputs,
}

/// A statement proved: the global state, every shard's proof in statement
/// order, the opening batch of each shard alone that was asked for, and the
/// statement complete.
type Proved = (
    GlobalCommitState,
    Vec<ShardProof>,
    Vec<Option<OpeningBatch>>,
    PublicInputs,
);

/// `column` with `row` set to `value`.
fn with_cell(column: &MultilinearPoly, row: usize, value: Fp) -> MultilinearPoly {
    let mut values: Vec<Fp> = (0..column.len()).map(|i| column.get_base(i)).collect();
    values[row] = value;
    MultilinearPoly::new(PolyBacking::Fp(values))
}

impl<'a> TamperHarness<'a> {
    /// Prove `archive`'s statement honestly, open every shard alone, and
    /// assert every shard of it verifies: a harness whose honest twin fails
    /// can tell nothing apart.
    pub fn new(setup: &'a ProverSetup, archive: &'a TraceArchive) -> TamperHarness<'a> {
        let inputs = statement_inputs(setup, archive).unwrap_or_else(|e| panic!("{e}"));
        let (global, proofs, openings, public) =
            prove_all(setup, archive, &inputs, &[], true, None, |_| true);
        let openings: Vec<OpeningBatch> = openings.into_iter().flatten().collect();
        for (p, o) in proofs.iter().zip(&openings) {
            assert_eq!(
                verify_shard(&setup.vk, p, &o.opening, &public, 0).map(|_| ()),
                Ok(()),
                "the honest twin of shard ({}, {}) verifies",
                p.family,
                p.shard_index
            );
        }
        TamperHarness {
            setup,
            archive,
            inputs,
            global,
            proofs,
            openings,
            public,
        }
    }

    /// The honest statement and its proofs, in statement order.
    pub fn honest(&self) -> (&PublicInputs, &[ShardProof]) {
        (&self.public, &self.proofs)
    }

    /// An honest cell's value, as the fill wrote it.
    pub fn cell(&self, family: FamilyId, shard: u32, address: PolyAddress, row: usize) -> Fp {
        let windows = &self.inputs.windows;
        let columns = shard_columns(self.setup, self.archive, family, shard, windows)
            .unwrap_or_else(|e| panic!("{e}"));
        columns
            .iter()
            .find(|(a, _)| *a == address)
            .unwrap_or_else(|| panic!("shard ({family}, {shard}) has no {address}"))
            .1
            .get_base(row)
    }

    /// Prove the statement again with `tamper` applied, and verify shard
    /// `target` of it through `verify_shard`, with its opening batch, the
    /// shard alone: the verdict, an accepted shard's setup claim — held at
    /// step 12 — dropped. `verify_shard` runs no memory argument, which reads
    /// every shard's roots: a multiset fault is [`TamperHarness::run_block`]'s.
    pub fn run(&self, tamper: &Tamper, target: (FamilyId, u32)) -> Result<(), VerifyError> {
        let shards = order_shards(&self.setup.vk.config, &self.inputs.order);
        let at = position(&shards, target);
        let (proofs, openings, public) = self.reprove(tamper, |p| p == at);
        let opening = openings[at].as_ref().expect("the target is opened");
        verify_shard(&self.setup.vk, &proofs[at], &opening.opening, &public, 0).map(|_| ())
    }

    /// Assert `run` refuses with `expected`'s class: its variant, whatever the
    /// reason or layer — except a `Lookup`, whose channel must be `expected`'s
    /// too, since which table refuses a tamper is what a lookup twin is about.
    pub fn assert_rejects(&self, tamper: &Tamper, target: (FamilyId, u32), expected: VerifyError) {
        match self.run(tamper, target) {
            Err(e) if same_class(&e, &expected) => {}
            other => panic!("expected a {expected:?}-class refusal of {tamper:?}, got {other:?}"),
        }
    }

    /// Assert `run` still verifies: the tamper changed nothing validity sees.
    pub fn assert_verifies(&self, tamper: &Tamper, target: (FamilyId, u32)) {
        if let Err(e) = self.run(tamper, target) {
            panic!("expected {tamper:?} to still verify, got {e:?}");
        }
    }

    /// Prove the statement again with `tamper` applied and verify the whole
    /// **block**: the verdict of `verifier::verify_block`, an accepted block's
    /// setup claims — held at B7 — dropped.
    ///
    /// What a multiset twin needs that [`run`] cannot give it. `run` verifies
    /// one shard, so a tamper whose only symptom is the cross-shard read/write
    /// root product reaches no check there: step 10b reads every shard's
    /// roots, each its own proof's outputs, and only `verify_block` runs it
    /// (B5, `docs/spec/proof.md` §6). A block reads every shard's roots
    /// against the boundary at once, which is where such a tamper lands.
    ///
    /// [`run`]: TamperHarness::run
    pub fn run_block(&self, tamper: &Tamper) -> Result<(), VerifyError> {
        let (proofs, openings, public) = self.reprove(tamper, |_| true);
        let block = BlockProof {
            config: self.setup.vk.config.clone(),
            statement: public.clone(),
            shards: proofs,
            openings: openings.into_iter().flatten().collect(),
        };
        block
            .shape()
            .unwrap_or_else(|e| panic!("the reassembled block is not a block: {e}"));
        verify_block(&self.setup.vk, &block, &public, 0).map(|_| ())
    }

    /// Assert [`run_block`] refuses with `expected`'s class.
    ///
    /// [`run_block`]: TamperHarness::run_block
    pub fn assert_block_rejects(&self, tamper: &Tamper, expected: VerifyError) {
        match self.run_block(tamper) {
            Err(e) if same_class(&e, &expected) => {}
            other => {
                panic!("expected a {expected:?}-class block refusal of {tamper:?}, got {other:?}")
            }
        }
    }

    /// Assert [`run_block`] still verifies.
    ///
    /// [`run_block`]: TamperHarness::run_block
    pub fn assert_block_verifies(&self, tamper: &Tamper) {
        if let Err(e) = self.run_block(tamper) {
            panic!("expected {tamper:?} to still verify as a block, got {e:?}");
        }
    }

    /// The statement re-proved with `tamper` applied: every shard's proof, in
    /// statement order, the opening batch of each shard alone at a position
    /// `opened` names, and the public inputs they were proved against.
    fn reprove(
        &self,
        tamper: &Tamper,
        opened: impl Fn(usize) -> bool,
    ) -> (Vec<ShardProof>, Vec<Option<OpeningBatch>>, PublicInputs) {
        let (_, proofs, openings, public) = if let Some(b) = tamper.boundary {
            let mut inputs = self.inputs.clone();
            inputs.boundary = b;
            prove_all(
                self.setup,
                self.archive,
                &inputs,
                &tamper.cells,
                true,
                None,
                opened,
            )
        } else {
            let honest = Honest {
                global: self.global.clone(),
                proofs: &self.proofs,
                openings: &self.openings,
            };
            prove_all(
                self.setup,
                self.archive,
                &self.inputs,
                &tamper.cells,
                false,
                Some(honest),
                opened,
            )
        };
        (proofs, openings, public)
    }
}

/// The honest statement's global state, proofs and openings, which a re-proof
/// that moves no `M` column and no boundary reuses: a shard no cell names has
/// the same proof under the same global state, and the same opening.
struct Honest<'h> {
    global: GlobalCommitState,
    proofs: &'h [ShardProof],
    openings: &'h [OpeningBatch],
}

/// `assert_rejects`' comparison: the variant, and a `Lookup`'s channel.
fn same_class(e: &VerifyError, expected: &VerifyError) -> bool {
    match expected {
        VerifyError::Lookup { .. } => e == expected,
        _ => discriminant(e) == discriminant(expected),
    }
}

fn position(shards: &[(FamilyId, u32)], shard: (FamilyId, u32)) -> usize {
    shards
        .iter()
        .position(|s| *s == shard)
        .unwrap_or_else(|| panic!("the statement has no shard {shard:?}"))
}

/// Every shard of the statement `inputs` describes, proved with `cells`
/// applied, and each shard at a position `opened` names opened alone, in the
/// batch `[p, p + 1)`; with `recommit` false and no `M` cell among them,
/// `honest` is reused for the global state and for every shard no cell names,
/// its proof and its opening.
fn prove_all(
    setup: &ProverSetup,
    archive: &TraceArchive,
    inputs: &StatementInputs,
    cells: &[Cell],
    mut recommit: bool,
    honest: Option<Honest>,
    opened: impl Fn(usize) -> bool,
) -> Proved {
    let shards = order_shards(&setup.vk.config, &inputs.order);
    // The tampered shards' columns; a shard whose `M` columns moved is
    // recommitted in the statement.
    let mut inputs = inputs.clone();
    let tampered: Vec<Option<Vec<(PolyAddress, MultilinearPoly)>>> = shards
        .iter()
        .enumerate()
        .map(|(at, &(family, index))| {
            let mine: Vec<&Cell> = cells
                .iter()
                .filter(|c| (c.family, c.shard) == (family, index))
                .collect();
            if mine.is_empty() {
                return None;
            }
            let columns = tampered_columns(setup, archive, &inputs.windows, (family, index), &mine);
            if mine
                .iter()
                .any(|c| matches!(c.address, PolyAddress::Memory(_)))
            {
                inputs.memory_commitments[at] =
                    memory_commitment_of(setup, family, columns.clone());
                recommit = true;
            }
            Some(columns)
        })
        .collect();
    let (global, old) = match (recommit, honest) {
        (false, Some(honest)) => (honest.global, Some((honest.proofs, honest.openings))),
        _ => (global_commit_phase(&setup.vk, &inputs, 0), None),
    };
    let ctx = ProvingContext {
        setup,
        global: global.clone(),
    };
    let mut proofs = Vec::new();
    let mut openings = Vec::new();
    for ((at, &(family, index)), columns) in shards.iter().enumerate().zip(tampered) {
        let columns = match (columns, &old) {
            (Some(columns), _) => columns,
            (None, Some((proofs_old, openings_old))) => {
                proofs.push(proofs_old[at].clone());
                openings.push(opened(at).then(|| openings_old[at].clone()));
                continue;
            }
            (None, None) => shard_columns(setup, archive, family, index, &inputs.windows)
                .unwrap_or_else(|e| panic!("{e}")),
        };
        let (proof, held, _) = prove_shard_columns(&ctx, family, index, columns);
        proofs.push(proof);
        // The shard's columns go here, opened or not, before the next shard's
        // are built.
        openings.push(opened(at).then(|| open_batch(&ctx, at as u32, vec![held]).0));
    }
    // The statement pass 1 fixed is whole: each shard's proof carries its
    // roots.
    let public = global.statement.clone();
    (global, proofs, openings, public)
}

/// Shard `(family, index)`'s honest columns with `mine` written into them, and
/// its channels recounted as the honest prover would ([`tamper_columns`]).
fn tampered_columns(
    setup: &ProverSetup,
    archive: &TraceArchive,
    windows: &[u32],
    (family, index): (FamilyId, u32),
    mine: &[&Cell],
) -> Vec<(PolyAddress, MultilinearPoly)> {
    let mut columns =
        shard_columns(setup, archive, family, index, windows).unwrap_or_else(|e| panic!("{e}"));
    let mine: Vec<Cell> = mine.iter().map(|c| **c).collect();
    tamper_columns(setup, (family, index), &mut columns, &mine);
    columns
}

/// Shard `(family, index)`'s committed columns with `cells`' for that shard
/// written into them, and its channels recounted as the honest prover would:
/// a channel whose counts are the tamper keeps them, and one whose table does
/// not hold a tampered tuple has no count and keeps its honest one — neither
/// stops another channel's recount. The harness's own tamper of a shard, for
/// any path that holds a shard's columns: `host::check`'s twins use it. Cells
/// of other shards are ignored; a cell naming a column the shard lacks
/// panics.
pub fn tamper_columns(
    setup: &ProverSetup,
    (family, index): (FamilyId, u32),
    columns: &mut [(PolyAddress, MultilinearPoly)],
    cells: &[Cell],
) {
    let mine: Vec<&Cell> = cells
        .iter()
        .filter(|c| (c.family, c.shard) == (family, index))
        .collect();
    if mine.is_empty() {
        return;
    }
    for c in &mine {
        let column = columns
            .iter_mut()
            .find(|(a, _)| *a == c.address)
            .unwrap_or_else(|| panic!("shard ({family}, {index}) has no {}", c.address));
        column.1 = with_cell(&column.1, c.row, c.value);
    }
    let circuit = &setup
        .families
        .iter()
        .find(|f| f.family == family)
        .expect("a registered family")
        .circuit;
    for spec in &circuit.channels {
        if mine.iter().any(|c| c.address == spec.multiplicity) {
            continue;
        }
        let Ok(recount) = build_multiplicities(&circuit.artifact, columns, slice::from_ref(spec))
        else {
            continue;
        };
        for (address, column) in recount {
            let slot = columns
                .iter_mut()
                .find(|(a, _)| *a == address)
                .expect("a count");
            slot.1 = column;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A refusal's class is its variant, whatever its reason or layer, except
    /// that a `Lookup` must also name the channel.
    #[test]
    fn a_class_is_the_variant_and_a_lookups_channel() {
        use VerifyError::*;
        assert!(same_class(&Statement("a"), &Statement("b")));
        assert!(same_class(&MemoryArgument("a"), &MemoryArgument("b")));
        assert!(same_class(
            &Constraint { layer: 3 },
            &Constraint { layer: 0 }
        ));
        assert!(same_class(&Lookup { channel: 1 }, &Lookup { channel: 1 }));
        assert!(!same_class(&Lookup { channel: 0 }, &Lookup { channel: 3 }));
        assert!(!same_class(&Statement("a"), &Malformed("a")));
    }
}
