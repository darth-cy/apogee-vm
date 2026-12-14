//! Preprocessing: a [`ProgramImage`] in, the per-family decoded tables, the
//! [`VmConfig`] they derive, the setup columns' commitments, and the
//! [`ProgramIdentity`] that digests them.
//!
//! `docs/spec/program.md` §4–§8 specifies the table shape, the extra-mask
//! encoding, the family list with its pc-claiming rule, the digest recipe and
//! the binding argument. This file is that specification in code.
//!
//! # The table, in one paragraph
//!
//! One table per family present in the program, one row per **halfword** of
//! the address space: row `i` is pc `2i`, absolute, so a row index needs no
//! base to be read. A live row holds the instruction at that pc in the fields
//! of the family's lookup tuple — a subset of [`ROW_FIELDS`], always starting
//! with `pc` and `next_pc`. Every other row is padding, and padding is
//! `Fp::MINUS_ONE` in every field: never zero, because pc 0 is a valid pc and
//! an all-zero row would be claimable. Storage is column-major, each column in
//! the narrowest backing its live values fit beside a one-bit liveness column;
//! `MINUS_ONE` appears only when a column is exported as a polynomial, the form
//! a circuit reads.
//!
//! An RX family's table is its **program table** instead, one row an op of
//! the image's RX programs, which [`rx`] builds from the image's records
//! (`docs/spec/rx.md` §3.2).

use std::fmt;

pub mod lookup_tables;
pub mod rx;

pub use rx::{binomial_table, rx_check};

use constants::delegation::Per;
use constants::extra_mask::{
    add_sub_lui_auipc as alu, atomics, bitwise as bw, jump_branch_slt as jbs, mem_subword,
    mem_word, mul_div as md, system_code, IMM_NEGATIVE,
};
use constants::{delegation, ecall, family, guest_memory};
use field::Fp;
use isa::{decode, AmoOp, Instr};
use loader::{ProgramImage, Slot};
use pcs::{commit, Commitment, Opener, Setup, Source};
use poly::{MultilinearPoly, PolyBacking};
use verifier_core::{opening_shape, FamilyCircuit};

/// A family's number: an index into `constants::family`'s table.
pub type FamilyId = u32;

// ---------------------------------------------------------------------------
// Families, row kinds and row fields
// ---------------------------------------------------------------------------

/// Every family, ascending: the canonical order. It skips the numbers
/// `constants::family::RETIRED` names.
pub const FAMILIES: [FamilyId; family::COUNT as usize - family::RETIRED.len()] = [
    family::ADD_SUB_LUI_AUIPC,
    family::JUMP_BRANCH_SLT,
    family::BITWISE,
    family::MUL_DIV,
    family::MEM_WORD,
    family::MEM_SUBWORD,
    family::ATOMICS,
    family::INIT_TEARDOWN,
    family::ZERO_WINDOWS,
    family::PUBLIC_INPUT,
    family::PUBLIC_OUTPUT,
    family::ADVICE_WINDOWS,
    family::POSEIDON2,
    family::POSEIDON2_ROUNDS,
    family::MUL_DIV_U256,
    family::FALCON,
    family::FALCON_SPLIT,
    family::FALCON_PRODUCT,
    family::FALCON_SAMPLE,
    family::FALCON_DECODE,
    family::MPT,
    family::MPT_NODES,
    family::MPT_ROUNDS,
    family::RX_IO,
    family::RX_ARITH,
    family::RX_CHAL,
    family::RX_ROUNDS,
];

/// The **frame family** of ecall `number`, the one whose row reads the frame
/// and the anchor, or `None`. The registry is `constants::delegation::TYPES`.
pub fn delegation_family(number: u32) -> Option<FamilyId> {
    delegation_families(number).next()
}

/// Every family recording an entry of ecall `number`, a call's, a call's
/// arrays, an op's or a hash op's, its frame family first.
pub fn delegation_families(number: u32) -> impl Iterator<Item = FamilyId> {
    delegation::TYPES
        .iter()
        .filter(move |(_, n, ..)| *n == number)
        .map(|(f, ..)| *f)
}

/// `family`'s registry row, if it is a delegation family.
fn delegation_type(family: FamilyId) -> Option<&'static (u32, u32, usize, u32, Per)> {
    delegation::TYPES.iter().find(|(f, ..)| *f == family)
}

/// The words of an entry of `family` in 32-bit words, or `None` if it is not
/// a delegation family: a call's frame, a call's arrays, or an op's words and
/// block. A family expanding an entry holds its words too.
pub fn delegation_frame_words(family: FamilyId) -> Option<usize> {
    delegation_type(family).map(|(_, _, words, ..)| *words)
}

/// How many rows a delegation family takes an entry: 1 for a frame family.
/// Panics on a family that is not a delegation family.
pub fn delegation_rows(family: FamilyId) -> u32 {
    delegation_type(family)
        .map(|(_, _, _, rows, _)| *rows)
        .unwrap_or_else(|| panic!("family {family} is not a delegation family"))
}

/// What an entry of delegation `family` is, a call, a call's arrays, an op of
/// one or a hash op. Panics on a family that is not a delegation family.
pub fn delegation_per(family: FamilyId) -> Per {
    delegation_type(family)
        .map(|(.., per)| *per)
        .unwrap_or_else(|| panic!("family {family} is not a delegation family"))
}

/// Whether a shard of `family` holds its calls whole: `RX_ARITH`'s and
/// `RX_CHAL`'s ([`Per::RxOp`]), whose rows read their call's store, one
/// channel a shard. Their shards are cut by calls, never inside one, and
/// their plan replays the executor's flushes (`docs/spec/rx.md` §7). False
/// for every other family.
pub fn whole_calls(family: FamilyId) -> bool {
    delegation_type(family).is_some_and(|(.., per)| *per == Per::RxOp)
}

/// How many values an entry of delegation `family` carries:
/// `delegation::mpt::CARRY` for an op's or a hash op's,
/// `delegation::mpt::CALL_CARRY` for an `MPT_ROOT` call's, none for any other
/// call's, its arrays or a decode call's, and for an `RX_RUN` entry its
/// family's carry, [`rx::IoCarry`], [`rx::ArithCarry`], [`rx::ChalCarry`] or
/// [`rx::RoundsCarry`] (`docs/spec/rx.md` §7).
pub fn delegation_carry(family: FamilyId) -> usize {
    match delegation_per(family) {
        Per::Call if family == family::MPT => delegation::mpt::CALL_CARRY,
        Per::Call | Per::Arrays | Per::Decode => 0,
        Per::Op | Per::Hash => delegation::mpt::CARRY,
        Per::RxIo | Per::RxOp | Per::RxPermutation => rx::carry_len(family),
    }
}

/// Whether delegation `family`'s rows read their entries' words from RAM: its
/// entries have words, and it is the first family of its number recording its
/// kind of entry, a call's frame family, `FALCON_SPLIT`, `MPT_NODES` or
/// `RX_IO`. A later family holds the same entries and touches no RAM, and so
/// does a hash op's, whose entries are some of its ops', and one whose entries
/// have no words, `RX_ARITH`'s, `RX_CHAL`'s and `RX_ROUNDS`'.
pub fn reads_ram(family: FamilyId) -> bool {
    delegation_type(family).is_some_and(|(_, n, words, _, per)| {
        *words > 0
            && *per != Per::Hash
            && delegation::TYPES
                .iter()
                .find(|t| t.1 == *n && t.4 == *per)
                .is_some_and(|t| t.0 == family)
    })
}

/// Whether `family`'s rows are cycles, and so whether the decoder routes
/// instructions — and their pc values — to it.
///
/// The two coincide and always will: a family whose rows are cycles is one the
/// decoder routes instructions to, and a family whose rows are addresses claims
/// no pc. `constants::family::CYCLE_OWNING` is the table.
pub fn owns_cycles(family: FamilyId) -> bool {
    family::CYCLE_OWNING[family as usize]
}

/// The family's name as `constants::family` spells it.
pub fn family_name(family: FamilyId) -> &'static str {
    match family {
        family::ADD_SUB_LUI_AUIPC => "ADD_SUB_LUI_AUIPC",
        family::JUMP_BRANCH_SLT => "JUMP_BRANCH_SLT",
        family::BITWISE => "BITWISE",
        family::MUL_DIV => "MUL_DIV",
        family::MEM_WORD => "MEM_WORD",
        family::MEM_SUBWORD => "MEM_SUBWORD",
        family::ATOMICS => "ATOMICS",
        family::INIT_TEARDOWN => "INIT_TEARDOWN",
        family::ZERO_WINDOWS => "ZERO_WINDOWS",
        family::PUBLIC_INPUT => "PUBLIC_INPUT",
        family::PUBLIC_OUTPUT => "PUBLIC_OUTPUT",
        family::ADVICE_WINDOWS => "ADVICE_WINDOWS",
        family::POSEIDON2 => "POSEIDON2",
        family::POSEIDON2_ROUNDS => "POSEIDON2_ROUNDS",
        family::MUL_DIV_U256 => "MUL_DIV_U256",
        family::FALCON => "FALCON",
        family::FALCON_SPLIT => "FALCON_SPLIT",
        family::FALCON_PRODUCT => "FALCON_PRODUCT",
        family::FALCON_SAMPLE => "FALCON_SAMPLE",
        family::FALCON_DECODE => "FALCON_DECODE",
        family::MPT => "MPT",
        family::MPT_NODES => "MPT_NODES",
        family::MPT_ROUNDS => "MPT_ROUNDS",
        family::RX_IO => "RX_IO",
        family::RX_ARITH => "RX_ARITH",
        family::RX_CHAL => "RX_CHAL",
        family::RX_ROUNDS => "RX_ROUNDS",
        other => panic!("family {other} is not in constants::family"),
    }
}

/// The pc-claiming rule: the family that owns an instruction, and the one bit
/// of that family's `family_extra_mask` naming the row's kind.
///
/// A total function of the instruction, so a pc can be claimed by one family
/// and no other. `ecall`, `ebreak` and `fence` share the add/sub/lui/auipc
/// family's system kind, bit 0; their rows tell them apart by
/// `constants::extra_mask::system_code` in the `imm` field. Every shift is
/// `MUL_DIV`'s: a product or a quotient by a power of two.
pub fn row_kind(instr: &Instr) -> (FamilyId, u32) {
    use Instr::*;
    let (alu_f, jbs_f, bw_f) = (
        family::ADD_SUB_LUI_AUIPC,
        family::JUMP_BRANCH_SLT,
        family::BITWISE,
    );
    let (md_f, mw_f, msw_f, at_f) = (
        family::MUL_DIV,
        family::MEM_WORD,
        family::MEM_SUBWORD,
        family::ATOMICS,
    );
    match instr {
        Ecall | Ebreak | Fence { .. } => (alu_f, alu::SYSTEM),
        Addi { .. } => (alu_f, alu::ADDI),
        Auipc { .. } => (alu_f, alu::AUIPC),
        Add { .. } => (alu_f, alu::ADD),
        Sub { .. } => (alu_f, alu::SUB),
        Lui { .. } => (alu_f, alu::LUI),
        Addiw { .. } => (alu_f, alu::ADDIW),
        Addw { .. } => (alu_f, alu::ADDW),
        Subw { .. } => (alu_f, alu::SUBW),

        Slti { .. } => (jbs_f, jbs::SLTI),
        Sltiu { .. } => (jbs_f, jbs::SLTIU),
        Slt { .. } => (jbs_f, jbs::SLT),
        Sltu { .. } => (jbs_f, jbs::SLTU),
        Beq { .. } => (jbs_f, jbs::BEQ),
        Bne { .. } => (jbs_f, jbs::BNE),
        Blt { .. } => (jbs_f, jbs::BLT),
        Bge { .. } => (jbs_f, jbs::BGE),
        Bltu { .. } => (jbs_f, jbs::BLTU),
        Bgeu { .. } => (jbs_f, jbs::BGEU),
        Jalr { .. } => (jbs_f, jbs::JALR),
        Jal { .. } => (jbs_f, jbs::JAL),

        Xori { .. } => (bw_f, bw::XORI),
        Ori { .. } => (bw_f, bw::ORI),
        Andi { .. } => (bw_f, bw::ANDI),
        Xor { .. } => (bw_f, bw::XOR),
        Or { .. } => (bw_f, bw::OR),
        And { .. } => (bw_f, bw::AND),

        Mul { .. } => (md_f, md::MUL),
        Mulh { .. } => (md_f, md::MULH),
        Mulhsu { .. } => (md_f, md::MULHSU),
        Mulhu { .. } => (md_f, md::MULHU),
        Div { .. } => (md_f, md::DIV),
        Divu { .. } => (md_f, md::DIVU),
        Rem { .. } => (md_f, md::REM),
        Remu { .. } => (md_f, md::REMU),
        Mulw { .. } => (md_f, md::MULW),
        Divw { .. } => (md_f, md::DIVW),
        Divuw { .. } => (md_f, md::DIVUW),
        Remw { .. } => (md_f, md::REMW),
        Remuw { .. } => (md_f, md::REMUW),
        Slli { .. } => (md_f, md::SLLI),
        Srli { .. } => (md_f, md::SRLI),
        Srai { .. } => (md_f, md::SRAI),
        Slliw { .. } => (md_f, md::SLLIW),
        Srliw { .. } => (md_f, md::SRLIW),
        Sraiw { .. } => (md_f, md::SRAIW),
        Sll { .. } => (md_f, md::SLL),
        Srl { .. } => (md_f, md::SRL),
        Sra { .. } => (md_f, md::SRA),
        Sllw { .. } => (md_f, md::SLLW),
        Srlw { .. } => (md_f, md::SRLW),
        Sraw { .. } => (md_f, md::SRAW),

        Lw { .. } => (mw_f, mem_word::LW),
        Sw { .. } => (mw_f, mem_word::SW),
        Ld { .. } => (mw_f, mem_word::LD),
        Sd { .. } => (mw_f, mem_word::SD),
        Lwu { .. } => (mw_f, mem_word::LWU),

        Lb { .. } => (msw_f, mem_subword::LB),
        Lh { .. } => (msw_f, mem_subword::LH),
        Lbu { .. } => (msw_f, mem_subword::LBU),
        Lhu { .. } => (msw_f, mem_subword::LHU),
        Sb { .. } => (msw_f, mem_subword::SB),
        Sh { .. } => (msw_f, mem_subword::SH),

        // `AmoOp` is numbered as the `.w` kinds are.
        Amo { op, double, .. } => (at_f, amo_kind(*op, *double)),
    }
}

/// An atomic's kind bit: its `.w` form's, raised by `atomics::DOUBLE` for `.d`.
fn amo_kind(op: AmoOp, double: bool) -> u32 {
    const _: () = assert!(atomics::LR_W == AmoOp::Lr as u32 && atomics::AMOMAXU_W == 10);
    op as u32 + if double { atomics::DOUBLE } else { 0 }
}

/// One field of a decoded-table row, or of an RX program table's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RowField {
    Pc,
    NextPc,
    Rs1,
    Rs2,
    Rd,
    Imm,
    Funct3,
    ExtraMask,
    /// An RX op's rpc, its record's index in the image's programs: an RX
    /// program table's key (`docs/spec/rx.md` §3.1, §3.2). The fields after
    /// it are its record's, `rx::IoOp`'s, `rx::ArithOp`'s and `rx::ChalOp`'s;
    /// `RX_CHAL`'s `kb` is [`RowField::Kb`] as `RX_IO`'s is.
    Rpc,
    MaskA,
    MaskB,
    Base,
    Prev,
    Ka,
    Kb,
    Mask,
    Da,
    Db,
    Dc,
    K0,
    K1,
    D,
    W,
    I,
}

/// The eight row fields in column order. Field `k` of this list is bit
/// `k` of a family's field mask. An RX program table's fields are none of
/// these.
pub const ROW_FIELDS: [RowField; 8] = [
    RowField::Pc,
    RowField::NextPc,
    RowField::Rs1,
    RowField::Rs2,
    RowField::Rd,
    RowField::Imm,
    RowField::Funct3,
    RowField::ExtraMask,
];

/// The lookup tuple a family's circuit builds against its decoded table, in
/// column order.
///
/// This is the one place a family's columns are chosen; [`field_mask`] and
/// the committed column order are both read off it. `funct3` is in no tuple:
/// the extra mask is one-hot per mnemonic, which leaves it nothing to say.
/// A family that claims no pc — every window family and every delegation
/// family — has an empty table with no columns, but RX's: `RX_IO`,
/// `RX_ARITH` and `RX_CHAL` look an op up in their program tables, its rpc
/// then its fields, 7, 7 and 6 columns that [`rx::program_table`] builds
/// (`docs/spec/rx.md` §3.2). `RX_ROUNDS` has none.
pub fn lookup_tuple(family: FamilyId) -> &'static [RowField] {
    use RowField::*;
    match family {
        family::ADD_SUB_LUI_AUIPC
        | family::JUMP_BRANCH_SLT
        | family::BITWISE
        | family::MUL_DIV
        | family::MEM_WORD
        | family::MEM_SUBWORD => &[Pc, NextPc, Rs1, Rs2, Rd, Imm, ExtraMask],
        family::ATOMICS => &[Pc, NextPc, Rs1, Rs2, Rd, ExtraMask],
        family::INIT_TEARDOWN
        | family::ZERO_WINDOWS
        | family::PUBLIC_INPUT
        | family::PUBLIC_OUTPUT
        | family::ADVICE_WINDOWS
        | family::POSEIDON2
        | family::POSEIDON2_ROUNDS
        | family::MUL_DIV_U256
        | family::FALCON
        | family::FALCON_SPLIT
        | family::FALCON_PRODUCT
        | family::FALCON_SAMPLE
        | family::FALCON_DECODE
        | family::MPT
        | family::MPT_NODES
        | family::MPT_ROUNDS
        | family::RX_ROUNDS => &[],
        family::RX_IO => &[Rpc, MaskA, MaskB, Base, Prev, Ka, Kb],
        family::RX_ARITH => &[Rpc, Mask, Da, Db, Dc, K0, K1],
        family::RX_CHAL => &[Rpc, Mask, D, Kb, W, I],
        other => panic!("family {other} is not in constants::family"),
    }
}

/// The family's field mask: bit `k` set exactly when [`ROW_FIELDS`]`[k]` is in
/// its lookup tuple.
///
/// Derived, never chosen. Walking [`ROW_FIELDS`], a field the tuple
/// holds pushes `true` and one it skips pushes `false`; the assertions are
/// that the `true`s count the tuple's arity — so no field is repeated and none
/// is outside the set — and that the tuple is in [`ROW_FIELDS`] order, so the
/// order columns are committed in is the order this mask reads.
///
/// An RX program table's fields are an op's, none of [`ROW_FIELDS`], so its
/// mask is 0: its rows are ops, not pcs, and it has no decoded table, its
/// columns being [`rx::program_table`]'s.
pub fn field_mask(family: FamilyId) -> u8 {
    if rx::has_program_table(family) {
        return 0;
    }
    let tuple = lookup_tuple(family);
    let mut mask = 0u8;
    let mut pushed = 0usize;
    for (k, field) in ROW_FIELDS.iter().enumerate() {
        if tuple.contains(field) {
            mask |= 1 << k;
            pushed += 1;
        }
    }
    assert_eq!(
        pushed,
        tuple.len(),
        "{}: the field mask's true count must be the lookup tuple's arity",
        family_name(family)
    );
    assert!(
        tuple.windows(2).all(|w| w[0] < w[1]),
        "{}: a lookup tuple lists its fields in column order",
        family_name(family)
    );
    if owns_cycles(family) {
        assert!(
            tuple.starts_with(&[RowField::Pc, RowField::NextPc]),
            "{}: pc and next_pc are mandatory in every instruction family",
            family_name(family)
        );
    }
    mask
}

/// The instruction at `pc` as a row: all eight fields, in [`ROW_FIELDS`] order.
///
/// A field the form has no use for is 0 — register `x0`, immediate 0 — and
/// only the fields of the owning family's tuple reach its table. `imm` is the
/// two's-complement `u32` of the value the instruction uses, or the system
/// code on a system row; the mask's bit `IMM_NEGATIVE` is its sign, the
/// instruction using its sign extension to 64 bits. `next_pc` is the
/// sequential fall-through, never a branch target: `pc + 2` for an instruction
/// that is two bytes in memory, `pc + 4` otherwise.
fn row_values(instr: &Instr, pc: u32, compressed: bool) -> [u32; 8] {
    let (_, kind) = row_kind(instr);
    let fields = instr.fields();
    let imm = match instr {
        Instr::Ecall => system_code::ECALL,
        Instr::Ebreak => system_code::EBREAK,
        Instr::Fence { .. } => system_code::FENCE,
        _ => fields.imm.unwrap_or(0) as u32,
    };
    [
        pc,
        pc + if compressed { 2 } else { 4 },
        fields.rs1.unwrap_or(0) as u32,
        fields.rs2.unwrap_or(0) as u32,
        fields.rd.unwrap_or(0) as u32,
        imm,
        fields.funct3.unwrap_or(0) as u32,
        1 << kind | (imm >> 31) << IMM_NEGATIVE,
    ]
}

// ---------------------------------------------------------------------------
// Parameters, configuration, identity
// ---------------------------------------------------------------------------

/// Everything derivation takes besides the image.
///
/// Explicit, never inferred: identity is a function of every field here, so a
/// value that crept in from anywhere else would be a program identity nobody
/// could reproduce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramParams {
    /// The ceiling on the word span from `RAM_ORIGIN` to the last file-backed
    /// byte of the image. A larger program fails loudly.
    pub bytecode_size_words: u32,
    /// Every family's trace height, indexed by `FamilyId`. Menu values only.
    pub heights: [u32; family::COUNT as usize],
    /// The decoded-table construction's version. Only
    /// `constants::family::CODE_VERSION` is accepted: a table claiming another
    /// version, built by this code, would be a claim this code cannot keep.
    pub code_version: u32,
}

impl ProgramParams {
    /// The defaults of `constants::family`.
    pub fn defaults() -> ProgramParams {
        ProgramParams {
            bytecode_size_words: family::DEFAULT_BYTECODE_SIZE_WORDS,
            heights: family::DEFAULT_HEIGHTS,
            code_version: family::CODE_VERSION,
        }
    }
}

// `VmConfig`, its wire form, `ProgramIdentity` and the statement descriptor
// live in `crates/verifier-core`, so the no_std verifier binds a statement with
// the same code the prover does. They are re-exported here.
pub use verifier_core::{
    absorb_statement_descriptor, advice_first_window, public_io_words, ProgramIdentity, VmConfig,
};

/// The init families' one height, or the window rule a config breaks, as a
/// `ProgramError`. `verifier_core::window_height` is the rule.
fn window_height(config: &VmConfig) -> Result<u32, ProgramError> {
    verifier_core::window_height(config).map_err(|rule| ProgramError::WindowRule { rule })
}

/// Every way derivation refuses a program. Each is loud and names what it
/// refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramError {
    /// `ProgramParams::code_version` is not the version this code builds.
    UnsupportedCodeVersion { version: u32 },
    /// A family's height is not on `constants::family::HEIGHT_MENU`.
    HeightNotOnMenu { family: FamilyId, height: u32 },
    /// The image spans more words than `bytecode_size_words` allows.
    ProgramTooLarge {
        words: u64,
        bytecode_size_words: u32,
    },
    /// An instruction slot no family claims: the word does not decode, or the
    /// family that owns it is detached. `reason` says which.
    NotAllOpcodesSupported {
        pc: u32,
        word: u32,
        reason: &'static str,
    },
    /// A family's table cannot hold its program: its height is not strictly
    /// greater than the row after its highest live row. `pc` is that row's pc.
    TableTooShort {
        family: FamilyId,
        pc: u32,
        height: u32,
    },
    /// An `addiw`, `addw` or `subw`, compressed or not, at `pc`, where
    /// `ADD_SUB_LUI_AUIPC`'s height is `family::ADD_SUB_COMPACT_HEIGHT`: its
    /// compact form there has no sign for the result's high word
    /// (`docs/spec/add-sub.md` §6, `docs/spec/program.md` §5). The lowest
    /// such pc.
    CompactWordForm { pc: u32, word: u32 },
    /// The image's file-backed bytes reach past RAM window 0: `end`, one past
    /// the highest file-backed byte, is above `4 * height`, `height` being
    /// `INIT_TEARDOWN`'s. `docs/spec/memory.md` §3.4.
    ImageOutsideWindow { end: u64, height: u32 },
    /// A RAM window rule of `docs/spec/memory.md` §3.2 or §3.5 is broken;
    /// `rule` says which.
    WindowRule { rule: &'static str },
    /// A declaration record names an ecall number no delegation family
    /// answers: the guest and this preprocessor disagree on the ABI.
    UnknownDelegation { number: u32 },
    /// No circuit proves `family` at `height`, so no key commits its setup
    /// columns.
    NoCircuit { family: FamilyId, height: u32 },
    /// An RX family's program table cannot keep a `−1` row: the image's
    /// programs hold `ops` of its ops, at least its `height`
    /// (`docs/spec/rx.md` §3.2).
    RxTableTooShort {
        family: FamilyId,
        ops: u64,
        height: u32,
    },
    /// An RX program breaks `rule` of `docs/spec/rx.md` §3.3, 1, 2 or 3, at
    /// the op of `rpc`, `refusal` the clause ([`rx_check`]): the first
    /// program that breaks one, its lowest rule broken, the lowest rpc
    /// breaking it.
    RxProgram {
        rpc: u64,
        rule: u8,
        refusal: rx::RxRefusal,
    },
}

impl fmt::Display for ProgramError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            ProgramError::UnsupportedCodeVersion { version } => write!(
                f,
                "code version {version} is not the one this preprocessor builds ({})",
                family::CODE_VERSION
            ),
            ProgramError::HeightNotOnMenu { family, height } => write!(
                f,
                "{} height {height} is not on the trace-height menu {:?}",
                family_name(family),
                family::HEIGHT_MENU
            ),
            ProgramError::ProgramTooLarge {
                words,
                bytecode_size_words,
            } => write!(
                f,
                "the image spans {words} words from RAM_ORIGIN, above bytecode_size_words = \
                 {bytecode_size_words}"
            ),
            ProgramError::NotAllOpcodesSupported { pc, word, reason } => write!(
                f,
                "Not all opcodes supported: pc={pc:#010x}, word {word:#010x}: {reason}"
            ),
            ProgramError::TableTooShort { family, pc, height } => write!(
                f,
                "the {} table of height {height} cannot hold the instruction at pc={pc:#010x}: \
                 its height must exceed its last live row by at least one",
                family_name(family)
            ),
            ProgramError::CompactWordForm { pc, word } => write!(
                f,
                "pc={pc:#010x}, word {word:#010x}, is a word form (addiw, addw or subw), which \
                 {}'s compact height {} cannot prove: give the family a taller height",
                family_name(family::ADD_SUB_LUI_AUIPC),
                family::ADD_SUB_COMPACT_HEIGHT
            ),
            ProgramError::ImageOutsideWindow { end, height } => write!(
                f,
                "the image's file-backed bytes end at {end:#x}, past RAM window 0, which \
                 ends at 4 * {height} = {:#x}",
                4 * height as u64
            ),
            ProgramError::WindowRule { rule } => write!(f, "RAM window rule broken: {rule}"),
            ProgramError::UnknownDelegation { number } => write!(
                f,
                "the image declares ecall {number:#x}, which no delegation family answers"
            ),
            ProgramError::NoCircuit { family, height } => write!(
                f,
                "no circuit proves {} at height {height}",
                family_name(family)
            ),
            ProgramError::RxTableTooShort {
                family,
                ops,
                height,
            } => write!(
                f,
                "the {} program table of height {height} cannot hold {ops} ops: it keeps at \
                 least one -1 row",
                family_name(family)
            ),
            ProgramError::RxProgram { rpc, rule, refusal } => write!(
                f,
                "the RX op at rpc {rpc} breaks rule {rule} of docs/spec/rx.md §3.3: {refusal}"
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// The decoded tables
// ---------------------------------------------------------------------------

/// Every family table of one program, ascending by family, one per family in
/// its [`VmConfig`] and in the same order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedTables {
    /// The `ProgramParams::code_version` the tables were built under.
    pub code_version: u32,
    pub families: Vec<FamilyTable>,
}

impl DecodedTables {
    /// The table of `family`, or `None` if it is detached.
    pub fn family(&self, family: FamilyId) -> Option<&FamilyTable> {
        self.families.iter().find(|t| t.family == family)
    }
}

/// One family's decoded table, column-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyTable {
    pub family: FamilyId,
    /// The row count, which is the family's `VmConfig` height.
    pub height: u32,
    /// One bit per row, as `PolyBacking::U1` of `height` entries: set on the
    /// rows holding one of this family's instructions.
    pub live: PolyBacking,
    /// The family's [`lookup_tuple`], in its order: each column in the
    /// narrowest backing its live values fit, **zero** on rows that are not
    /// live. The padding sentinel is not stored; see
    /// [`FamilyTable::column_poly`]. None for a family that claims no pc, an
    /// RX family's program table being [`rx::program_table`]'s.
    pub columns: Vec<(RowField, PolyBacking)>,
}

impl FamilyTable {
    /// Whether `row` holds one of this family's instructions. A row at or above
    /// the table's height is not live: it is outside the table, and code there
    /// belongs to some taller family.
    pub fn is_live(&self, row: usize) -> bool {
        row < self.height as usize && read(&self.live, row) == 1
    }

    /// The value of column `column` at `row`, or `None` on a padding row.
    pub fn get(&self, column: usize, row: usize) -> Option<u32> {
        self.is_live(row)
            .then(|| read(&self.columns[column].1, row))
    }

    /// Column `column` as the polynomial a circuit reads: `height`
    /// evaluations, the stored value on a live row and `Fp::MINUS_ONE` on
    /// every other.
    pub fn column_poly(&self, column: usize) -> MultilinearPoly {
        let values = &self.columns[column].1;
        let table: Vec<Fp> = (0..self.height as usize)
            .map(|row| {
                if self.is_live(row) {
                    Fp::from_u64(read(values, row) as u64)
                } else {
                    Fp::MINUS_ONE
                }
            })
            .collect();
        MultilinearPoly::new(PolyBacking::Fp(table))
    }
}

/// Entry `i` of a small backing, as the integer it stores.
fn read(backing: &PolyBacking, i: usize) -> u32 {
    match backing {
        PolyBacking::U1(limbs, _) => ((limbs[i / 64] >> (i % 64)) & 1) as u32,
        PolyBacking::U8(v) => v[i] as u32,
        PolyBacking::U16(v) => v[i] as u32,
        PolyBacking::U32(v) => v[i],
        PolyBacking::Fp(_) | PolyBacking::Fp2(_) => {
            unreachable!("a decoded-table column is an integer column")
        }
    }
}

/// `values` in the narrowest small backing that holds its largest entry.
fn narrowest(values: Vec<u32>) -> PolyBacking {
    let max = values.iter().copied().max().unwrap_or(0);
    if max <= 1 {
        let mut limbs = vec![0u64; values.len().div_ceil(64)];
        for (i, v) in values.iter().enumerate() {
            limbs[i / 64] |= (*v as u64) << (i % 64);
        }
        PolyBacking::U1(limbs, values.len())
    } else if max <= u8::MAX as u32 {
        PolyBacking::U8(values.into_iter().map(|v| v as u8).collect())
    } else if max <= u16::MAX as u32 {
        PolyBacking::U16(values.into_iter().map(|v| v as u16).collect())
    } else {
        PolyBacking::U32(values)
    }
}

// ---------------------------------------------------------------------------
// Derivation
// ---------------------------------------------------------------------------

/// The delegation families the image **declares**, ascending.
///
/// A delegation family claims no pc — its ecall number is in `a7` at run time,
/// not in any instruction word — so what puts one in the config is the record
/// its SDK shim emits: the ecall number, in the ELF section
/// `delegation::SECTION`, which the linker keeps exactly when the shim is
/// linked and `loader::load_elf` reads into `image.delegations`. Every family
/// of a declared number is present.
pub fn declared_delegations(image: &ProgramImage) -> Result<Vec<FamilyId>, ProgramError> {
    let mut found = Vec::new();
    for &number in &image.delegations {
        if delegation_family(number).is_none() {
            return Err(ProgramError::UnknownDelegation { number });
        }
        found.extend(delegation_families(number));
    }
    found.sort_unstable();
    found.dedup();
    Ok(found)
}

/// The height derivation gives `family`: the caller's, except where the height
/// is not a choice.
///
/// The two **public value** families are pinned to
/// `family::PUBLIC_WINDOW_HEIGHT` whatever `params` says, because a window's
/// first address is `4 * height * window` — the height is what places the
/// windows, and only that one entry of the menu puts
/// `guest_memory::PUBLIC_INPUT_ORIGIN` and `guest_memory::PUBLIC_OUTPUT_ORIGIN`
/// in two distinct windows (`docs/spec/public-values.md` §2). So there is
/// nothing a caller could usefully say, and "every family at `h`" keeps
/// meaning every family whose height is a choice.
///
/// Derivation pins it; **decoding refuses** a wrong one. The check that
/// matters for soundness is `verifier_core::window_height`, which runs on
/// `VmConfig::from_bytes` — bytes a verifier was handed — and not here, where
/// the input is the caller's own.
fn height_of(family: FamilyId, params: &ProgramParams) -> u32 {
    match family {
        family::PUBLIC_INPUT | family::PUBLIC_OUTPUT => family::PUBLIC_WINDOW_HEIGHT,
        _ => params.heights[family as usize],
    }
}

/// Decode a program into its family tables, and derive its `VmConfig`.
///
/// The family set is derived, never chosen: an instruction family is present
/// exactly when it claims at least one pc, a delegation family exactly when
/// the image declares it ([`declared_delegations`]), and a window family
/// always (`docs/spec/program.md` §7).
/// [`ProgramError`] names every refusal.
///
/// `image` must satisfy `ProgramImage`'s documented invariants, which
/// `loader::load_elf` and the wire-form reader establish: an even
/// `slot_base`, every 32-bit instruction followed by its second halfword. A
/// hand-built image that breaks them is a caller error, and trips the
/// partition assertion rather than producing a table.
pub fn decode_program(
    image: &ProgramImage,
    params: &ProgramParams,
) -> Result<(DecodedTables, VmConfig), ProgramError> {
    decode_program_detaching(image, params, &[])
}

/// [`decode_program`], with `detached` families unavailable to claim a pc.
///
/// **A test hook, and the only way to force a detachment**: internal, and
/// public only for `program`'s own tests. It exists to show that detachment
/// is sound: an instruction whose family is not available is claimed by no
/// family, which is the same loud failure as an instruction no family knows.
/// Production derivation detaches nothing it did not derive. Detaching
/// `INIT_TEARDOWN` or `ZERO_WINDOWS` leaves it out of the family set, which
/// is refused.
#[doc(hidden)]
pub fn decode_program_detaching(
    image: &ProgramImage,
    params: &ProgramParams,
    detached: &[FamilyId],
) -> Result<(DecodedTables, VmConfig), ProgramError> {
    if params.code_version != family::CODE_VERSION {
        return Err(ProgramError::UnsupportedCodeVersion {
            version: params.code_version,
        });
    }
    for family in FAMILIES {
        let height = height_of(family, params);
        if !family::HEIGHT_MENU.contains(&height) {
            return Err(ProgramError::HeightNotOnMenu { family, height });
        }
    }

    // The bytecode ceiling: the word span from the bottom of RAM to the last
    // file-backed byte, which is what an init family enumerating image words
    // in closed form would have to cover.
    let image_end = file_bytes_end(image).unwrap_or(guest_memory::RAM_ORIGIN as u64);
    let words = image_end
        .saturating_sub(guest_memory::RAM_ORIGIN as u64)
        .div_ceil(4);
    if words > params.bytecode_size_words as u64 {
        return Err(ProgramError::ProgramTooLarge {
            words,
            bytecode_size_words: params.bytecode_size_words,
        });
    }

    // Claim every instruction slot.
    let mut claims: Vec<Vec<(usize, [u32; 8])>> = vec![Vec::new(); family::COUNT as usize];
    for (i, slot) in image.slots.iter().enumerate() {
        let Slot::Instruction { word, compressed } = *slot else {
            continue;
        };
        let pc = image.slot_base + 2 * i as u32;
        let instr = decode(word).map_err(|e| ProgramError::NotAllOpcodesSupported {
            pc,
            word,
            reason: e.reason,
        })?;
        let (family, kind) = row_kind(&instr);
        if detached.contains(&family) {
            return Err(ProgramError::NotAllOpcodesSupported {
                pc,
                word,
                reason: "the family that owns this instruction is detached",
            });
        }
        // The compact form holds `rd_lo_sign` 0, so a W kind's sign extension
        // rests on no row of its table being one: the table is bound by the
        // identity, and this is what keeps the W kinds out of it
        // (`docs/spec/add-sub.md` §6). Slots are swept in address order, so
        // the pc named is the lowest.
        if family == family::ADD_SUB_LUI_AUIPC
            && height_of(family, params) == family::ADD_SUB_COMPACT_HEIGHT
            && matches!(kind, alu::ADDIW | alu::ADDW | alu::SUBW)
        {
            return Err(ProgramError::CompactWordForm { pc, word });
        }
        claims[family as usize].push(((pc / 2) as usize, row_values(&instr, pc, compressed)));
    }

    // The family set, and one table per member.
    let mut config = VmConfig {
        families: Vec::new(),
        bytecode_size_words: params.bytecode_size_words,
    };
    let mut tables = DecodedTables {
        code_version: params.code_version,
        families: Vec::new(),
    };
    let declared = declared_delegations(image)?;
    // The identity binds every op of every RX program, and no circuit reads
    // an op's form: a program `docs/spec/rx.md` §3.3 forbids is refused
    // here, before its tables are built.
    if image.delegations.contains(&ecall::RX_RUN) {
        rx_check(image)?;
    }
    for family in FAMILIES {
        let rows = &claims[family as usize];
        // Three presence rules, and no fourth. A family that claims a pc is
        // present because it claims one. A **window** family is present in
        // every config — the two RAM window ones (`docs/spec/memory.md` §3.2),
        // the two public value ones and `ADVICE_WINDOWS`
        // (`docs/spec/public-values.md` §4). A **delegation** family is present
        // exactly when the image declares it — never because a caller asked.
        let always = (family == family::INIT_TEARDOWN
            || family == family::ZERO_WINDOWS
            || family == family::ADVICE_WINDOWS
            || family == family::PUBLIC_INPUT
            || family == family::PUBLIC_OUTPUT
            || declared.contains(&family))
            && !detached.contains(&family);
        if rows.is_empty() && !always {
            continue;
        }
        let height = height_of(family, params);
        if rx::has_program_table(family) {
            rx::check_fits(image, family, height)?;
        }
        if let Some((last, values)) = rows.last() {
            // Slots are swept in address order, so the last claim is the
            // highest row.
            if *last as u64 + 1 >= height as u64 {
                return Err(ProgramError::TableTooShort {
                    family,
                    pc: values[0],
                    height,
                });
            }
        }
        config.families.push((family, height));
        tables.families.push(build_table(family, height, rows));
    }

    // RAM window 0, `INIT_TEARDOWN`'s, holds every file-backed byte: the image
    // column is exactly that window, so a byte above it would read as zero.
    // `docs/spec/memory.md` §3.4.
    let height = window_height(&config)?;
    if let Some(end) = file_bytes_end(image) {
        if end > 4 * height as u64 {
            return Err(ProgramError::ImageOutsideWindow { end, height });
        }
    }

    check_partition(image, &tables);
    Ok((tables, config))
}

/// One past the highest file-backed byte of the image, over the segments with
/// file bytes; `None` when no segment has any. A segment without — `.bss`, the
/// heap-and-stack reservation — holds no image byte, wherever it lies.
fn file_bytes_end(image: &ProgramImage) -> Option<u64> {
    image
        .segments
        .iter()
        .filter(|s| !s.bytes.is_empty())
        .map(|s| s.vaddr as u64 + s.bytes.len() as u64)
        .max()
}

/// One family's table from its claimed rows.
fn build_table(family: FamilyId, height: u32, rows: &[(usize, [u32; 8])]) -> FamilyTable {
    let height_usize = height as usize;
    let mut live = vec![0u32; height_usize];
    for (row, _) in rows {
        live[*row] = 1;
    }
    let mask = field_mask(family);
    let columns = ROW_FIELDS
        .iter()
        .enumerate()
        .filter(|(k, _)| mask & (1 << k) != 0)
        .map(|(k, field)| {
            let mut values = vec![0u32; height_usize];
            for (row, row_values) in rows {
                values[*row] = row_values[k];
            }
            (*field, narrowest(values))
        })
        .collect();
    FamilyTable {
        family,
        height,
        live: narrowest(live),
        columns,
    }
}

/// The family-partition assertion: every instruction slot is live in exactly
/// one table, and no table has a live row anywhere else.
///
/// Claiming is a function of the decoded instruction, so two families cannot
/// claim one pc by construction and a pc no family claims has already failed
/// derivation. This re-reads the finished tables rather than trusting that
/// argument, and a failure is a broken invariant of this crate, not something
/// a program can cause.
fn check_partition(image: &ProgramImage, tables: &DecodedTables) {
    let mut instructions = 0usize;
    for (i, slot) in image.slots.iter().enumerate() {
        if let Slot::Instruction { .. } = slot {
            instructions += 1;
            let row = (image.slot_base / 2) as usize + i;
            let owners: Vec<&FamilyTable> =
                tables.families.iter().filter(|t| t.is_live(row)).collect();
            assert_eq!(
                owners.len(),
                1,
                "family partition: pc={:#010x} is claimed by {} families",
                2 * row,
                owners.len()
            );
            assert_eq!(
                owners[0].get(0, row),
                Some(2 * row as u32),
                "decoded table: row {row} must hold pc {:#010x}",
                2 * row
            );
        }
    }
    let live: usize = tables
        .families
        .iter()
        .map(|t| (0..t.height as usize).filter(|r| t.is_live(*r)).count())
        .sum();
    assert_eq!(
        live, instructions,
        "family partition: the tables hold {live} live rows for {instructions} instructions"
    );
}

// ---------------------------------------------------------------------------
// Identity and the statement descriptor
// ---------------------------------------------------------------------------

/// The verifier's RAM window rules over the statement,
/// `docs/spec/memory.md` §3.5, as a `ProgramError`:
/// `verifier_core::check_memory_windows` is the rule, and its doc the
/// precondition. A breach is `WindowRule`, its `rule` naming which.
pub fn check_memory_windows(
    config: &VmConfig,
    shard_counts: &[u32],
    windows: &[u32],
) -> Result<(), ProgramError> {
    verifier_core::check_memory_windows(config, shard_counts, windows)
        .map_err(|rule| ProgramError::WindowRule { rule })
}

/// RAM window 0's initial words, the image column: row `y` is
/// `image.initial_word(4y)`, `height` rows, `height` being `INIT_TEARDOWN`'s.
/// It is that family's one setup column. `docs/spec/memory.md` §3.4.
///
/// `U32`-backed: a word is 32 bits, and nothing narrower holds every image.
pub fn image_init_column(image: &ProgramImage, height: u32) -> MultilinearPoly {
    let words = (0..height).map(|y| image.initial_word(4 * y)).collect();
    MultilinearPoly::new(PolyBacking::U32(words))
}

/// A family's setup columns in `S` order, as its fill lays them out: its
/// decoded table's columns in lookup-tuple order, `INIT_TEARDOWN`'s
/// [`image_init_column`], or an RX family's program table and `RX_CHAL`'s
/// binomial table after it ([`rx::setup_columns`]), then the packed generic
/// table for a family that reads it (`docs/spec/lookup.md` §9).
pub fn setup_columns(
    image: &ProgramImage,
    tables: &DecodedTables,
    circuit: &FamilyCircuit,
) -> Vec<MultilinearPoly> {
    let vars = circuit.artifact.trace_vars;
    let mut out: Vec<MultilinearPoly> = if circuit.family == family::INIT_TEARDOWN {
        vec![image_init_column(image, 1 << vars)]
    } else if rx::is_rx(circuit.family) {
        rx::setup_columns(image, circuit.family, 1 << vars)
    } else {
        tables.family(circuit.family).map_or(Vec::new(), |t| {
            (0..t.columns.len()).map(|j| t.column_poly(j)).collect()
        })
    };
    if circuit.reads_generic_table() {
        out.extend(lookup_tables::generic_table(vars));
    }
    assert_eq!(
        out.len(),
        circuit.artifact.setup.len(),
        "{}: the setup columns are the circuit's",
        family_name(circuit.family)
    );
    out
}

/// Every family's setup columns committed under its shard shape's root level
/// and `pcs`, in `circuits`' order: the opener the prover keeps, or `None` for
/// a family with no setup column.
pub fn setup_openers(
    image: &ProgramImage,
    tables: &DecodedTables,
    circuits: &[FamilyCircuit],
    pcs: &Setup,
) -> Vec<Option<Opener>> {
    circuits
        .iter()
        .map(|c| {
            let columns = setup_columns(image, tables, c);
            let refs: Vec<&MultilinearPoly> = columns.iter().collect();
            let root = opening_shape(&c.artifact)
                .root()
                .expect("a registered shape has a root level");
            (!refs.is_empty()).then(|| commit(pcs.prefix(), &root, &Source::Columns(&refs)))
        })
        .collect()
}

/// A setup opener's commitment; a family with no setup column has the empty
/// one.
pub fn setup_commitment(opener: Option<&Opener>) -> Commitment {
    opener.map_or(Commitment(Vec::new()), |o| o.commitment.clone())
}

/// The program's identity, `docs/spec/program.md` §8:
/// `verifier_core::identity_digest` over the code version, the static
/// `VmConfig`, the entry pc and every family's setup commitment and circuit
/// digest — so it binds every instruction, every file byte of the image and
/// every circuit. Commits every setup column to compute them.
pub fn program_identity(
    image: &ProgramImage,
    tables: &DecodedTables,
    config: &VmConfig,
) -> Result<ProgramIdentity, ProgramError> {
    let circuits = config
        .families
        .iter()
        .map(|&(family, height)| {
            config
                .circuit(family, height.trailing_zeros())
                .ok_or(ProgramError::NoCircuit { family, height })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let pcs = pcs::shared_setup();
    let commitments: Vec<Commitment> = setup_openers(image, tables, &circuits, &pcs)
        .iter()
        .map(|o| setup_commitment(o.as_ref()))
        .collect();
    Ok(verifier_core::identity_digest(
        tables.code_version,
        config,
        image.entry,
        &commitments,
        &circuits,
    ))
}
