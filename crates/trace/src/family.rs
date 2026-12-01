//! The per-family trace buffers: one row per executed cycle, column-major,
//! holding every value the cycle's memory queries carried, in small types.
//!
//! Rows are live rows only. There is no padding here and no polynomial: what
//! a padding row holds, and how a column becomes a multilinear, belong to the
//! memory column builders and the family fills that read these rows.

use program::FamilyId;

use crate::log::AddressSpace;

/// What a query does in its cycle. A role fixes the query's address space and
/// its in-cycle slot, and the order of [`ROLES`] fixes its place among
/// the cycle's events.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    /// Slot 1, a register read: `rs1`. On an ecall row, `a7`.
    Rs1,
    /// Slot 2, a register read: `rs2`. On an ecall row, `a0` — its one
    /// argument, the exit status.
    Rs2,
    /// Slot 2, a RAM read: a load's word.
    Load,
    /// Slot 3, a RAM query: a store's or an atomic's word.
    Ram,
    /// Slot 3, a register write: `rd`. On an ecall row, `a0`, the result.
    Rd,
}

/// Every role, in order. A cycle's events are its pc query, then one
/// query per role it has, in this order.
///
/// Eight is the ceiling: `Row::present` is a `u8` with one bit per role, so a
/// ninth role widens it, and that is a schema change
/// (`docs/spec/execution-trace.md` §7). There are five, so three bits are
/// spare.
pub const ROLES: [Role; 5] = [Role::Rs1, Role::Rs2, Role::Load, Role::Ram, Role::Rd];

impl Role {
    /// The in-cycle slot.
    pub fn delta(self) -> u64 {
        match self {
            Role::Rs1 => 1,
            Role::Rs2 | Role::Load => 2,
            Role::Ram | Role::Rd => 3,
        }
    }

    /// The address space.
    pub fn space(self) -> AddressSpace {
        match self {
            Role::Load | Role::Ram => AddressSpace::Ram,
            _ => AddressSpace::Reg,
        }
    }
}

/// One query as a row holds it. Its write timestamp is not stored: it is
/// `4 * cycle + role.delta()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Query {
    pub addr: u32,
    pub read_ts: u64,
    /// A register's 64 bits, or a RAM word's 32.
    pub read_value: u64,
    pub write_value: u64,
}

impl Query {
    /// What a row holds for a role it does not have.
    pub const ABSENT: Query = Query {
        addr: 0,
        read_ts: 0,
        read_value: 0,
        write_value: 0,
    };
}

/// One executed cycle.
///
/// The pc query is `pc` read and `next_pc` written, at slot 0; its read
/// timestamp is not stored because it is always the previous cycle's, `4 *
/// (cycle - 1)`. Bit `r` of `present` is set exactly when the cycle has a
/// query in role `ROLES[r]`; every other entry of `queries` is
/// [`Query::ABSENT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub cycle: u64,
    pub pc: u32,
    pub next_pc: u32,
    pub present: u8,
    pub queries: [Query; 8],
}

impl Row {
    /// The query in `role`, if the cycle has one.
    pub fn query(&self, role: Role) -> Option<Query> {
        (self.present & (1 << role as u8) != 0).then(|| self.queries[role as usize])
    }
}

/// One shard's rows of one cycle-owning family: a borrowed window into a trace
/// buffer, `[index·height, min((index+1)·height, len))`
/// (`docs/spec/streaming.md` §4).
///
/// A fill reads its shard through this and never indexes the whole buffer, so
/// one fill serves a slice of an archived execution and a streaming executor's
/// freshly filled chunk alike — the two differ only in who owns the rows.
#[derive(Clone, Copy, Debug)]
pub struct RowSlice<'a> {
    trace: &'a FamilyTrace,
    start: usize,
    len: usize,
}

impl<'a> RowSlice<'a> {
    /// Shard `index`'s rows of `trace` at `height`. A shard past the buffer's
    /// end is empty rather than an error: a plan cuts no such shard, and a
    /// family that never ran has no rows at all.
    pub fn shard(trace: &'a FamilyTrace, index: u32, height: usize) -> RowSlice<'a> {
        let start = (index as usize * height).min(trace.len());
        let len = (start + height).min(trace.len()) - start;
        RowSlice { trace, start, len }
    }

    /// How many live rows this shard holds; at most the height.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The family whose rows these are.
    pub fn family(&self) -> FamilyId {
        self.trace.family
    }

    /// Row `i` of the shard.
    pub fn row(&self, i: usize) -> Row {
        assert!(i < self.len, "row {i} of a {}-row shard", self.len);
        self.trace.row(self.start + i)
    }

    /// The shard's cycle column: one cycle number per live row, ascending.
    pub fn cycles(&self) -> &'a [u64] {
        &self.trace.cycle[self.start..self.start + self.len]
    }
}

/// One shard's entries of one delegation family: a borrowed window into a
/// [`DelegationTrace`], the cut [`RowSlice`] takes over a [`FamilyTrace`].
#[derive(Clone, Copy, Debug)]
pub struct FrameSlice<'a> {
    trace: &'a DelegationTrace,
    start: usize,
    len: usize,
}

impl<'a> FrameSlice<'a> {
    /// Shard `index`'s entries of `trace` at `height` rows: `height` divided
    /// by the family's rows an entry (`program::delegation_rows`), a power of
    /// two that a height always holds whole.
    ///
    /// A whole-call family's (`program::whole_calls`) are instead the calls
    /// the executor's flushes put in that shard, [`crate::whole_call_shards`]
    /// over the buffer's own calls, an entry's cycle naming its call
    /// (`docs/spec/rx.md` §7). A shard past the last is empty, as one past
    /// the buffer's end is.
    pub fn shard(trace: &'a DelegationTrace, index: u32, height: usize) -> FrameSlice<'a> {
        let per = height / program::delegation_rows(trace.family) as usize;
        let (start, len) = if program::whole_calls(trace.family) {
            let shards = crate::whole_call_shards(trace.calls(), per as u64);
            let start: u64 = shards.iter().take(index as usize).sum();
            let len = shards.get(index as usize).copied().unwrap_or(0);
            (start as usize, len as usize)
        } else {
            let start = (index as usize * per).min(trace.len());
            (start, (start + per).min(trace.len()) - start)
        };
        FrameSlice { trace, start, len }
    }

    /// How many entries this shard holds; at most the height.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The family whose entries these are.
    pub fn family(&self) -> FamilyId {
        self.trace.family
    }

    /// The requesting cycle of each entry.
    pub fn cycles(&self) -> &'a [u64] {
        &self.trace.cycle[self.start..self.start + self.len]
    }

    /// Where each entry's words begin: a call's frame, a call's first array,
    /// an op.
    pub fn bases(&self) -> &'a [u32] {
        &self.trace.base[self.start..self.start + self.len]
    }

    /// Carried value `k` of each of this shard's entries: an op's
    /// (`constants::delegation::mpt::CARRY`) or an `MPT_ROOT` call's.
    pub fn carry(&self, k: usize) -> &'a [u64] {
        &self.trace.carry[k][self.start..self.start + self.len]
    }

    /// Frame word `j`'s four columns over this shard's invocations.
    pub fn word(&self, j: usize) -> WordSlice<'a> {
        let c = &self.trace.words[j];
        let (a, b) = (self.start, self.start + self.len);
        WordSlice {
            addr: &c.addr[a..b],
            read_ts: &c.read_ts[a..b],
            read_value: &c.read_value[a..b],
            write_value: &c.write_value[a..b],
        }
    }
}

/// One frame word's four columns over one shard's invocations.
#[derive(Clone, Copy, Debug)]
pub struct WordSlice<'a> {
    pub addr: &'a [u32],
    pub read_ts: &'a [u64],
    pub read_value: &'a [u64],
    pub write_value: &'a [u64],
}

/// One role's four columns.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct QueryColumns {
    pub addr: Vec<u32>,
    pub read_ts: Vec<u64>,
    pub read_value: Vec<u64>,
    pub write_value: Vec<u64>,
}

/// One family's rows, column-major: every column has one entry per row, and
/// the row count is the family's occupancy.
///
/// The column names are `cycle`, `pc`, `next_pc`, `present`, and for
/// each role `r` in [`ROLES`] order `r.addr`, `r.read_ts`, `r.read_value`
/// and `r.write_value` — `rs1.addr` through `rd.write_value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyTrace {
    pub family: FamilyId,
    /// The family's `VmConfig` height, so the buffer says how it will be
    /// sharded without the config beside it.
    pub height: u32,
    pub cycle: Vec<u64>,
    pub pc: Vec<u32>,
    pub next_pc: Vec<u32>,
    pub present: Vec<u8>,
    /// Indexed by `role as usize`.
    pub queries: [QueryColumns; 8],
}

impl FamilyTrace {
    pub fn new(family: FamilyId, height: u32) -> FamilyTrace {
        FamilyTrace {
            family,
            height,
            cycle: Vec::new(),
            pc: Vec::new(),
            next_pc: Vec::new(),
            present: Vec::new(),
            queries: Default::default(),
        }
    }

    /// The occupancy: how many rows the family has.
    pub fn len(&self) -> usize {
        self.cycle.len()
    }

    pub fn is_empty(&self) -> bool {
        self.cycle.is_empty()
    }

    pub fn push(&mut self, row: &Row) {
        self.cycle.push(row.cycle);
        self.pc.push(row.pc);
        self.next_pc.push(row.next_pc);
        self.present.push(row.present);
        for (columns, q) in self.queries.iter_mut().zip(&row.queries) {
            columns.addr.push(q.addr);
            columns.read_ts.push(q.read_ts);
            columns.read_value.push(q.read_value);
            columns.write_value.push(q.write_value);
        }
    }

    /// Row `i`, gathered back out of the columns.
    pub fn row(&self, i: usize) -> Row {
        let mut queries = [Query::ABSENT; 8];
        for (q, columns) in queries.iter_mut().zip(&self.queries) {
            *q = Query {
                addr: columns.addr[i],
                read_ts: columns.read_ts[i],
                read_value: columns.read_value[i],
                write_value: columns.write_value[i],
            };
        }
        Row {
            cycle: self.cycle[i],
            pc: self.pc[i],
            next_pc: self.next_pc[i],
            present: self.present[i],
            queries,
        }
    }
}

/// One **delegation** family's entries, column-major: one per call, or for an
/// op family one per op or hash op of a call's program
/// (`program::delegation_per`).
///
/// An entry is not a cycle: it rides the cycle whose ecall requested it, and
/// its memory queries are its words — a call's frame, `words[j]` at
/// `base + 4j`, or a call's arrays, each word at its array's address plus
/// four a word (`constants::delegation::Per::Arrays`), or a decode call's
/// frame, polynomial and the source words it read, the slots past them
/// [`Query::ABSENT`] and no query (`Per::Decode`), or an op's two words at
/// `base` and its block's at its arg, a JOIN's block slots [`Query::ABSENT`]
/// (`Per::Op`) — each written at
/// `4·cycle + constants::delegation::FRAME_DELTA`. A frame does not fit
/// [`Row`]'s query slots, so it lives here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationTrace {
    pub family: FamilyId,
    /// The family's `VmConfig` height.
    pub height: u32,
    /// The requesting cycle, one per entry.
    pub cycle: Vec<u64>,
    /// Where an entry's words begin, one per entry: a call's frame, a call's
    /// first array, an op.
    pub base: Vec<u32>,
    /// The entry's word queries, in order.
    pub words: Vec<QueryColumns>,
    /// What each entry carries, `program::delegation_carry` columns: an op's
    /// value, its index and a JOIN's parked value; an `MPT_ROOT` call's last
    /// `pending`; none for any other call or its arrays.
    pub carry: Vec<Vec<u64>>,
}

impl DelegationTrace {
    /// An empty buffer for `family` at `height`, with `width` frame words and
    /// the family's carry.
    pub fn new(family: FamilyId, height: u32, width: usize) -> DelegationTrace {
        DelegationTrace {
            family,
            height,
            cycle: Vec::new(),
            base: Vec::new(),
            words: vec![QueryColumns::default(); width],
            carry: vec![Vec::new(); program::delegation_carry(family)],
        }
    }

    /// How many entries the family recorded.
    pub fn len(&self) -> usize {
        self.cycle.len()
    }

    /// How many rows they take: `program::delegation_rows` each.
    pub fn rows(&self) -> u64 {
        self.len() as u64 * program::delegation_rows(self.family) as u64
    }

    /// How many entries each call holds, in order: the runs of one cycle,
    /// a call's entries riding its ecall's cycle together and two calls'
    /// cycles differing. A whole-call family's shards are cut by these
    /// (`docs/spec/rx.md` §7).
    pub fn calls(&self) -> impl Iterator<Item = u64> + '_ {
        self.cycle
            .chunk_by(|a, b| a == b)
            .map(|run| run.len() as u64)
    }

    pub fn is_empty(&self) -> bool {
        self.cycle.is_empty()
    }

    /// Append one entry: one query per frame word, in frame order, and what
    /// it carries.
    pub fn push(&mut self, cycle: u64, base: u32, words: &[Query], carry: &[u64]) {
        assert_eq!(
            (words.len(), carry.len()),
            (self.words.len(), self.carry.len()),
            "delegation buffer: an entry of {} words carrying {} in a {}-word frame carrying {}",
            words.len(),
            carry.len(),
            self.words.len(),
            self.carry.len()
        );
        for (column, v) in self.carry.iter_mut().zip(carry) {
            column.push(*v);
        }
        self.cycle.push(cycle);
        self.base.push(base);
        for (columns, q) in self.words.iter_mut().zip(words) {
            columns.addr.push(q.addr);
            columns.read_ts.push(q.read_ts);
            columns.read_value.push(q.read_value);
            columns.write_value.push(q.write_value);
        }
    }
}

/// Every family's buffer, one per family of the `VmConfig`, in its order —
/// including those this execution never reached, which are empty. Ascending by
/// family id.
///
/// A delegation family's buffer is a [`DelegationTrace`] in `delegations`;
/// every other family's is a [`FamilyTrace`] in `families`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyTraces {
    pub families: Vec<FamilyTrace>,
    pub delegations: Vec<DelegationTrace>,
}

impl FamilyTraces {
    /// The buffer of `family`, or `None` if the config has no such family or
    /// it is a delegation family.
    pub fn family(&self, family: FamilyId) -> Option<&FamilyTrace> {
        self.families.iter().find(|t| t.family == family)
    }

    /// The delegation buffer of `family`, or `None`.
    pub fn delegation(&self, family: FamilyId) -> Option<&DelegationTrace> {
        self.delegations.iter().find(|t| t.family == family)
    }

    /// Every buffer's row count, ascending by family id: the shape a
    /// `CycleProfile` has. A delegation buffer's is its entries times the
    /// family's rows an entry.
    pub fn row_counts(&self) -> Vec<(FamilyId, u64)> {
        let mut out: Vec<(FamilyId, u64)> = self
            .families
            .iter()
            .map(|t| (t.family, t.len() as u64))
            .chain(self.delegations.iter().map(|t| (t.family, t.rows())))
            .collect();
        out.sort_by_key(|(f, _)| *f);
        out
    }

    /// Each whole-call family's calls (`program::whole_calls`), ascending by
    /// family id: the shape `CycleProfile::whole_calls` has, each call's
    /// entries in order ([`DelegationTrace::calls`]).
    pub fn whole_calls(&self) -> Vec<(FamilyId, Vec<u64>)> {
        let mut out: Vec<(FamilyId, Vec<u64>)> = self
            .delegations
            .iter()
            .filter(|t| program::whole_calls(t.family))
            .map(|t| (t.family, t.calls().collect()))
            .collect();
        out.sort_by_key(|(f, _)| *f);
        out
    }
}
