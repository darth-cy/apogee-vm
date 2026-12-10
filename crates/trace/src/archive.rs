//! The trace archive: the self-contained post-execution snapshot, held whole
//! in memory — an execution's family buffers, its memory event log, its cycle
//! profile, its public values and its advice. The prover's per-shard
//! component reads one, and `checker`'s tamper harness is built on it
//! (`docs/spec/streaming.md` §6).
//!
//! # What it holds
//!
//! One run's parts, and they must agree: `check_parts` is the rule, and the
//! constructor applies it, so every archive that can be built is one
//! execution's.

use constants::delegation::Per;
use constants::{family, memory};

use crate::family::{DelegationTrace, FamilyTraces, Query, Row, ROLES};
use crate::log::{AddressSpace, MemoryEvent, MemoryEventLog};
use crate::CycleProfile;

/// An execution's **public values**: the public input window's payload and the
/// journal's (`docs/spec/public-values.md`). `transcript::io_digest(&input,
/// &output)` is the public I/O digest, and the two windows are what bind it to
/// the execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IoStreams {
    pub input: Vec<u8>,
    pub output: Vec<u8>,
}

/// The snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceArchive {
    traces: FamilyTraces,
    log: MemoryEventLog,
    profile: CycleProfile,
    io: IoStreams,
    /// The prover's advice bytes, from `guest_memory::ADVICE_ORIGIN` up: an
    /// input of the execution, like the public input, and one the per-shard
    /// component needs to rebuild `ADVICE_WINDOWS`' init column
    /// (`docs/spec/public-values.md` §6). Nothing binds it; it is here so the
    /// snapshot is self-contained.
    advice: Vec<u8>,
}

impl TraceArchive {
    /// The archive of one run: `trace_run`'s outputs and the streams its
    /// `Execution` recorded.
    ///
    /// The three trace parts must be one run's — the family rows, the log
    /// and the profile agreeing by `check_parts`. Parts that disagree are a
    /// caller error and panic.
    pub fn from_execution(
        traces: FamilyTraces,
        log: MemoryEventLog,
        profile: CycleProfile,
        io: IoStreams,
        advice: Vec<u8>,
    ) -> TraceArchive {
        if let Err(e) = check_parts(&traces, log.events(), &profile) {
            panic!("TraceArchive::from_execution: {e}");
        }
        TraceArchive {
            traces,
            log,
            profile,
            io,
            advice,
        }
    }

    pub fn family_traces(&self) -> &FamilyTraces {
        &self.traces
    }

    pub fn memory_log(&self) -> &MemoryEventLog {
        &self.log
    }

    pub fn cycle_profile(&self) -> &CycleProfile {
        &self.profile
    }

    pub fn io_streams(&self) -> &IoStreams {
        &self.io
    }

    /// The prover's advice bytes, from `guest_memory::ADVICE_ORIGIN` up.
    pub fn advice(&self) -> &[u8] {
        &self.advice
    }
}

/// The parts of a post-execution snapshot agree: the rule the constructor
/// applies.
///
/// - every buffer names a family `constants::family` has, and one that
///   claims a pc — a window family claims none, so its buffer is empty;
/// - every buffer's columns have one length, its height is on the menu, no
///   `present` bit names a role past the sixth, a role a row does not have
///   is `Query::ABSENT`, and the families ascend;
/// - a whole-call family's calls ascend by cycle and each fits a shard;
/// - the profile counts the buffers, row for row, and keeps their calls;
/// - the rows' cycles are exactly `1..=total`, each once;
/// - every event names an address its space has, lies on the 38-bit clock
///   and reads strictly before it writes;
/// - and the log is exactly the one the rows rebuild — each row's pc query,
///   then its present roles in `ROLES` order — event for event.
///
/// Whether the log is a correct execution is `MemoryEventLog::self_check`'s
/// question, not this one's; this says only that the snapshot is one thing.
fn check_parts(
    traces: &FamilyTraces,
    events: &[MemoryEvent],
    profile: &CycleProfile,
) -> Result<(), String> {
    for (i, t) in traces.families.iter().enumerate() {
        let n = t.cycle.len();
        if !program::FAMILIES.contains(&t.family) {
            return Err(format!("family {} is not in constants::family", t.family));
        }
        // A family whose rows are not cycles owns no buffer rows: every window
        // family.
        if !family::CYCLE_OWNING[t.family as usize] && n != 0 {
            return Err(format!(
                "{} claims no pc, yet its buffer holds {n} rows",
                program::family_name(t.family)
            ));
        }
        let columns_agree = t.pc.len() == n
            && t.next_pc.len() == n
            && t.present.len() == n
            && t.queries.iter().all(|q| {
                q.addr.len() == n
                    && q.read_ts.len() == n
                    && q.read_value.len() == n
                    && q.write_value.len() == n
            });
        if !columns_agree {
            return Err(format!("family {}'s columns differ in length", t.family));
        }
        if !family::HEIGHT_MENU.contains(&t.height) {
            return Err(format!(
                "family {}'s height {} is not on the menu",
                t.family, t.height
            ));
        }
        if i > 0 && traces.families[i - 1].family >= t.family {
            return Err("the family buffers are not in ascending family order".into());
        }
        for r in 0..n {
            let row = t.row(r);
            // There are five roles and `present` is a `u8`, so bits 5 to 7
            // name nothing and a row carrying one is malformed. A sixth role
            // narrows the spare bits, which is a schema change
            // (`docs/spec/execution-trace.md` §7).
            const SPARE: u8 = !0 << ROLES.len();
            if row.present & SPARE != 0 {
                return Err(format!(
                    "family {} row {r}'s present mask names a role that does not exist",
                    t.family
                ));
            }
            for role in ROLES {
                if row.query(role).is_none() && row.queries[role as usize] != Query::ABSENT {
                    return Err(format!(
                        "family {} row {r} holds a {role:?} query its present mask does \
                         not name",
                        t.family
                    ));
                }
            }
        }
    }
    // The delegation buffers: one entry per call or per op of one, whose word
    // events ride the requesting cycle and are checked against the log at that
    // cycle — the first family recording the kind of entry, once: a family
    // expanding the entry holds the same entries and touches no RAM. Within a
    // cycle the call's frame comes first, then its ops in order or its arrays,
    // ascending family id and a stable sort keeping both.
    let mut invocations: Vec<(u64, &DelegationTrace, usize)> = Vec::new();
    for t in &traces.delegations {
        let n = t.cycle.len();
        let shaped = program::delegation_frame_words(t.family) == Some(t.words.len())
            && program::delegation_carry(t.family) == t.carry.len();
        if !shaped {
            return Err(format!(
                "family {}'s buffer is not a delegation frame",
                t.family
            ));
        }
        let columns_agree = t.base.len() == n
            && t.words.iter().all(|q| {
                q.addr.len() == n
                    && q.read_ts.len() == n
                    && q.read_value.len() == n
                    && q.write_value.len() == n
            })
            && t.carry.iter().all(|c| c.len() == n);
        if !columns_agree {
            return Err(format!("family {}'s columns differ in length", t.family));
        }
        // A whole-call family's shards are cut by its calls, the runs of one
        // cycle, so its calls ascend and each fits a shard
        // (`docs/spec/rx.md` §7).
        if program::whole_calls(t.family) {
            if t.cycle.windows(2).any(|w| w[0] > w[1]) {
                return Err(format!(
                    "family {}'s entries are not in call order",
                    t.family
                ));
            }
            let per = (t.height / program::delegation_rows(t.family)) as u64;
            if let Some(call) = t.calls().find(|call| *call > per) {
                return Err(format!(
                    "family {} holds a call of {call} entries, above the {per} a shard holds",
                    t.family
                ));
            }
        }
        if program::reads_ram(t.family) {
            invocations.extend((0..n).map(|r| (t.cycle[r], t, r)));
        }
    }
    invocations.sort_by_key(|(cycle, ..)| *cycle);
    consistent(traces, profile)?;

    let mut rows: Vec<Row> = traces
        .families
        .iter()
        .flat_map(|t| (0..t.len()).map(move |i| t.row(i)))
        .collect();
    rows.sort_by_key(|row| row.cycle);
    if rows
        .iter()
        .enumerate()
        .any(|(i, row)| row.cycle != i as u64 + 1)
    {
        return Err("the rows' cycles are not 1 to their count, each once".into());
    }

    for e in events {
        if !e.space.holds(e.addr) {
            return Err(format!(
                "an event names {:?} address {:#x}",
                e.space, e.addr
            ));
        }
        if e.ts >= 1 << memory::TS_BITS || e.read_ts >= e.ts {
            return Err(format!(
                "an event at ts {} reading ts {} is off the clock or reads no earlier \
                 than it writes",
                e.ts, e.read_ts
            ));
        }
    }

    let mut next = 0usize;
    let mut pending = invocations.iter().peekable();
    for row in &rows {
        let base = memory::TS_STEP * row.cycle;
        let pc = MemoryEvent {
            space: AddressSpace::Pc,
            addr: 0,
            ts: base,
            read_ts: base - memory::TS_STEP,
            read_value: row.pc as u64,
            write_value: row.next_pc as u64,
        };
        let queries = ROLES.iter().filter_map(|role| {
            row.query(*role).map(|q| MemoryEvent {
                space: role.space(),
                addr: q.addr,
                ts: base + role.delta(),
                read_ts: q.read_ts,
                read_value: q.read_value,
                write_value: q.write_value,
            })
        });
        // An invocation's frame events follow the pc query and precede the
        // row's roles: they are at slot `delegation::FRAME_DELTA`, which is 0.
        // A decode call's entry ends in source slots past the words it read,
        // a JOIN's, which reads no block, in its block's slots, and an
        // `RX_IO` entry holds a slot for each word it does not access, each
        // `Query::ABSENT` and no access: address 0 is in no region, so no
        // word the call touched is one (`Per::Decode`, `Per::Op`,
        // `Per::RxIo`).
        let mut frame: Vec<MemoryEvent> = Vec::new();
        while let Some((_, t, r)) = pending.next_if(|(cycle, ..)| *cycle == row.cycle) {
            let sparse = matches!(
                program::delegation_per(t.family),
                Per::Decode | Per::Op | Per::RxIo
            );
            for q in &t.words {
                let query = Query {
                    addr: q.addr[*r],
                    read_ts: q.read_ts[*r],
                    read_value: q.read_value[*r],
                    write_value: q.write_value[*r],
                };
                if sparse && query.addr == 0 {
                    if query != Query::ABSENT {
                        return Err(format!(
                            "family {}'s entry at cycle {} holds a query at address 0",
                            t.family, row.cycle
                        ));
                    }
                    continue;
                }
                frame.push(MemoryEvent {
                    space: AddressSpace::Ram,
                    addr: query.addr,
                    ts: base + constants::delegation::FRAME_DELTA,
                    read_ts: query.read_ts,
                    read_value: query.read_value,
                    write_value: query.write_value,
                });
            }
        }
        for want in std::iter::once(pc).chain(frame).chain(queries) {
            if events.get(next) != Some(&want) {
                return Err(format!(
                    "the log disagrees with the row of cycle {} at event {next}",
                    row.cycle
                ));
            }
            next += 1;
        }
    }
    if pending.next().is_some() {
        return Err("a delegation invocation claims a cycle no row has".into());
    }
    if next != events.len() {
        return Err(format!(
            "the log has {} events no row accounts for",
            events.len() - next
        ));
    }
    Ok(())
}

/// The profile counts exactly the buffers' families, in order, row for row,
/// and keeps exactly their whole-call families' calls.
fn consistent(traces: &FamilyTraces, profile: &CycleProfile) -> Result<(), String> {
    let counts = traces.row_counts();
    let agree = counts.len() == profile.counts.len()
        && counts
            .iter()
            .zip(&profile.counts)
            .all(|((f, n), (pf, pn))| f == pf && n == pn);
    if !agree {
        return Err(format!(
            "the cycle profile {:?} does not count the family buffers",
            profile.counts
        ));
    }
    if traces.whole_calls() != profile.whole_calls {
        return Err("the cycle profile's whole calls are not the buffers' calls".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::family::{FamilyTrace, Query, Row};
    use constants::address_space;

    /// A one-cycle archive, built through the constructor.
    fn tiny() -> TraceArchive {
        let mut log = MemoryEventLog::new();
        log.record(AddressSpace::Pc, 0, 4, 0x1_0000, 0x1_0004);
        let mut trace = FamilyTrace::new(0, 1 << 16);
        trace.push(&Row {
            cycle: 1,
            pc: 0x1_0000,
            next_pc: 0x1_0004,
            present: 0,
            queries: [Query::ABSENT; 8],
        });
        TraceArchive::from_execution(
            FamilyTraces {
                families: vec![trace],
                delegations: Vec::new(),
            },
            log,
            CycleProfile {
                counts: vec![(0, 1)],
                whole_calls: Vec::new(),
            },
            IoStreams {
                input: vec![1, 2],
                output: vec![3],
            },
            vec![4, 5, 6],
        )
    }

    /// An event as `(space tag, addr, ts, read_ts, read_value, write_value)`.
    type Event = (u8, u32, u64, u64, u64, u64);

    /// `check_parts` over `tiny`'s parts after `edit`, its events replaced by
    /// `events` when given: the parts as they are, so the rule is the only
    /// thing judging them.
    fn check(edit: fn(&mut TraceArchive), events: Option<Vec<Event>>) -> Result<(), String> {
        let mut a = tiny();
        edit(&mut a);
        let events: Vec<MemoryEvent> = match events {
            Some(events) => events
                .into_iter()
                .map(
                    |(tag, addr, ts, read_ts, read_value, write_value)| MemoryEvent {
                        space: AddressSpace::from_tag(tag).expect("a claimed tag"),
                        addr,
                        ts,
                        read_ts,
                        read_value,
                        write_value,
                    },
                )
                .collect(),
            None => a.log.events().to_vec(),
        };
        check_parts(&a.traces, &events, &a.profile)
    }

    /// Every refusal of the parts, each an `Err` naming what it refused —
    /// never a panic, though some of these, let through, would reach an
    /// assertion — beside the untouched parts as the control.
    #[test]
    fn every_disagreement_in_the_parts_is_refused() {
        assert_eq!(check(|_| {}, None), Ok(()));
        let pc = (address_space::PC, 0, 4, 0, 0x1_0000, 0x1_0004);
        let cases: [(&str, Result<(), String>); 15] = [
            // The profile renames the family too, so only the id is wrong.
            (
                "family 42 is not in constants::family",
                check(
                    |a| {
                        a.traces.families[0].family = 42;
                        a.profile.counts[0].0 = 42;
                    },
                    None,
                ),
            ),
            (
                "INIT_TEARDOWN claims no pc",
                check(
                    |a| {
                        a.traces.families[0].family = constants::family::INIT_TEARDOWN;
                        a.profile.counts[0].0 = constants::family::INIT_TEARDOWN;
                    },
                    None,
                ),
            ),
            (
                "ZERO_WINDOWS claims no pc",
                check(
                    |a| {
                        a.traces.families[0].family = constants::family::ZERO_WINDOWS;
                        a.profile.counts[0].0 = constants::family::ZERO_WINDOWS;
                    },
                    None,
                ),
            ),
            (
                "differ in length",
                check(|a| a.traces.families[0].pc.push(0), None),
            ),
            // Bits 5 to 7 name nothing: five roles leave three spare bits,
            // and these two, the lowest and the highest, are what prove the
            // refusal fires.
            (
                "names a role that does not exist",
                check(|a| a.traces.families[0].present[0] = 0x20, None),
            ),
            (
                "names a role that does not exist",
                check(|a| a.traces.families[0].present[0] = 0x80, None),
            ),
            (
                "does not name",
                check(|a| a.traces.families[0].queries[4].write_value[0] = 1, None),
            ),
            (
                "not on the menu",
                check(|a| a.traces.families[0].height = 3, None),
            ),
            (
                "ascending",
                check(
                    |a| {
                        a.traces.families.push(FamilyTrace::new(0, 1 << 16));
                        a.profile.counts.push((0, 0));
                    },
                    None,
                ),
            ),
            ("does not count", check(|a| a.profile.counts[0].1 = 2, None)),
            (
                "cycles are not 1",
                check(|a| a.traces.families[0].cycle[0] = 2, None),
            ),
            (
                "names Reg address 0x28",
                check(|_| {}, Some(vec![pc, (address_space::REG, 40, 5, 0, 0, 0)])),
            ),
            (
                "reads no earlier",
                check(
                    |_| {},
                    Some(vec![(address_space::PC, 0, 4, 4, 0x1_0000, 0x1_0004)]),
                ),
            ),
            (
                "disagrees with the row",
                check(
                    |_| {},
                    Some(vec![(address_space::PC, 0, 4, 0, 0x1_0000, 0x1_0008)]),
                ),
            ),
            (
                "no row accounts for",
                check(|_| {}, Some(vec![pc, (address_space::REG, 1, 5, 0, 0, 0)])),
            ),
        ];
        for (want, checked) in cases {
            let e = checked.unwrap_err();
            assert!(e.contains(want), "expected '{want}': {e}");
        }
    }

    /// The constructor applies the rule.
    #[test]
    #[should_panic(expected = "disagrees with the row")]
    fn parts_that_disagree_are_refused_at_construction() {
        let a = tiny();
        TraceArchive::from_execution(a.traces, MemoryEventLog::new(), a.profile, a.io, a.advice);
    }

    /// `tiny` with an `RX_ARITH` buffer at `2^16` whose entries ride
    /// `cycles`, counted by the profile, which keeps the buffer's calls.
    fn with_arith(a: &mut TraceArchive, cycles: &[u64]) {
        let mut t = DelegationTrace::new(family::RX_ARITH, 1 << 16, 0);
        let carry = vec![0; program::delegation_carry(family::RX_ARITH)];
        for &cycle in cycles {
            t.push(cycle, 0, &[], &carry);
        }
        a.traces.delegations.push(t);
        a.profile
            .counts
            .push((family::RX_ARITH, cycles.len() as u64));
        a.profile.whole_calls = a.traces.whole_calls();
    }

    /// A whole-call buffer is held to its calls: one whose calls are out of
    /// cycle order, or which holds a call above a shard, is refused
    /// (`docs/spec/rx.md` §7).
    #[test]
    fn a_whole_call_buffer_is_held_to_its_calls() {
        assert_eq!(
            check(|a| with_arith(a, &[1, 1, 1]), None),
            Ok(()),
            "one call of three entries"
        );
        let e = check(|a| with_arith(a, &[2, 1]), None).unwrap_err();
        assert!(e.contains("not in call order"), "{e}");
        let e = check(|a| with_arith(a, &vec![1; (1 << 16) + 1]), None).unwrap_err();
        assert!(
            e.contains("a call of 65537 entries, above the 65536 a shard holds"),
            "{e}"
        );
    }

    /// The constructor holds the profile's calls to the buffer's: a profile
    /// splitting one call in two is another execution's.
    #[test]
    #[should_panic(expected = "whole calls are not the buffers' calls")]
    fn a_profile_whose_calls_are_not_the_buffers_is_refused_at_construction() {
        let mut a = tiny();
        with_arith(&mut a, &[1, 1, 1]);
        a.profile.whole_calls = vec![(family::RX_ARITH, vec![2, 1])];
        TraceArchive::from_execution(a.traces, a.log, a.profile, a.io, a.advice);
    }
}
