//! The checks that a value is below `p`, the base field's modulus
//! `2^64 − 59`, counted in an op list before and after the wrap step's
//! pruning pass (`Ops::whole`, which `Ops::finish` runs), for the suites
//! that build one.
//!
//! A check below `p` is `RANGE(s, 64)` of `s = ADD(x, k)`, `k` the constant
//! `2^64 − p`: `x + 2^64 − p < 2^64` holds exactly where `x < p`, `x` below
//! `2^64`. The op-list builder makes one wherever a value must be canonical
//! (`Ops::canonical`), and for each field word of the wrap step's record
//! (`Ops::record`).
//!
//! A reduction (`Ops::red`) writes a wide value `a` as `q·p + r`: the
//! quotient `q` a hint held below its bound, the remainder `r` held below
//! `2^64`. The builder ties those two checks to `q`, and the check that `r`
//! is below `p` too where `r` must be canonical. The pass keeps every check
//! no tie names, and a tied check only where a kept op reads its quotient:
//! a value no kept op reads needs no check. The ties are a private map of
//! `Ops`, its `tags`; `Ops` derives `Debug`, whose printout carries the
//! map, so [`ties`] reads them from it, exactly as the pass sees them. It
//! streams the printout and keeps that field alone: the full-size list's
//! printout is several GB (est.).

#![allow(dead_code)]

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

use field::{Fr, A64_C5 as P};
use recursion::ops::{Op, Ops};

/// A check as the builder files it (`Op::key`): its code, 8 a `RANGE` and
/// 9 an `EQUAL`, then its operands.
pub type Key = [u32; 4];

/// The pass's ties: each check the builder made a reduction's own, by its
/// key, and the wire of that reduction's quotient.
pub type Ties = HashMap<Key, u32>;

fn key(op: &Op) -> Option<Key> {
    match *op {
        Op::Range(a, bits) => Some([8, a, bits, 0]),
        Op::Equal(a, b) => Some([9, a, b, 0]),
        _ => None,
    }
}

/// The wires `op` reads.
fn reads(op: &Op) -> Vec<u32> {
    match op {
        Op::Const(_) | Op::Input(_) | Op::Record(_) => Vec::new(),
        Op::Inv(a) | Op::Range(a, _) | Op::Halves(a) => vec![*a],
        Op::Add(a, b) | Op::Sub(a, b) | Op::Mul(a, b) | Op::Div(a, b) | Op::Equal(a, b) => {
            vec![*a, *b]
        }
        Op::Perm(a, b, c) => vec![*a, *b, *c],
        Op::Lin(terms) => terms.iter().map(|t| t.0).collect(),
    }
}

/// `op` reading `to[w]` in place of each wire `w` it reads.
fn renumber(op: &Op, to: &[u32]) -> Op {
    let m = |w: &u32| to[*w as usize];
    match op {
        Op::Const(_) | Op::Input(_) | Op::Record(_) => op.clone(),
        Op::Add(a, b) => Op::Add(m(a), m(b)),
        Op::Sub(a, b) => Op::Sub(m(a), m(b)),
        Op::Mul(a, b) => Op::Mul(m(a), m(b)),
        Op::Div(a, b) => Op::Div(m(a), m(b)),
        Op::Inv(a) => Op::Inv(m(a)),
        Op::Range(a, bits) => Op::Range(m(a), *bits),
        Op::Equal(a, b) => Op::Equal(m(a), m(b)),
        Op::Perm(a, b, c) => Op::Perm(m(a), m(b), m(c)),
        Op::Halves(a) => Op::Halves(m(a)),
        Op::Lin(terms) => Op::Lin(terms.iter().map(|(w, k)| (m(w), *k)).collect()),
    }
}

// -- the ties, from the printout ----------------------------------------------------

/// Where the ties start in `Ops`' printout: `tags: {`, then each tie as
/// `[code, a, b, c]: q`, then `}`.
const FIELD: &[u8] = b"tags: {";

/// A `fmt::Write` that passes over the printout but the ties, which it
/// keeps, and ends the printout once it has them.
#[derive(Default)]
struct Reader {
    matched: usize,
    field: Option<String>,
    done: bool,
}

impl fmt::Write for Reader {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.done {
            return Err(fmt::Error);
        }
        if let Some(field) = &mut self.field {
            return match s.find('}') {
                Some(end) => {
                    field.push_str(&s[..end]);
                    self.done = true;
                    Err(fmt::Error)
                }
                None => {
                    field.push_str(s);
                    Ok(())
                }
            };
        }
        for (i, &b) in s.as_bytes().iter().enumerate() {
            self.matched = match b == FIELD[self.matched] {
                true => self.matched + 1,
                false => usize::from(b == FIELD[0]),
            };
            if self.matched == FIELD.len() {
                self.field = Some(String::new());
                return self.write_str(&s[i + 1..]);
            }
        }
        Ok(())
    }
}

/// The ties the builder recorded in `o`, read from its `Debug` printout.
pub fn ties(o: &Ops) -> Ties {
    let mut r = Reader::default();
    // The reader ends the printout with an error once it has the ties.
    let _ = fmt::write(&mut r, format_args!("{o:?}"));
    let field = r.field.filter(|_| r.done);
    let field = field.expect("`Ops`' printout carries its ties, `tags: {…}`");
    let n: Vec<u32> = (field.split(|c: char| !c.is_ascii_digit()))
        .filter(|t| !t.is_empty())
        .map(|t| t.parse().expect("a code or a wire"))
        .collect();
    assert_eq!(n.len() % 5, 0, "each tie a key of four and a quotient");
    (n.chunks(5))
        .map(|e| ([e[0], e[1], e[2], e[3]], e[4]))
        .collect()
}

// -- a list's range checks, by kind -------------------------------------------------

/// A range check's kind: what the value it holds is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    /// `x + 2^64 − p < 2^64`: `x` below `p`.
    BelowP,
    /// A quotient by `p`, a hint: a reduction's, a zero check's or a
    /// base-`p` digit's.
    Quotient,
    /// A remainder `a − q·p`, `q` a quotient by `p`: a reduction's or a
    /// base-`p` digit's.
    Remainder,
    /// A lane of the proof's data.
    Data,
    /// A lane of the wrap step's record.
    Record,
    /// An inverse, a hint.
    Inverse,
    /// Any other value, by the op that makes it.
    Other(&'static str),
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Kind::BelowP => write!(f, "below p"),
            Kind::Quotient => write!(f, "a quotient by p"),
            Kind::Remainder => write!(f, "a remainder mod p"),
            Kind::Data => write!(f, "a data lane"),
            Kind::Record => write!(f, "a record lane"),
            Kind::Inverse => write!(f, "an inverse"),
            Kind::Other(op) => write!(f, "another {op}'s value"),
        }
    }
}

fn name(op: &Op) -> &'static str {
    match op {
        Op::Const(_) => "CONST",
        Op::Input(_) => "INPUT",
        Op::Record(_) => "RECORD",
        Op::Add(..) => "ADD",
        Op::Sub(..) => "SUB",
        Op::Mul(..) => "MUL",
        Op::Div(..) => "DIV",
        Op::Inv(_) => "INV",
        Op::Range(..) => "RANGE",
        Op::Equal(..) => "EQUAL",
        Op::Perm(..) => "PERM",
        Op::Halves(_) => "HALVES",
        Op::Lin(_) => "LIN",
    }
}

fn fr(x: u64) -> Fr {
    Fr::from_canonical([x, 0, 0, 0]).expect("below r")
}

/// A list and the op that defines each of its wires.
struct View<'a> {
    list: &'a [Op],
    def: Vec<u32>,
    /// The wires of the constants `p` and `2^64 − p`, each made once.
    p: Option<u32>,
    gap: Option<u32>,
}

impl<'a> View<'a> {
    fn new(list: &'a [Op]) -> View<'a> {
        let (pk, gk) = (fr(P), fr(P.wrapping_neg()));
        let (mut def, mut p, mut gap) = (Vec::new(), None, None);
        for (i, op) in list.iter().enumerate() {
            match op {
                Op::Const(k) if *k == pk => p = Some(def.len() as u32),
                Op::Const(k) if *k == gk => gap = Some(def.len() as u32),
                _ => {}
            }
            def.extend(std::iter::repeat_n(i as u32, op.outs() as usize));
        }
        View { list, def, p, gap }
    }

    fn op(&self, w: u32) -> &Op {
        &self.list[self.def[w as usize] as usize]
    }

    /// The value `op` holds below `p`, where it is a check below `p`.
    fn below_p(&self, op: &Op) -> Option<u32> {
        let Op::Range(s, 64) = *op else { return None };
        match *self.op(s) {
            Op::Add(x, k) | Op::Add(k, x) if Some(k) == self.gap => Some(x),
            _ => None,
        }
    }

    /// The kind of the value `x`.
    fn kind(&self, x: u32) -> Kind {
        let by_p = |w: u32| Some(w) == self.p;
        let quotient = |w: u32| matches!(*self.op(w), Op::Div(_, d) if by_p(d));
        match *self.op(x) {
            Op::Div(_, d) if by_p(d) => Kind::Quotient,
            Op::Sub(_, m) => match *self.op(m) {
                Op::Mul(q, d) | Op::Mul(d, q) if by_p(d) && quotient(q) => Kind::Remainder,
                _ => Kind::Other("SUB"),
            },
            Op::Input(_) => Kind::Data,
            Op::Record(_) => Kind::Record,
            Op::Inv(_) => Kind::Inverse,
            ref op => Kind::Other(name(op)),
        }
    }

    /// A range check's kind: below `p`, or the kind of the value it holds.
    fn check(&self, op: &Op) -> Option<Kind> {
        let Op::Range(x, _) = *op else { return None };
        Some(match self.below_p(op) {
            Some(_) => Kind::BelowP,
            None => self.kind(x),
        })
    }

    /// Which ops the pass keeps by its rule (`Ops::whole`): the constant 0,
    /// op 0; every lane; every check no tie names; and a tied check once a
    /// kept op reads its quotient; each with every op it reads.
    fn kept(&self, ties: &Ties) -> Vec<bool> {
        let (mut todo, mut waiting) = (vec![0usize], HashMap::<u32, Vec<usize>>::new());
        for (i, op) in self.list.iter().enumerate() {
            match (op, key(op).and_then(|k| ties.get(&k))) {
                (Op::Range(..) | Op::Equal(..), Some(&q)) => waiting.entry(q).or_default().push(i),
                (Op::Range(..) | Op::Equal(..) | Op::Input(_) | Op::Record(_), _) => todo.push(i),
                _ => {}
            }
        }
        let mut kept = vec![false; self.list.len()];
        let mut read = vec![false; self.def.len()];
        while let Some(i) = todo.pop() {
            if std::mem::replace(&mut kept[i], true) {
                continue;
            }
            for w in reads(&self.list[i]) {
                if !std::mem::replace(&mut read[w as usize], true) {
                    todo.push(self.def[w as usize] as usize);
                    todo.extend(waiting.remove(&w).unwrap_or_default());
                }
            }
        }
        kept
    }
}

/// Whether `after` is `before`'s ops where `kept`, in order, each wire
/// numbered anew from 0 as the pass numbers it; or the first that is not.
fn renumbered(before: &[Op], kept: &[bool], after: &[Op]) -> Result<(), String> {
    let wires: usize = before.iter().map(|op| op.outs() as usize).sum();
    let mut to = vec![u32::MAX; wires];
    let (mut old, mut new, mut j) = (0u32, 0u32, 0usize);
    for (i, op) in before.iter().enumerate() {
        let outs = op.outs();
        if kept[i] {
            let op = renumber(op, &to);
            if after.get(j) != Some(&op) {
                let theirs = after.get(j);
                return Err(format!("op {i}, kept as {op:?}, is the pass's {theirs:?}"));
            }
            for k in 0..outs {
                to[(old + k) as usize] = new + k;
            }
            new += outs;
            j += 1;
        }
        old += outs;
    }
    match j == after.len() {
        true => Ok(()),
        false => Err(format!("the pass keeps {} ops, its rule {j}", after.len())),
    }
}

// -- the counts ---------------------------------------------------------------------

/// The counts, each before the pass and after it.
#[derive(Clone, Debug)]
pub struct Canon {
    pub ops: [usize; 2],
    pub ranges: [usize; 2],
    /// Range checks by their width in bits.
    pub widths: BTreeMap<u32, [usize; 2]>,
    /// Range checks by kind: before and after, then the tied ones of them
    /// before and after.
    pub kinds: BTreeMap<Kind, [usize; 4]>,
    /// The checks below `p`, and of them the ones tied to a reduction.
    pub below_p: [usize; 2],
    pub tied_below_p: [usize; 2],
    /// The checks below `p` by the kind of the value they hold.
    pub below_p_of: BTreeMap<Kind, [usize; 2]>,
    /// A looser rule for a check below `p`: any `RANGE(x, 64)` of an `ADD`.
    pub looser: [usize; 2],
    /// Every tied check, range or equality.
    pub tied: [usize; 2],
    /// Ties the printout names that are no check of the list, and quotients
    /// it names that are no quotient by `p`: none, where it is read right.
    pub strays: [usize; 2],
    /// Checks the pass drops that no tie names: none, by its rule.
    pub untied_dropped: usize,
    /// Checks below `p` the pass drops whose value a kept op reads.
    pub read_dropped: usize,
    /// Whether the pass keeps what its rule keeps, op for op, over the ties
    /// read: the tied counts after it are its rule's.
    pub rule: Result<(), String>,
}

impl Canon {
    /// The counts of `o`'s list through the pass, and the list the pass
    /// leaves: its ties read, its list as recorded, then [`Ops::finish`].
    pub fn of(mut o: Ops) -> (Canon, Vec<Op>) {
        o.whole();
        let ties = ties(&o);
        let before = o.recorded().to_vec();
        let after = o.finish();
        (Canon::count(&before, &ties, &after), after)
    }

    /// The counts of the list `before` and the list `after` the pass left of
    /// it, over the pass's `ties`. Those after it are counted on `after`
    /// itself, but the tied ones, which are its rule's on `before`.
    pub fn count(before: &[Op], ties: &Ties, after: &[Op]) -> Canon {
        let (vb, va) = (View::new(before), View::new(after));
        let kept = vb.kept(ties);
        let mut read = vec![false; vb.def.len()];
        for op in before.iter().zip(&kept).filter(|k| *k.1).map(|k| k.0) {
            reads(op).into_iter().for_each(|w| read[w as usize] = true);
        }
        let mut c = Canon {
            ops: [before.len(), after.len()],
            ranges: [0; 2],
            widths: BTreeMap::new(),
            kinds: BTreeMap::new(),
            below_p: [0; 2],
            tied_below_p: [0; 2],
            below_p_of: BTreeMap::new(),
            looser: [0; 2],
            tied: [0; 2],
            strays: [0; 2],
            untied_dropped: 0,
            read_dropped: 0,
            rule: renumbered(before, &kept, after),
        };
        let checks: HashSet<Key> = before.iter().filter_map(key).collect();
        c.strays[0] = ties.keys().filter(|k| !checks.contains(*k)).count();
        for (i, op) in before.iter().enumerate() {
            let tie = key(op).and_then(|k| ties.get(&k));
            match tie {
                Some(&q) => {
                    c.tied[0] += 1;
                    c.tied[1] += usize::from(kept[i]);
                    c.strays[1] += usize::from(vb.kind(q) != Kind::Quotient);
                }
                None => c.untied_dropped += usize::from(key(op).is_some() && !kept[i]),
            }
            let Some(kind) = vb.check(op) else { continue };
            let n = c.kinds.entry(kind).or_default();
            n[0] += 1;
            if tie.is_some() {
                n[2] += 1;
                n[3] += usize::from(kept[i]);
            }
            if let Some(x) = vb.below_p(op) {
                c.below_p[0] += 1;
                c.below_p_of.entry(vb.kind(x)).or_default()[0] += 1;
                if tie.is_some() {
                    c.tied_below_p[0] += 1;
                    c.tied_below_p[1] += usize::from(kept[i]);
                }
                c.read_dropped += usize::from(!kept[i] && read[x as usize]);
            }
        }
        for op in after {
            let Some(kind) = va.check(op) else { continue };
            c.kinds.entry(kind).or_default()[1] += 1;
            if let Some(x) = va.below_p(op) {
                c.below_p[1] += 1;
                c.below_p_of.entry(va.kind(x)).or_default()[1] += 1;
            }
        }
        for (side, v) in [&vb, &va].into_iter().enumerate() {
            for op in v.list {
                let Op::Range(x, bits) = *op else { continue };
                c.ranges[side] += 1;
                c.widths.entry(bits).or_default()[side] += 1;
                c.looser[side] += usize::from(bits == 64 && matches!(v.op(x), Op::Add(..)));
            }
        }
        c
    }

    /// The range checks the pass drops, by kind, and the tied ones of each.
    pub fn dropped(&self) -> Vec<(Kind, usize, usize)> {
        (self.kinds.iter())
            .filter(|(_, n)| n[0] != n[1])
            .map(|(&k, n)| (k, n[0].saturating_sub(n[1]), n[2].saturating_sub(n[3])))
            .collect()
    }

    /// What holds of any list the pass leaves: the ties read are checks of
    /// the list and name quotients; the pass keeps what its rule keeps; it
    /// drops no check no tie names, and no check below `p` whose value a
    /// kept op reads.
    pub fn hold(&self) {
        let what = "ties that are no check of the list, quotients that are no quotient";
        assert_eq!(self.strays, [0, 0], "{what}");
        assert_eq!(self.rule, Ok(()), "the pass keeps what its rule keeps");
        assert_eq!(self.untied_dropped, 0, "checks dropped that no tie names");
        let what = "checks below p dropped whose value a kept op reads";
        assert_eq!(self.read_dropped, 0, "{what}");
    }
}

impl fmt::Display for Canon {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let row = |f: &mut fmt::Formatter, what: &str, [b, a]: [usize; 2]| {
            let d = b as i64 - a as i64;
            writeln!(f, "CANON: {what:<56} {b:>10} {a:>10} {d:>8}")
        };
        let head = "the op list through the pruning pass";
        let cols = ["before", "after", "dropped"];
        writeln!(
            f,
            "CANON: {head:<56} {:>10} {:>10} {:>8}",
            cols[0], cols[1], cols[2]
        )?;
        let rule = match &self.rule {
            Ok(()) => "yes".to_string(),
            Err(e) => format!("NO, so the tied counts after it are the rule's alone: {e}"),
        };
        writeln!(
            f,
            "CANON: the pass keeps what its rule keeps, op for op: {rule}"
        )?;
        row(f, "ops", self.ops)?;
        row(f, "range checks", self.ranges)?;
        for (&bits, &n) in &self.widths {
            let s = if bits == 1 { "" } else { "s" };
            row(f, &format!("range checks of {bits} bit{s}"), n)?;
        }
        for (kind, n) in &self.kinds {
            row(f, &format!("range checks of {kind}"), [n[0], n[1]])?;
        }
        for (kind, n) in self.kinds.iter().filter(|k| k.1[2] > 0) {
            row(f, &format!("tied range checks of {kind}"), [n[2], n[3]])?;
        }
        row(f, "checks below p", self.below_p)?;
        for (kind, &n) in &self.below_p_of {
            row(f, &format!("checks below p of {kind}"), n)?;
        }
        row(f, "checks below p tied to a reduction", self.tied_below_p)?;
        row(f, "a looser rule: RANGE(x, 64) of any ADD", self.looser)?;
        row(f, "checks tied to a reduction, all", self.tied)?;
        let dropped: Vec<String> = (self.dropped().iter())
            .map(|(k, n, t)| format!("{k} {n} (tied {t})"))
            .collect();
        writeln!(
            f,
            "CANON: range checks dropped, by kind: {}",
            dropped.join(", ")
        )?;
        let [s0, s1] = self.strays;
        writeln!(
            f,
            "CANON: ties that are no check: {s0}; quotients that are none: {s1}"
        )?;
        writeln!(
            f,
            "CANON: checks dropped that no tie names: {}",
            self.untied_dropped
        )?;
        let read = self.read_dropped;
        writeln!(
            f,
            "CANON: checks below p dropped whose value a kept op reads: {read}"
        )
    }
}
