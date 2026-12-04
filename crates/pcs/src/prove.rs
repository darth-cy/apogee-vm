//! The opening prover: every fold, then the terminal, message for message
//! what `pcs_verify::verify` replays. `docs/spec/pcs.md` §7.

use core::ops::Range;

use constants::transcript_tags::{PCS_CHALLENGE, PCS_MESSAGE};
use field::{Fp, Fp2};
use pcs_verify::params::{
    Grouping, Level, Method, Schedule, Shape, Terminal as TerminalParams, D_F1, D_F2, GROUPING,
    NONCES, SETUP_LEN,
};
use pcs_verify::proof::{Fold, Merge, Profile, Proof, Stage, Tensor, Terminal};
use pcs_verify::relation::{
    norm_binding, open_width, relation, view, Layout, Opening, Patterns, Public, Seg, CHUNK,
};
use pcs_verify::ring::{digit_top, digits, eval, fp, full_digits, lift, powers, Sparse};
use pcs_verify::sample::fold_challenges;
use pcs_verify::setup::{setup_eval, weight_dense, SetupClaim};
use pcs_verify::verify::{
    batch_weights, challenges, encode, eq_at, leaves, levels, log2_ceil, node_sum, pack_claims,
    pack_lanes, successor_shape, terminal_weight, tree,
};
use poly::eq_table;
use rayon::prelude::*;
use transcript::Transcript;

use crate::commit::{
    commit, full_field_digits_into, image_digits_into, inner_images, placed_digits_into,
    spread_digits_into, Digits, Opener, Slice, Source,
};
use crate::ntt::Crt;
use crate::sumcheck::{prove as sumcheck, prove_packed, Table};

/// One shard of an opening batch as the prover holds it (`docs/spec/pcs.md`
/// §7): its nonempty column groups in layout order, each its commitment's
/// opener and its source columns, all of `2^point.len()` entries; its point;
/// and one value per column, group-major. A family's `S` opener is shared by
/// every shard of the family in a batch, each at its own point.
#[derive(Clone)]
pub struct ShardOpener<'a> {
    pub commitments: Vec<(&'a Opener, Source<'a>)>,
    pub point: &'a [Fp2],
    pub values: &'a [Fp2],
}

impl ShardOpener<'_> {
    /// The shard's shape: its point's variable count and each column group's
    /// column count, in layout order.
    pub fn shape(&self) -> Shape {
        let columns = self.commitments.iter().map(|(_, s)| match s {
            Source::Columns(cs) => cs.len(),
            Source::Digits(_) => panic!("a root group is columns"),
        });
        Shape {
            num_vars: self.point.len() as u32,
            columns: columns.collect(),
        }
    }
}

/// Open an opening batch: prove that every shard of `shards`, in order, takes
/// its values at its point, under the protocol's grouping, [`GROUPING`], in
/// the caller's live transcript `t`, which has absorbed everything that fixes
/// the batch: every shard's commitments, point and claims.
pub fn open(t: &mut Transcript, setup: &[Fp], shards: &[ShardOpener]) -> Proof {
    open_grouped(t, setup, shards, GROUPING)
}

/// [`open`] under `grouping` (`docs/spec/pcs.md` §7.1).
pub fn open_grouped(
    t: &mut Transcript,
    setup: &[Fp],
    shards: &[ShardOpener],
    grouping: Grouping,
) -> Proof {
    assert!(!shards.is_empty(), "an opening batch has a shard");
    let shapes: Vec<Shape> = shards.iter().map(ShardOpener::shape).collect();
    for (sh, shape) in shards.iter().zip(&shapes) {
        assert_eq!(
            sh.values.len(),
            shape.columns.iter().sum::<usize>(),
            "a shard has one value per column"
        );
    }
    let s = Schedule::plan(&shapes, grouping).unwrap_or_else(|r| panic!("{r}"));
    // The root's claims, one entry a group: its shard's point, and its column
    // groups' openers, sources and values.
    let root: Vec<Input> = s
        .groups
        .iter()
        .map(|g| {
            let (sh, columns) = (&shards[g.shard], &shapes[g.shard].columns);
            let from: usize = columns[..g.commitments.start].iter().sum();
            let to = from + columns[g.commitments.clone()].iter().sum::<usize>();
            Input {
                commitments: &sh.commitments[g.commitments.clone()],
                point: sh.point,
                values: &sh.values[from..to],
            }
        })
        .collect();
    let mut folds = Vec::new();
    // Every fold's setup claim, in transcript order: what the merge reads
    // (`docs/spec/pcs.md` §7.3).
    let mut claims: Vec<SetupClaim> = Vec::new();
    let (mut point, mut value) = (Vec::new(), Fp2::ZERO);
    let mut owned: Option<(Opener, Vec<i8>)> = None;
    let mut last: Option<Vec<i8>> = None;
    for h in 0..s.folds() {
        let next = match &owned {
            None => fold(t, setup, &s, h, &root),
            // After the root, the one witness the fold before committed.
            Some((o, w)) => {
                let (one, values) = ([(o, Source::Digits(w))], [value]);
                let input = Input {
                    commitments: &one,
                    point: &point,
                    values: &values,
                };
                fold(t, setup, &s, h, &[input])
            }
        };
        folds.push(next.proof);
        claims.push(next.claim);
        (point, value) = (next.point, next.value);
        match next.successor {
            Successor::Commit(o) => owned = Some((o, next.witness)),
            Successor::Terminal => last = Some(next.witness),
        }
    }
    let w = last.expect("the final fold binds the terminal state");
    // The final fold's successor is every terminal block's inner image (R6).
    let images = &folds.last().expect("a schedule has a fold").successor;
    let (mut terminal, claim) = terminal(t, setup, &s.terminal, &point, images, &w);
    claims.push(claim);
    // The merge (`docs/spec/pcs.md` §7.3): every claim, in transcript order —
    // each fold's, then the terminal's — into the one the verifier returns.
    let (merge, merged) = crate::setup::merge(t, setup, &claims);
    debug_assert!(
        claims
            .iter()
            .chain([&merged])
            .all(|c| setup_eval(setup, &c.rho) == c.s),
        "every setup claim holds, the merged one too"
    );
    terminal.merge = merge;
    Proof { folds, terminal }
}

/// A moment of an opening that [`open_moments`] weighs: the fold it falls
/// in, `None` at the terminal, what runs then, and the bytes alive at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moment {
    pub fold: Option<usize>,
    pub at: &'static str,
    pub bytes: u64,
}

/// A setup scan's or the merge's tables at their peak, in bytes
/// (`docs/spec/pcs.md` §8.1): the setup prefix copied as a base table, `ω`
/// or `W_ζ` of at most [`SETUP_LEN`] extension entries, and its first
/// binding, half of it.
const SETUP_TABLES: u64 = (8 + 16 + 8) * SETUP_LEN as u64;

/// The most [`open`] holds at once for a batch of schedule `s`, in bytes
/// (`docs/spec/pcs.md` §8.1): the largest of [`open_moments`].
pub fn open_bytes(s: &Schedule) -> u64 {
    open_moments(s).iter().map(|m| m.bytes).max().unwrap_or(0)
}

/// What [`open`] holds at each moment that can be its peak, for a batch of
/// schedule `s` (`docs/spec/pcs.md` §8.1), in the order they come, read
/// from the code: every fold's tensor reduction, response digits,
/// successor commitment, range tree, fused sumcheck and setup scan, then
/// the terminal's tensor reduction and its scan, which outlasts the merge.
/// Each is what is alive then: the fold's input, the witness the fold
/// before committed and its opener, none at the root, whose inputs are the
/// caller's; what the fold holds from its partials to its end; and the
/// step's own tables at their first binding, the largest. Left out is what
/// a fold holds at a few hundred bytes a block or a few kilobytes a group, a
/// slice or a row — its challenges, the opening slices, the quotients'
/// copies, the payloads, the patterns, the rows' `eq` table and the proof so
/// far — and a rayon task's accumulators, which the pool bounds.
pub fn open_moments(s: &Schedule) -> Vec<Moment> {
    let mut moments = Vec::new();
    // The fold's input, and its witness's class: what the tensor reduction
    // reads.
    let (mut input, mut class_in) = (0u64, 0u64);
    // What the final fold leaves the terminal: its input, its witness and the
    // terminal's inner images.
    let mut last = 0u64;
    for h in 0..s.folds() {
        let parts = s.parts(h);
        let l = parts[0].0;
        let lay = Layout::new(&parts);
        let mut at = |at: &'static str, bytes: u64| {
            moments.push(Moment {
                fold: Some(h),
                at,
                bytes,
            })
        };
        let class = lay.class() as u64;
        let len = lay.len as u64;
        let binary = (lay.len - lay.c1.start) as u64;
        // 0. A trace level's tensor reduction: `eq`, `a` and `f̄`, each half
        // the input's class of extension entries, and `a` bound.
        if l.method == Method::Trace {
            at("tensor", input + 28 * class_in);
        }
        // From step 1 to the fold's end: the partials as field elements and
        // their digits, the witness, and the response, an `i64` a
        // coefficient of every group's.
        let blocks = lay.blocks as u64;
        let d_op = l.d_op() as u64;
        let response: u64 = parts
            .iter()
            .map(|(g, _)| (g.m * g.src_digits * g.d_a) as u64)
            .sum();
        let mut held = input + blocks * d_op * (8 + l.open_digits as u64) + class + 8 * response;
        // 2. Every group's response digits at once, a byte each.
        at("response digits", held + lay.z.len as u64);
        // 5. The successor's commitment, its views beside the opener it
        // forms; at the final fold the terminal's inner images.
        let successor = match s.next(h) {
            Some(n) => {
                let opener = crate::commit::opener_bytes(n, class);
                at("successor", held + crate::commit::views_bytes(n) + opener);
                opener
            }
            None => {
                let tl = terminal_level(&s.terminal, lay.class());
                let images = 8 * (tl.blocks * tl.n_a * tl.d_a) as u64;
                at("successor", held + crate::commit::views_bytes(&tl) + images);
                images
            }
        };
        held += successor;
        // 6. The Euclidean route's response, copied flat; the range tree.
        let euclid = match l.s_max {
            Some(_) => response,
            None => 0,
        };
        held += 8 * euclid;
        at("range", held + range_bytes(l, class, euclid));
        // 7. The fused sumcheck: the witness's table over the layout, `i16`;
        // the dense weights over it and the binary weights over their run,
        // extension entries; the dense weights' first binding beside them.
        at("fused", held + 26 * len + 16 * binary);
        // 8. The setup scan.
        at("scan", held + SETUP_TABLES);
        last = input + class + successor;
        (input, class_in) = (class + successor, class);
    }
    // The terminal's tensor reduction over the final fold's witness; then its
    // partials, an `F_p` row a block, its response as `i64`s and as field
    // elements, and its scan, the merge's tables no larger.
    let t = &s.terminal;
    let tl = terminal_level(t, class_in as usize);
    let partials = 8 * (tl.blocks * t.d_a) as u64;
    let response = 16 * (t.m * t.d_a) as u64;
    moments.push(Moment {
        fold: None,
        at: "terminal tensor",
        bytes: last + 28 * class_in,
    });
    moments.push(Moment {
        fold: None,
        at: "terminal scan",
        bytes: last + partials + response + SETUP_TABLES,
    });
    moments
}

/// A batch's root fold at its most over every legal batch
/// (`docs/spec/orchestration.md` §7.1, "The layout bound"): what
/// [`open_bytes_bound`] reads of the root instead of one batch's layout.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RootBound {
    /// The root's blocks.
    pub blocks: u64,
    /// Its layout's length.
    pub len: u64,
    /// Its response digits' region, `lay.z.len`.
    pub z: u64,
    /// Its groups' response coefficients, `Σ m·src_digits·d_a`.
    pub response: u64,
    /// `d_op·(8 + open_digits)`, the most over the root levels.
    pub per_block: u64,
    /// Whether a root level takes the Euclidean route.
    pub euclid: bool,
    /// The root levels' digit bases, `log_b`.
    pub log_b: Vec<u32>,
}

/// The most [`open`] holds at once for any batch whose root fold is within
/// `root` and whose root successor's class is `2^mu`, in bytes: [`open_moments`]'
/// moments with the root's quantities at their bounds and every later fold and
/// the terminal exact, since they are the root class's alone
/// (`pcs_verify::params::tail_of`). `None` where no schedule plans the class.
/// Each moment is a sum of terms monotone in the root's quantities, so the
/// largest is at least [`open_bytes`] of every batch within the bound.
pub fn open_bytes_bound(root: &RootBound, mu: u32) -> Option<u64> {
    let class = 1usize << mu;
    let (levels, terminal) = pcs_verify::params::tail_of(class)?;
    let s = Schedule {
        shapes: Vec::new(),
        grouping: GROUPING,
        groups: Vec::new(),
        levels,
        terminal,
    };
    let mut peak = 0u64;
    let mut at = |bytes: u64| peak = peak.max(bytes);
    // The root: its inputs are the caller's.
    let root_class = class as u64;
    let len = root.len.min(root_class);
    let mut held = root.blocks * root.per_block + root_class + 8 * root.response;
    at(held + root.z);
    let successor = match s.next(0) {
        Some(n) => {
            let opener = crate::commit::opener_bytes(n, root_class);
            at(held + crate::commit::views_bytes(n) + opener);
            opener
        }
        None => {
            let tl = terminal_level(&s.terminal, class);
            let images = 8 * (tl.blocks * tl.n_a * tl.d_a) as u64;
            at(held + crate::commit::views_bytes(&tl) + images);
            images
        }
    };
    held += successor;
    let euclid = if root.euclid { root.response } else { 0 };
    held += 8 * euclid;
    for &log_b in &root.log_b {
        at(held + range_bytes_at(log_b, root_class, euclid));
    }
    // The binary run is within the layout.
    at(held + 26 * len + 16 * len);
    at(held + SETUP_TABLES);
    let mut last = root_class + successor;
    let (mut input, mut class_in) = (root_class + successor, root_class);
    // Every later fold, exactly as `open_moments` weighs it.
    for h in 1..s.folds() {
        let parts = s.parts(h);
        let l = parts[0].0;
        let lay = Layout::new(&parts);
        let class = lay.class() as u64;
        let len = lay.len as u64;
        let binary = (lay.len - lay.c1.start) as u64;
        if l.method == Method::Trace {
            at(input + 28 * class_in);
        }
        let blocks = lay.blocks as u64;
        let d_op = l.d_op() as u64;
        let response: u64 = parts
            .iter()
            .map(|(g, _)| (g.m * g.src_digits * g.d_a) as u64)
            .sum();
        let mut held = input + blocks * d_op * (8 + l.open_digits as u64) + class + 8 * response;
        at(held + lay.z.len as u64);
        let successor = match s.next(h) {
            Some(n) => {
                let opener = crate::commit::opener_bytes(n, class);
                at(held + crate::commit::views_bytes(n) + opener);
                opener
            }
            None => {
                let tl = terminal_level(&s.terminal, lay.class());
                let images = 8 * (tl.blocks * tl.n_a * tl.d_a) as u64;
                at(held + crate::commit::views_bytes(&tl) + images);
                images
            }
        };
        held += successor;
        let euclid = match l.s_max {
            Some(_) => response,
            None => 0,
        };
        held += 8 * euclid;
        at(held + range_bytes(l, class, euclid));
        at(held + 26 * len + 16 * binary);
        at(held + SETUP_TABLES);
        last = input + class + successor;
        (input, class_in) = (class + successor, class);
    }
    let t = &s.terminal;
    let tl = terminal_level(t, class_in as usize);
    let partials = 8 * (tl.blocks * t.d_a) as u64;
    let response = 16 * (t.m * t.d_a) as u64;
    at(last + 28 * class_in);
    at(last + partials + response + SETUP_TABLES);
    Some(peak)
}

/// The range tree's own tables at their peak over a witness of class
/// `class` under `l` (`docs/spec/pcs.md` §8.1), `euclid` the Euclidean
/// route's response coefficients, 0 without it: a one-stage tree's packed
/// letters, a `u16` an octet, the table built after round 3, an entry a pair
/// of octets, and its first binding; or, stage by stage, a stage's children's
/// tables over the class, each an extension entry an entry, and the first
/// one's binding, and at the leaves `s` as `i16` and the response's table,
/// each bound, the response's first.
fn range_bytes(l: &Level, class: u64, euclid: u64) -> u64 {
    range_bytes_at(l.log_b, class, euclid)
}

/// [`range_bytes`] at a digit base `2^log_b`, the one field of its level it
/// reads.
fn range_bytes_at(log_b: u32, class: u64, euclid: u64) -> u64 {
    let fans = tree(log_b);
    if fans.len() == 1 && euclid == 0 {
        return class / 4 + class + class / 2;
    }
    let counts = levels(log_b);
    (0..fans.len())
        .map(|i| match i + 1 == fans.len() {
            true => (2 * class + 24 * euclid).max(10 * class + 8 * euclid),
            false => 16 * counts[i + 1] as u64 * class + 8 * class,
        })
        .max()
        .unwrap_or(0)
}

/// One group's claims entering a fold, as the prover holds them: its
/// commitments' openers and sources in order, its point and its values — at
/// the root one of the batch's groups, after it the one witness.
struct Input<'a> {
    commitments: &'a [(&'a Opener, Source<'a>)],
    point: &'a [Fp2],
    values: &'a [Fp2],
}

/// One commitment a fold opens: its group, its opener and source, and its
/// blocks in the fold's numbering.
struct Opened<'a> {
    group: usize,
    opener: &'a Opener,
    source: Source<'a>,
    blocks: Range<usize>,
}

enum Successor {
    Commit(Opener),
    /// The terminal's inner images, the final fold's successor message.
    Terminal,
}

struct Next {
    proof: Fold,
    point: Vec<Fp2>,
    value: Fp2,
    /// The fold's setup claim, which its scan leaves.
    claim: SetupClaim,
    witness: Vec<i8>,
    successor: Successor,
}

/// `acc += ι(c)·x` over integers in `Z[X]/(X^d + 1)`. Each term is a rotation
/// by `pos·stride`, cut at the wrap into two runs: the entries that stay land
/// `shift` higher, the ones that wrap land `d` lower, negated.
fn sparse_ints(c: &Sparse, stride: usize, x: &[i64], acc: &mut [i64]) {
    let d = x.len();
    for (&p, &v) in c.pos.iter().zip(&c.coef) {
        let shift = p as usize * stride;
        let (stay, wrap) = x.split_at(d - shift);
        let (low, high) = acc.split_at_mut(shift);
        let v = v as i64;
        match v {
            1 => {
                high.iter_mut().zip(stay).for_each(|(o, &y)| *o += y);
                low.iter_mut().zip(wrap).for_each(|(o, &y)| *o -= y);
            }
            -1 => {
                high.iter_mut().zip(stay).for_each(|(o, &y)| *o -= y);
                low.iter_mut().zip(wrap).for_each(|(o, &y)| *o += y);
            }
            _ => {
                high.iter_mut().zip(stay).for_each(|(o, &y)| *o += v * y);
                low.iter_mut().zip(wrap).for_each(|(o, &y)| *o -= v * y);
            }
        }
    }
}

/// `hi += high half of the unreduced ι(c)·x`.
fn sparse_high<T: Copy + core::ops::AddAssign + core::ops::Mul<Fp, Output = T>>(
    c: &Sparse,
    stride: usize,
    x: &[T],
    hi: &mut [T],
) {
    let d = x.len();
    for (&p, &v) in c.pos.iter().zip(&c.coef) {
        let shift = p as usize * stride;
        for (j, &y) in x.iter().enumerate() {
            if j + shift >= d {
                hi[j + shift - d] += y * fp(v as i64);
            }
        }
    }
}

/// The balanced base-`2^log` interval `δ` digits write: `[−M, T]`.
fn interval(log: u32, delta: usize) -> (i128, i128) {
    let t = digit_top(log, delta) as i128;
    let geometric = (0..delta).fold(0i128, |acc, _| acc * (1 << log) + 1);
    (-((1i128 << (log - 1)) * geometric), t)
}

/// The full-field digits of short rows of dimension `d < 64` in `places`
/// places a value, `(row·places + u)·d + k`, the padding zero (the compression
/// quotients', `docs/spec/pcs.md` §4).
fn small_digits(x: &[Fp], log: u32, d: usize, places: usize) -> Vec<i8> {
    let delta = full_digits(log);
    let mut out = vec![0i8; x.len() * places];
    let mut ds = vec![0i32; delta];
    for (i, &v) in x.iter().enumerate() {
        digits(lift(v, log, delta), log, delta, &mut ds);
        let (row, k) = (i / d, i % d);
        for (u, &dv) in ds.iter().enumerate() {
            out[(row * places + u) * d + k] = dv as i8;
        }
    }
    out
}

fn put(w: &mut [i8], start: usize, digits: &[i8]) {
    w[start..start + digits.len()].copy_from_slice(digits);
}

/// The disjoint runs `segs` of `w`, in order, each its own mutable slice: a
/// region's runs, one a group, filled side by side.
fn runs(mut w: &mut [i8], segs: impl IntoIterator<Item = Seg>) -> Vec<&mut [i8]> {
    let mut at = 0;
    segs.into_iter()
        .map(|s| {
            let gap = s.start.checked_sub(at).expect("runs in order");
            let rest = core::mem::take(&mut w);
            let (run, rest) = rest[gap..].split_at_mut(s.len);
            (w, at) = (rest, s.start + s.len);
            run
        })
        .collect()
}

fn fold(t: &mut Transcript, setup: &[Fp], s: &Schedule, h: usize, groups: &[Input]) -> Next {
    let parts = s.parts(h);
    // Every field the fold's groups share is the first's.
    let l = parts[0].0;
    let lay = Layout::new(&parts);
    debug_assert_eq!(groups.len(), parts.len());
    // The fold's commitments, groups and theirs in order, each on its blocks:
    // the fold's blocks are numbered group by group, a group's commitments in
    // order (`docs/spec/pcs.md` §7.1).
    let mut first = 0;
    let opened: Vec<Opened> = groups
        .iter()
        .zip(&parts)
        .enumerate()
        .flat_map(|(g, (gi, (_, blocks)))| {
            assert_eq!(gi.commitments.len(), blocks.len(), "a group's commitments");
            gi.commitments
                .iter()
                .zip(blocks)
                .map(move |(&(o, src), &b)| (g, o, src, b))
        })
        .map(|(group, opener, source, b)| {
            assert_eq!(opener.inner.len(), b, "an opener of its group's level");
            first += b;
            Opened {
                group,
                opener,
                source,
                blocks: first - b..first,
            }
        })
        .collect();
    // Each group's commitments, as a range of `opened`.
    let mut end = 0;
    let owns: Vec<Range<usize>> = groups
        .iter()
        .map(|gi| {
            end += gi.commitments.len();
            end - gi.commitments.len()..end
        })
        .collect();
    // Block λ is block λ − first of the last commitment starting at or before it.
    let locate = |lam: usize| {
        let c = opened.partition_point(|o| o.blocks.start <= lam) - 1;
        (&opened[c], lam - opened[c].blocks.start)
    };
    // 0. The tensor reduction (evaluation trace), whose input is one witness.
    let (tensor_proof, traced) = match l.method {
        Method::Pack => (None, None),
        Method::Trace => {
            let Source::Digits(w) = opened[0].source else {
                panic!("a trace level opens a witness")
            };
            let (p, rho, theta, value) = tensor(t, w, groups[0].point);
            (Some(p), Some((rho, theta, value)))
        }
    };
    // 1. The partials, their digits, the opening images and payloads. Each
    // group's partials are at its own point under its own level: per group
    // `eq` at its point's packing and position segments.
    let eqs: Vec<(Vec<Fp2>, Vec<Fp2>)> = match &traced {
        None => parts
            .iter()
            .zip(groups)
            .map(|((g, _), gi)| {
                let zero = vec![Fp2::ZERO; gi.values.len()];
                let pg = pack_claims(g, 0, gi.point, gi.values, &zero);
                (eq_table(&pg.r_pack), eq_table(&pg.r_pos))
            })
            .collect(),
        Some((rho, _, _)) => {
            let lp = (l.d_a / 2).trailing_zeros() as usize;
            let pos = &rho[lp..lp + l.m.trailing_zeros() as usize];
            vec![(Vec::new(), eq_table(pos))]
        }
    };
    let partials: Vec<Vec<Fp>> = (0..lay.blocks)
        .into_par_iter()
        .map(|lam| {
            let (c, b) = locate(lam);
            let (gl, (eq_pack, eq_pos)) = (parts[c.group].0, &eqs[c.group]);
            match l.method {
                Method::Pack => {
                    let mut sum = vec![Fp2::ZERO; gl.d_a];
                    for (x, &e) in eq_pos.iter().enumerate() {
                        for (o, v) in sum.iter_mut().zip(c.source.values(gl, b * gl.m + x)) {
                            *o += e * v;
                        }
                    }
                    let stride = gl.stride();
                    let e: Vec<Fp2> = (0..gl.family.dim)
                        .map(|j| {
                            (0..stride)
                                .fold(Fp2::ZERO, |acc, a| acc + eq_pack[a] * sum[a + stride * j])
                        })
                        .collect();
                    e.iter()
                        .map(|x| x.c0)
                        .chain(e.iter().map(|x| x.c1))
                        .collect()
                }
                Method::Trace => {
                    let mut e = vec![Fp::ZERO; gl.d_a];
                    for (x, &a) in eq_pos.iter().enumerate() {
                        let v = c.source.values(gl, b * gl.m + x);
                        for (o, v) in e.iter_mut().zip(embed_mul(a, &v)) {
                            *o += v;
                        }
                    }
                    e
                }
            }
        })
        .collect();
    // The successor witness (paper (75), (76)), its class `2^μ` of entries,
    // each run written where it lies and every padding entry zero
    // (`docs/spec/pcs.md` §4): first `ê`, every block's partial digits in the
    // fold's order, a value's `δ` digits in its `δ̂` places.
    let places = l.places();
    let mut w = vec![0i8; lay.class()];
    let per_block = l.d_op() * l.open_digits;
    let mut e_digits = vec![0i8; lay.blocks * per_block];
    e_digits
        .par_chunks_mut(per_block)
        .zip(&partials)
        .for_each(|(out, e)| full_field_digits_into(e, l.log_b, out));
    w[lay.e.start..lay.e.start + lay.e.len]
        .par_chunks_mut(l.d_op() * places)
        .zip(e_digits.par_chunks(per_block))
        .for_each(|(out, e)| spread_digits_into(e, l.open_digits, places, out));
    // Every opening slice on its own, as a commitment's outer slices are: its
    // image of its own run of ê — the fold's blocks in order, whatever their
    // group, in the view's compact `δ` geometry — its quotient and its chain.
    // Then every payload, in order, before any challenge.
    let opens: Vec<Slice> = lay
        .opens
        .par_iter()
        .map(|&(first, blocks)| {
            let x = &e_digits[first * per_block..(first + blocks) * per_block];
            Slice::new(setup, l.n_d, open_width(l), x, l.compress)
        })
        .collect();
    let opening_payloads: Vec<Vec<Fp>> = opens.iter().map(Slice::payload).collect();
    for p in &opening_payloads {
        t.append_scalars(PCS_MESSAGE, p);
    }
    // 2. The scalar weights over every claim of every group in order, the
    // nonce, the challenges — one a block of the fold — and the responses.
    let opening = match &traced {
        None => {
            let weights = batch_weights(t, groups.iter().map(|g| g.values.len()).sum());
            let mut claims = 0;
            let groups = parts.iter().zip(&lay.groups).zip(groups);
            let groups = groups.map(|(((g, _), at), gi)| {
                let n = gi.values.len();
                claims += n;
                pack_claims(
                    g,
                    at.first,
                    gi.point,
                    gi.values,
                    &weights[claims - n..claims],
                )
            });
            Opening::Pack(groups.collect())
        }
        Some((rho, theta, value)) => {
            let lp = (l.d_a / 2).trailing_zeros() as usize;
            let lm = l.m.trailing_zeros() as usize;
            Opening::Trace {
                rho_pack: rho[..lp].to_vec(),
                rho_pos: rho[lp..lp + lm].to_vec(),
                rho_blk: rho[lp + lm..].to_vec(),
                theta: *theta,
                value: *value,
            }
        }
    };
    // Every group's response ring elements in order, a group's `src_digits·x
    // + l` for block position `x` and source digit `l`, each `d_A`
    // coefficients: one task an `x` of a group, so the groups' responses are
    // formed side by side. `zr` is each group's elements.
    let tasks: Vec<(usize, usize)> = parts
        .iter()
        .enumerate()
        .flat_map(|(g, (gl, _))| (0..gl.m).map(move |x| (g, x)))
        .collect();
    let mut end = 0;
    let zr: Vec<Range<usize>> = parts
        .iter()
        .map(|(gl, _)| {
            end += gl.m * gl.src_digits;
            end - gl.m * gl.src_digits..end
        })
        .collect();
    let bounds: Vec<(i128, i128)> = parts
        .iter()
        .map(|(gl, _)| interval(gl.log_b, gl.fold_digits))
        .collect();
    let snap = t.snapshot();
    let (nonce, chal, z) = (0..NONCES)
        .find_map(|nonce| {
            let mut tt = Transcript::restore(&snap);
            tt.append_scalar(PCS_MESSAGE, Fp::from_u64(nonce as u64));
            // A nonce at which a coordinate refuses is passed over
            // (`docs/spec/pcs.md` §2).
            let chal = fold_challenges(tt.challenge(PCS_CHALLENGE), nonce, l.family, lay.blocks)?;
            // One nonce for every group: taken only if every group's
            // response lies in its own digits' interval, the first
            // coefficient outside one ending the try (`docs/spec/pcs.md` §7.2).
            let z: Vec<Vec<Vec<i64>>> = tasks
                .par_iter()
                .map(|&(g, x)| {
                    let gl = parts[g].0;
                    let mut acc = vec![vec![0i64; gl.d_a]; gl.src_digits];
                    let mut ds = Digits::new(gl);
                    for c in &opened[owns[g].clone()] {
                        for (b, lam) in c.blocks.clone().enumerate() {
                            c.source.digits_into(gl, b * gl.m + x, &mut ds);
                            for (lc, plane) in ds.planes() {
                                sparse_ints(&chal[lam], gl.stride(), plane, &mut acc[lc]);
                            }
                        }
                    }
                    let (lo, hi) = bounds[g];
                    let fits = acc
                        .iter()
                        .flatten()
                        .all(|&v| (lo..=hi).contains(&(v as i128)));
                    fits.then_some(acc)
                })
                .collect::<Option<_>>()?;
            let z: Vec<Vec<i64>> = z.into_iter().flatten().collect();
            // On the Euclidean route, the response's squared norm too.
            let small = parts.iter().zip(&zr).all(|((gl, _), r)| {
                gl.s_max.is_none_or(|smax| {
                    let sq = |&v: &i64| (v as i128 * v as i128) as u128;
                    z[r.clone()].iter().flatten().map(sq).sum::<u128>() <= smax
                })
            });
            small.then_some((nonce, chal, z))
        })
        .expect("some nonce admits the honest responses");
    t.append_scalar(PCS_MESSAGE, Fp::from_u64(nonce as u64));
    let _ = t.challenge(PCS_CHALLENGE);
    // Each group's response in its run, digit plane by digit plane: digit
    // `u` of ring element `xp`'s coefficient `k` at `(u·m_a + xp)·d_A + k`,
    // `δ_f` the group's planes of `m_a·d_A` (`docs/spec/pcs.md` §4). Each
    // element's digits are found once, then laid plane by plane.
    let z_runs = runs(&mut w, lay.groups.iter().map(|ga| ga.z));
    z_runs
        .into_par_iter()
        .zip(&parts)
        .zip(&zr)
        .for_each(|((run, (gl, _)), r)| {
            let (fd, d) = (gl.fold_digits, gl.d_a);
            let elements: Vec<Vec<i8>> = z[r.clone()]
                .par_iter()
                .map(|zx| {
                    let mut out = vec![0i8; fd * d];
                    let mut ds = vec![0i32; fd];
                    for (k, &v) in zx.iter().enumerate() {
                        digits(v as i128, gl.log_b, fd, &mut ds);
                        for (u, &dv) in ds.iter().enumerate() {
                            out[u * d + k] = dv as i8;
                        }
                    }
                    out
                })
                .collect();
            let m_a = elements.len();
            run.par_chunks_mut(d).enumerate().for_each(|(i, out)| {
                let (u, xp) = (i / m_a, i % m_a);
                out.copy_from_slice(&elements[xp][u * d..(u + 1) * d]);
            });
        });
    // Each group's blocks' inner-image digits, in its run.
    let t_runs = runs(&mut w, lay.groups.iter().map(|ga| ga.t));
    t_runs
        .into_par_iter()
        .zip(&parts)
        .zip(&lay.groups)
        .for_each(|((run, (gl, _)), ga)| {
            run.par_chunks_mut(gl.n_a * gl.d_a * places)
                .enumerate()
                .for_each(|(i, out)| {
                    let (c, b) = locate(ga.first + i);
                    image_digits_into(l, &c.opener.inner[b], out);
                });
        });
    // 3. The quotients of every ring row (paper (111)): each group's fold row
    // and inner rows over its own blocks and response.
    let q_fold: Vec<Vec<Fp>> = lay
        .groups
        .par_iter()
        .zip(&zr)
        .map(|(ga, r)| {
            let blocks = ga.first..ga.first + ga.blocks;
            match l.method {
                Method::Pack => {
                    let dc = l.family.dim;
                    let mut q = vec![Fp2::ZERO; dc];
                    for lam in blocks {
                        let e = &partials[lam];
                        let ext: Vec<Fp2> = (0..dc)
                            .map(|j| Fp2 {
                                c0: e[j],
                                c1: e[dc + j],
                            })
                            .collect();
                        sparse_high(&chal[lam], 1, &ext, &mut q);
                    }
                    q.iter()
                        .map(|x| x.c0)
                        .chain(q.iter().map(|x| x.c1))
                        .collect()
                }
                Method::Trace => {
                    let d = l.d_a;
                    let mut q = vec![Fp::ZERO; d];
                    for lam in blocks {
                        sparse_high(&chal[lam], 1, &partials[lam], &mut q);
                    }
                    // −high(Σ_x a_x·z_x), a_x = c0 + c1·(X^(d/4) − X^(3d/4)),
                    // `a_x` the position `eq` at ρ.
                    for (zx, a) in z[r.clone()].iter().zip(&eqs[0].1) {
                        for (shift, coef) in [(d / 4, a.c1), (3 * d / 4, -a.c1)] {
                            for (j, &v) in zx.iter().enumerate() {
                                if j + shift >= d {
                                    q[j + shift - d] -= coef * fp(v);
                                }
                            }
                        }
                    }
                    q
                }
            }
        })
        .collect();
    for (run, q) in runs(&mut w, lay.groups.iter().map(|ga| ga.q_fold))
        .into_iter()
        .zip(&q_fold)
    {
        placed_digits_into(q, l.log_b, places, run);
    }
    // A group's inner rows: A·z against Σ ι(c_λ)·t_λ over its blocks, `A` its
    // level's view. Each response element's spectrum is formed once and
    // multiplied into every row, the elements split across threads, so the
    // root's one row is too; no group's spectra are kept.
    let crt = Crt::new(2 * l.d_a, false);
    let q_inner: Vec<Vec<Fp>> = parts
        .par_iter()
        .zip(&lay.groups)
        .zip(&zr)
        .map(|(((gl, _), ga), r)| {
            let d = gl.d_a;
            let m_a = gl.m * gl.src_digits;
            let pad = |v: &[Fp]| {
                let mut o = v.to_vec();
                o.resize(2 * d, Fp::ZERO);
                o
            };
            let zg = &z[r.clone()];
            let acc = (0..m_a)
                .into_par_iter()
                .fold(
                    || vec![crt.zero(); gl.n_a],
                    |mut acc, xp| {
                        let mut v = zg[xp].clone();
                        v.resize(2 * d, 0);
                        let zs = crt.of_ints(&v);
                        for (a, acc) in acc.iter_mut().enumerate() {
                            let a_x = crt.of_field(&pad(view(setup, m_a, d, a, xp)));
                            crt.mul_acc(acc, &a_x, &zs);
                        }
                        acc
                    },
                )
                .reduce(
                    || vec![crt.zero(); gl.n_a],
                    |mut x, y| {
                        x.iter_mut().zip(&y).for_each(|(x, y)| crt.add(x, y));
                        x
                    },
                );
            acc.into_iter()
                .enumerate()
                .flat_map(|(a, acc)| {
                    let high = (ga.first..ga.first + ga.blocks)
                        .into_par_iter()
                        .fold(
                            || vec![Fp::ZERO; d],
                            |mut q, lam| {
                                let (c, b) = locate(lam);
                                let image = &c.opener.inner[b][a * d..(a + 1) * d];
                                sparse_high(&chal[lam], gl.stride(), image, &mut q);
                                q
                            },
                        )
                        .reduce(
                            || vec![Fp::ZERO; d],
                            |mut x, y| {
                                x.iter_mut().zip(y).for_each(|(x, y)| *x += y);
                                x
                            },
                        );
                    let full = crt.back(acc);
                    full[d..]
                        .iter()
                        .zip(high)
                        .map(|(&x, h)| h - x)
                        .collect::<Vec<_>>()
                })
                .collect()
        })
        .collect();
    for (run, q) in runs(&mut w, lay.groups.iter().map(|ga| ga.q_inner))
        .into_iter()
        .zip(&q_inner)
    {
        placed_digits_into(q, l.log_b, places, run);
    }
    // 4. The rest of the successor witness: every outer slice's quotients —
    // the fold's commitments' in order, an opener's once in every group it is
    // in — then every opening slice's, and the chains in that order.
    let slices: Vec<&Slice> = opened.iter().flat_map(|c| &c.opener.slices).collect();
    debug_assert_eq!(slices.len(), lay.slices.len());
    let q_outer: Vec<Fp> = slices
        .iter()
        .flat_map(|s| s.quotient.iter().copied())
        .collect();
    let at = |s: Seg| s.start..s.start + s.len;
    placed_digits_into(&q_outer, l.log_b, places, &mut w[at(lay.q_outer)]);
    let q_open: Vec<Fp> = opens
        .iter()
        .flat_map(|s| s.quotient.iter().copied())
        .collect();
    placed_digits_into(&q_open, l.log_b, places, &mut w[at(lay.q_open)]);
    if l.compress {
        let chains: Vec<&crate::commit::Chain> = slices
            .iter()
            .copied()
            .chain(&opens)
            .map(|s| {
                s.chain
                    .as_ref()
                    .expect("a compressed level's slices carry chains")
            })
            .collect();
        let (mut c1, mut q1, mut c2, mut q2) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for c in &chains {
            c1.extend_from_slice(&c.bits1);
            q1.extend(small_digits(&c.q1, l.log_b, D_F1, places));
            c2.extend_from_slice(&c.bits2);
            q2.extend(small_digits(&c.q2, l.log_b, D_F2, places));
        }
        put(&mut w, lay.c1.start, &c1);
        put(&mut w, lay.q1.start, &q1);
        put(&mut w, lay.c2.start, &c2);
        put(&mut w, lay.q2.start, &q2);
    }
    // 5. Commit to it — the next level's input, `2^μ` entries — or at the
    // final fold send every terminal block's inner image (R6).
    let (successor, succ_msg) = match s.next(h) {
        Some(n) => {
            let o = commit(setup, n, &Source::Digits(&w));
            let payloads = o.commitment.0.clone();
            (Successor::Commit(o), payloads)
        }
        None => (Successor::Terminal, terminal_images(setup, &s.terminal, &w)),
    };
    debug_assert_eq!(
        successor_shape(s, h, lay.class()),
        (succ_msg.len(), succ_msg.first().map_or(0, |p| p.len()))
    );
    for p in &succ_msg {
        t.append_scalars(PCS_MESSAGE, p);
    }
    // 6. Ring reduction, range, norm (paper Fig. 6).
    let mu = lay.vars();
    let rows = lay.rows();
    let alpha = t.challenge(PCS_CHALLENGE);
    let tau0 = challenges(t, mu);
    let tau1 = challenges(t, log2_ceil(rows));
    // The Euclidean route's response: a trace level's, whose input is one group.
    let response: Option<Vec<i64>> = l.s_max.map(|_| z.iter().flatten().copied().collect());
    let (range_stages, norm, r_virt) = range(t, l, &w, mu, &tau0, response.as_deref());
    let eta_norm = if l.s_max.is_some() {
        t.challenge(PCS_CHALLENGE)
    } else {
        Fp2::ZERO
    };
    let zeta_bin = if l.compress {
        t.challenge(PCS_CHALLENGE)
    } else {
        Fp2::ZERO
    };
    let gamma = t.challenge(PCS_CHALLENGE);
    // 7. The fused sumcheck over the relation's dense weights (paper (125)).
    let mut payloads: Vec<Vec<Fp>> = opened
        .iter()
        .flat_map(|c| c.opener.commitment.0.iter().cloned())
        .collect();
    payloads.extend(opening_payloads.iter().cloned());
    let public = Public {
        parts: &parts,
        layout: &lay,
        setup,
        challenges: &chal,
        alpha,
        opening: &opening,
        payloads: &payloads,
    };
    let pats = Patterns::new(&public, response.as_ref().map(|_| r_virt.as_slice()));
    let eq_rows = eq_table(&tau1);
    let mut m = vec![Fp2::ZERO; lay.len];
    let mut add = |c: usize, p, wgt: Fp2| {
        for (k, slot) in m[c * CHUNK..(c + 1) * CHUNK].iter_mut().enumerate() {
            *slot += wgt * pats.get(p, k);
        }
    };
    let _ = relation(&public, &mut |row, c, p, wgt| add(c, p, eq_rows[row] * wgt));
    if l.s_max.is_some() {
        norm_binding(l, &lay, eta_norm, &r_virt, &mut |c, p, wgt| add(c, p, wgt));
    }
    // The binariness weight is the extension of x ↦ 1_bin(x)·eq(r_virt, x)
    // itself, one table (paper Remark 6.2): not the product of eq's extension
    // and the indicator's, which agree only on the cube.
    let lo = eq_table(&r_virt[..6]);
    let mut bin = vec![Fp2::ZERO; lay.len - lay.c1.start];
    for sg in lay.binary() {
        for c in sg.start / CHUNK..(sg.start + sg.len) / CHUNK {
            let hi = zeta_bin * eq_at(&r_virt[6..], c);
            for (k, &e) in lo.iter().enumerate() {
                bin[c * CHUNK + k - lay.c1.start] = hi * e;
            }
        }
    }
    // The witness's table over its layout alone: every entry from
    // `lay.len` on is padding, zero (`docs/spec/pcs.md` §4), as a table is
    // outside its window, so every round and the point are the class's. No
    // table then reaches the padding, so the sumcheck visits no pair of it,
    // and neither the table nor its bindings hold it (§8.1).
    let mut tables = vec![
        Table::small(0, w[..lay.len].iter().map(|&x| x as i16).collect()),
        Table::ext(0, m),
        Table::ext(lay.c1.start, bin),
    ];
    let (fused, r2) = sumcheck(t, mu, &mut tables, Some(&r_virt), 3, false, |e, v| {
        v[0] * v[1] + (e * gamma + v[2]) * v[0] * (v[0] + Fp2::ONE)
    });
    let value = tables[0].get(0);
    t.append_ext(PCS_MESSAGE, &[value]);
    // 8. `σ_S`, the setup's part of the weight at r₂, and its scan
    // (`docs/spec/pcs.md` §4.1): `ω` from the rows' public inputs, then the
    // sumcheck over the prefix and `ω`.
    let omega = weight_dense(&public, &eq_rows, &r2);
    let (scan, claim) = crate::setup::scan(t, setup, omega);
    // A debug build holds `m_local + σ_S` to the walk's weight at r₂: the
    // dense table every term of the relation filled, bound there.
    #[cfg(debug_assertions)]
    {
        let binding = l.s_max.map(|_| (eta_norm, r_virt.as_slice()));
        let (local, _) = pcs_verify::contract::contract(&public, &eq_rows, &r2, binding);
        assert_eq!(
            local + scan.sigma,
            tables[1].get(0),
            "m_local + σ_S is the walk's weight at r₂"
        );
    }
    Next {
        proof: Fold {
            tensor: tensor_proof,
            opening: opening_payloads,
            nonce,
            successor: succ_msg,
            norm,
            range: range_stages,
            fused,
            value,
            setup: scan,
        },
        point: r2,
        value,
        claim,
        witness: w,
        successor,
    }
}

/// The tensor reduction of `w̃(r) = v` (paper §3.7): `(proof, ρ, θ, θ·f̄(ρ))`.
fn tensor(t: &mut Transcript, w: &[i8], r: &[Fp2]) -> (Tensor, Vec<Fp2>, Fp2, Fp2) {
    let eq = eq_table(&r[1..]);
    let half = w.len().div_ceil(2);
    let at = |i: usize| w.get(i).map_or(Fp::ZERO, |&x| fp(x as i64));
    let s0 = (0..half).fold(Fp2::ZERO, |acc, i| acc + eq[i] * at(2 * i));
    let s1 = (0..half).fold(Fp2::ZERO, |acc, i| acc + eq[i] * at(2 * i + 1));
    let partials = [s0, s1];
    t.append_ext(PCS_MESSAGE, &partials);
    let eta = t.challenge(PCS_CHALLENGE);
    let a: Vec<Fp2> = eq
        .iter()
        .map(|e| (Fp2::ONE - eta) * e.c0 + eta * e.c1)
        .collect();
    let fbar: Vec<Fp2> = (0..half)
        .map(|i| Fp2 {
            c0: at(2 * i),
            c1: at(2 * i + 1),
        })
        .collect();
    let mut tables = vec![Table::ext(0, a), Table::ext(0, fbar)];
    let (rounds, rho) = sumcheck(t, r.len() - 1, &mut tables, None, 2, false, |_, v| {
        v[0] * v[1]
    });
    let theta = tables[0].get(0);
    let value = theta * tables[1].get(0);
    (Tensor { partials, rounds }, rho, theta, value)
}

/// The digit range tree over `w` (paper §6.1), the norm fused into its last
/// stage on the Euclidean route (§6.2). Returns the stages, the norm claim
/// and `r_virt`; `z̃_int(r_virt)` is the last stage's second claim.
fn range(
    t: &mut Transcript,
    l: &Level,
    w: &[i8],
    mu: usize,
    tau0: &[Fp2],
    response: Option<&[i64]>,
) -> (Vec<Stage>, Option<Fp>, Vec<Fp2>) {
    let fans = tree(l.log_b);
    let counts = levels(l.log_b);
    let half = 1i16 << (l.log_b - 1);
    let s_of = |x: i8| (x as i16) * (x as i16 + 1);
    // The leaf constants j(j+1), and every node's value by digit: a node's
    // value at a point is a function of the one digit there.
    let consts: Vec<Fp2> = leaves(l.log_b, Fp2::ZERO).iter().map(|&x| -x).collect();
    let leaf_count = consts.len();
    let leaf_sum = |s: Fp2, fan: usize, lambda: Fp2| {
        let (mut acc, mut wgt) = (Fp2::ZERO, Fp2::ONE);
        for g in consts.chunks(fan) {
            acc += wgt * g.iter().fold(Fp2::ONE, |p, &c| p * (s - c));
            wgt *= lambda;
        }
        acc
    };
    // A one-stage tree's leaves read `s` itself, and `s` takes the four values
    // `j(j+1)`, `j < 4`: its sumcheck runs on the digits' 2-bit letters,
    // `j` for `w = j` or `−1 − j`, and builds its first table after four rounds.
    if let ([fan], None) = (fans.as_slice(), response) {
        let letter = |x: i8| match x {
            0..=3 => x as u16,
            -4..=-1 => (-1 - x) as u16,
            _ => panic!("a digit outside b⋆'s interval"),
        };
        let codes: Vec<u16> = w
            .par_chunks(8)
            .map(|o| {
                o.iter()
                    .enumerate()
                    .fold(0, |c, (k, &x)| c | letter(x) << (2 * k))
            })
            .collect();
        let letters = core::array::from_fn(|j| Fp2::from(fp((j * (j + 1)) as i64)));
        let degree = fan + 1;
        let (rounds, r_virt, s) = prove_packed(t, mu, &codes, tau0, letters, degree, |v| {
            leaf_sum(v, *fan, Fp2::ONE)
        });
        t.append_ext(PCS_MESSAGE, &[s]);
        let claims = vec![s];
        return (vec![Stage { rounds, claims }], None, r_virt);
    }
    let mut point = tau0.to_vec();
    let mut stages = Vec::new();
    let mut norm = None;
    let mut out = None;
    for (i, &fan) in fans.iter().enumerate() {
        let last = i + 1 == fans.len();
        let lambda = if i == 0 {
            Fp2::ONE
        } else {
            t.challenge(PCS_CHALLENGE)
        };
        let mut zeta = Fp2::ZERO;
        if last {
            if let Some(z) = response {
                let n: u128 = z.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
                let nf = Fp::from_u128(n);
                t.append_scalar(PCS_MESSAGE, nf);
                zeta = t.challenge(PCS_CHALLENGE);
                norm = Some(nf);
            }
        }
        // The children's tables: s at the leaves, else node values over the
        // whole domain (off the witness, a node is its value at digit 0).
        let mut tables: Vec<Table> = if last {
            vec![Table::small(0, w.iter().map(|&x| s_of(x)).collect())]
        } else {
            let group = leaf_count / counts[i + 1];
            (0..counts[i + 1])
                .map(|c| {
                    let by_digit: Vec<Fp2> = (-half..half)
                        .map(|x| {
                            let s = Fp2::from(fp(s_of(x as i8) as i64));
                            consts[c * group..(c + 1) * group]
                                .iter()
                                .fold(Fp2::ONE, |p, &k| p * (s - k))
                        })
                        .collect();
                    let mut v: Vec<Fp2> = w
                        .par_iter()
                        .map(|&x| by_digit[(x as i16 + half) as usize])
                        .collect();
                    v.resize(1 << mu, by_digit[half as usize]);
                    Table::ext(0, v)
                })
                .collect()
        };
        if let (true, Some(z)) = (last, response) {
            tables.push(Table::ext(0, z.iter().map(|&v| Fp2::from(fp(v))).collect()));
        }
        let dense = !(last && i == 0);
        let degree = (fan + 1).max(2);
        let norm_term = last && response.is_some();
        let (rounds, next) = sumcheck(t, mu, &mut tables, Some(&point), degree, dense, |e, v| {
            let mut acc = if last {
                e * leaf_sum(v[0], fan, lambda)
            } else {
                e * node_sum(v, fan, lambda)
            };
            if norm_term {
                acc += zeta * v[1] * v[1];
            }
            acc
        });
        let claims: Vec<Fp2> = tables.iter().map(|tb| tb.get(0)).collect();
        t.append_ext(PCS_MESSAGE, &claims);
        if last {
            out = Some(next.clone());
        }
        stages.push(Stage {
            rounds,
            claims: claims.clone(),
        });
        point = next;
    }
    let r_virt = out.expect("a range tree has a stage");
    (stages, norm, r_virt)
}

/// The terminal's inner images `t_i = A_term·s_i`, one a block of the
/// trace-packed `w` (paper §8.2): the final fold's successor message (R6).
pub fn terminal_images(setup: &[Fp], tm: &TerminalParams, w: &[i8]) -> Vec<Vec<Fp>> {
    let l = terminal_level(tm, w.len());
    inner_images(setup, &l, &Source::Digits(w), l.blocks)
}

/// The terminal as a level, for the commitment code it shares.
fn terminal_level(tm: &TerminalParams, len: usize) -> Level {
    Level {
        method: Method::Trace,
        d_a: tm.d_a,
        family: tm.family,
        m: tm.m,
        input_len: len,
        blocks: len.div_ceil(tm.d_a * tm.m),
        src_log: 0,
        src_digits: 1,
        n_a: tm.n_a,
        n_b: 0,
        n_d: 0,
        log_b: 6,
        open_digits: 0,
        fold_digits: 0,
        slice_blocks: 1,
        open_blocks: 1,
        compress: false,
        s_max: Some(tm.s_max),
    }
}

/// `λ·a` in `R_d` for `λ ∈ E`, embedded as `λ.c0 + λ.c1·e_1` with
/// `e_1 = X^(d/4) − X^(3d/4)`, the ring-subfield basis element whose square
/// is 2 (`pcs_verify::ring::embed_eval` evaluates it). Requires `d ≥ 4`.
fn embed_mul(lambda: Fp2, a: &[Fp]) -> Vec<Fp> {
    let d = a.len();
    let m = d / 4;
    let mut out: Vec<Fp> = a.iter().map(|&x| lambda.c0 * x).collect();
    if lambda.c1 != Fp::ZERO {
        for (shift, sign) in [(m, Fp::ONE), (3 * m, -Fp::ONE)] {
            let c = lambda.c1 * sign;
            for (j, &x) in a.iter().enumerate() {
                let k = j + shift;
                if k < d {
                    out[k] += c * x;
                } else {
                    out[k - d] -= c * x;
                }
            }
        }
    }
    out
}

/// `acc += s·c̃·x` in `F_p[X]`, unreduced: a shifted copy of `x` for each
/// coefficient of `c`, into `acc` of at least `2d − 1` coefficients.
fn sparse_full(c: &Sparse, x: &[Fp], s: Fp, acc: &mut [Fp]) {
    for (&p, &v) in c.pos.iter().zip(&c.coef) {
        let k = s * fp(v as i64);
        for (o, &y) in acc[p as usize..].iter_mut().zip(x) {
            *o += k * y;
        }
    }
}

/// The quotient by `X^d + 1` of a row's residual, the `2d` coefficients of an
/// unreduced product, which `X^d + 1` divides exactly when the row holds in
/// `R_d` (paper Lemma 3.8): its high half's first `d − 1`. A debug build holds
/// the division exact — the low half is the high half, and both end in zero.
fn quotient(row: &[Fp], d: usize) -> Vec<Fp> {
    let (lo, hi) = row.split_at(d);
    debug_assert!(
        lo == hi && hi[d - 1] == Fp::ZERO,
        "X^d + 1 divides the residual: the row holds in R_d"
    );
    hi[..d - 1].to_vec()
}

/// The quotients of (159) and (160) (`docs/spec/pcs.md` §7.2, R5): for each
/// row `k < n_A` the residual `Σ_j Ã_{k,j}·z̃_j − Σ_i c̃_i·t̃_{i,k}`, then
/// `Σ_i c̃_i·ẽ_i − Σ_x ψ̃(a_x)·z̃_x`, unreduced in `F_p[X]` and divided by
/// `X^d + 1`. `A_term·z` is the CRT-NTT's cyclic product of zero-padded
/// operands, as a fold's inner rows take it, each response element's spectrum
/// formed once; the challenge and embedding products are shifted copies.
fn quotients(
    setup: &[Fp],
    tm: &TerminalParams,
    chal: &[Sparse],
    images: &[Vec<Fp>],
    partials: &[Vec<Fp>],
    eq_pos: &[Fp2],
    z: &[i64],
) -> Vec<Vec<Fp>> {
    let d = tm.d_a;
    let crt = Crt::new(2 * d, false);
    let pad = |v: &[Fp]| {
        let mut o = v.to_vec();
        o.resize(2 * d, Fp::ZERO);
        o
    };
    let az = (0..tm.m)
        .into_par_iter()
        .fold(
            || vec![crt.zero(); tm.n_a],
            |mut acc, j| {
                let mut v = z[j * d..(j + 1) * d].to_vec();
                v.resize(2 * d, 0);
                let zs = crt.of_ints(&v);
                for (k, acc) in acc.iter_mut().enumerate() {
                    let a = crt.of_field(&pad(view(setup, tm.m, d, k, j)));
                    crt.mul_acc(acc, &a, &zs);
                }
                acc
            },
        )
        .reduce(
            || vec![crt.zero(); tm.n_a],
            |mut x, y| {
                x.iter_mut().zip(&y).for_each(|(x, y)| crt.add(x, y));
                x
            },
        );
    let mut out: Vec<Vec<Fp>> = az
        .into_iter()
        .enumerate()
        .map(|(k, acc)| {
            let mut row = crt.back(acc);
            for (c, image) in chal.iter().zip(images) {
                sparse_full(c, &image[k * d..(k + 1) * d], -Fp::ONE, &mut row);
            }
            quotient(&row, d)
        })
        .collect();
    let mut row = vec![Fp::ZERO; 2 * d];
    for (c, e) in chal.iter().zip(partials) {
        sparse_full(c, e, Fp::ONE, &mut row);
    }
    for (zx, &a) in z.chunks(d).zip(eq_pos) {
        for (v, &x) in zx.iter().enumerate() {
            let x = fp(x);
            row[v] -= a.c0 * x;
            row[v + d / 4] -= a.c1 * x;
            row[v + 3 * d / 4] += a.c1 * x;
        }
    }
    out.push(quotient(&row, d));
    out
}

/// The terminal (`docs/spec/pcs.md` §7.2; paper §8.2) of the claim
/// `w̃(point)` on the final fold's successor `w`, whose blocks' inner images
/// `images` ([`terminal_images`]) the transcript has absorbed: the tensor
/// reduction; every partial (R6); the nonce; the response, absorbed as its
/// lanes and sent Rice-coded, the native profile, which
/// `pcs_verify::verify::recode` turns into the node's (R7); the quotients by
/// exact division and the row weights after `α_T` (R5); and `σ_T` and its
/// scan. Returns the terminal, its merge empty for [`open_grouped`] to fill,
/// and the scan's setup claim.
pub fn terminal(
    t: &mut Transcript,
    setup: &[Fp],
    tm: &TerminalParams,
    point: &[Fp2],
    images: &[Vec<Fp>],
    w: &[i8],
) -> (Terminal, SetupClaim) {
    let l = terminal_level(tm, w.len());
    let d = tm.d_a;
    let (tensor_proof, rho, _, _) = tensor(t, w, point);
    let lp = (d / 2).trailing_zeros() as usize;
    let eq_pos = eq_table(&rho[lp..lp + tm.m.trailing_zeros() as usize]);
    let src = Source::Digits(w);
    let partials: Vec<Vec<Fp>> = (0..l.blocks)
        .into_par_iter()
        .map(|lam| {
            let mut e = vec![Fp::ZERO; d];
            for (x, &a) in eq_pos.iter().enumerate() {
                for (o, v) in e
                    .iter_mut()
                    .zip(embed_mul(a, &src.values(&l, lam * tm.m + x)))
                {
                    *o += v;
                }
            }
            e
        })
        .collect();
    for e in &partials {
        t.append_scalars(PCS_MESSAGE, e);
    }
    let snap = t.snapshot();
    let (nonce, chal, z) = (0..NONCES)
        .find_map(|nonce| {
            let mut tt = Transcript::restore(&snap);
            tt.append_scalar(PCS_MESSAGE, Fp::from_u64(nonce as u64));
            // A nonce at which a coordinate refuses is passed over.
            let chal = fold_challenges(tt.challenge(PCS_CHALLENGE), nonce, tm.family, l.blocks)?;
            let z: Vec<i64> = (0..tm.m)
                .into_par_iter()
                .flat_map(|x| {
                    let mut acc = vec![0i64; d];
                    let mut ds = Digits::new(&l);
                    for (lam, c) in chal.iter().enumerate() {
                        src.digits_into(&l, lam * tm.m + x, &mut ds);
                        for (_, plane) in ds.planes() {
                            sparse_ints(c, 1, plane, &mut acc);
                        }
                    }
                    acc
                })
                .collect();
            let n: u128 = z.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
            (n <= tm.s_max).then_some((nonce, chal, z))
        })
        .expect("some nonce admits the honest terminal response");
    t.append_scalar(PCS_MESSAGE, Fp::from_u64(nonce as u64));
    let _ = t.challenge(PCS_CHALLENGE);
    t.append_scalars(PCS_MESSAGE, &pack_lanes(&z, tm.s_max));
    let quotients = quotients(setup, tm, &chal, images, &partials, &eq_pos, &z);
    for r in &quotients {
        t.append_scalars(PCS_MESSAGE, r);
    }
    let alpha = t.challenge(PCS_CHALLENGE);
    let tau = challenges(t, log2_ceil(tm.n_a));
    let rows: Vec<Fp2> = (0..tm.n_a).map(|k| eq_at(&tau, k)).collect();
    let pows = powers(alpha, d);
    let zf: Vec<Fp> = z.iter().map(|&v| fp(v)).collect();
    let za: Vec<Fp2> = zf.chunks(d).map(|zj| eval(zj, &pows)).collect();
    let (scan, claim) = crate::setup::scan(t, setup, terminal_weight(tm, alpha, &rows, &za));
    let terminal = Terminal {
        tensor: tensor_proof,
        partials,
        nonce,
        response: encode(tm, &z, Profile::Native),
        quotients,
        setup: scan,
        merge: Merge::default(),
    };
    (terminal, claim)
}
