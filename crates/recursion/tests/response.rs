//! The terminal response's walk (`docs/spec/recursion.md` §6.4 item 2,
//! `programs::response`) on synthetic responses, natively:
//!
//! - its pieces cover every lane and every chunk, at every `m` and `k`;
//! - an honest response, its deferred checks true, returns the merged claim,
//!   whatever its bulk and its tail;
//! - each refusal with its class, in `verify::terminal`'s order: a lane with
//!   a bit past its fields, or not its hinted fields' (`LANE`), a field above
//!   `2Z` (`FIELD`), a nonzero tail (`TAIL`), the lanes not the transcript's
//!   (`LANES`), the norm (`BOUND`), (159), (160), (161), the scan, the merge;
//!   the deferred checks not their seal, and the walk's sponge at another
//!   position;
//! - each at both kinds of field: 20 bits, which `SPLIT` takes from its lane,
//!   and 12, whose fields are hints.

use constants::guest_memory::ADVICE_ORIGIN;
use constants::recursion::seal;
use constants::transcript_tags::PCS_MESSAGE;
use field::{Fp, Fp2};
use pcs_verify::ring::fp;
use recursion::programs::frame::{self, native_lanes, Cursor};
use recursion::programs::opening::Claim;
use recursion::programs::response::{
    end, last_lanes, per_lane, piece, pieces, Deferred, Walk, AT, BITS, CHUNK, FORMS, LANES,
    PIECES, SPLIT_BITS,
};
use recursion::programs::terminal::{
    BOUND, EVALUATION, FIELD, IMAGES, LANE, MERGE, PARTIALS, SCAN, TAIL,
};
use recursion::{Builder, Lane, Native, Saved, Tape};
use test_support::Rng;
use verifier_core::VerifyError;

/// A field's bits and `Z`, `2Z` of `w` bits: 20 bits, `2Z = 800,000`, three
/// fields a lane, taken apart by `SPLIT`; and 12 bits, `2Z = 3,000`, five
/// fields a lane, hints.
const FIELDS: [(u32, u64); 2] = [(20, 400_000), (12, 1_500)];

fn fp2(rng: &mut Rng) -> Fp2 {
    Fp2 {
        c0: Fp::from_u64(rng.next_u64()),
        c1: Fp::from_u64(rng.next_u64()),
    }
}

fn base(x: u64) -> Fp2 {
    Fp2::from(Fp::from_u64(x))
}

/// A synthetic response of `m` chunks and the walk over it: what `TERMINAL`
/// leaves the walk, and the walk's data, which a test may edit.
#[derive(Clone)]
struct Case {
    /// A field's bits, `Z`, and the fields a lane.
    w: u32,
    centre: u64,
    k: usize,
    m: usize,
    z: Vec<i64>,
    /// The walk's lanes and fields, as the advice lays them.
    lanes: Vec<Fp>,
    fields: Vec<Fp>,
    start: Walk<Fp2>,
    deferred: Deferred<Fp2>,
}

/// Each lane's `k` fields' recomposition, `w` bits a field.
fn recompose(fields: &[Fp], w: u32, k: usize) -> Vec<Fp> {
    fields
        .chunks(k)
        .map(|f| {
            let v = f
                .iter()
                .enumerate()
                .fold(0u64, |a, (i, x)| a | x.to_u64() << (w as usize * i));
            Fp::from_u64(v)
        })
        .collect()
}

/// `Σ_i α^i·z_i`.
fn horner(z: &[i64], alpha: Fp2) -> Fp2 {
    z.iter()
        .rev()
        .fold(Fp2::ZERO, |acc, &x| acc * alpha + Fp2::from(fp(x)))
}

/// The transcript's state before the lanes, after their frame, and after
/// them: what `TERMINAL` hands the walk.
fn states(lanes: &[Fp]) -> (Saved<Fp2>, Saved<Fp2>) {
    Native::new(Tape::default())
        .call("TERMINAL", ADVICE_ORIGIN, |b| {
            let mut sp = b.fresh();
            let count = Fp::from_u64(lanes.len() as u64);
            b.begin(&mut sp, PCS_MESSAGE, Lane::Const(count));
            let start = b.save(sp);
            let mut sp = b.restore(&start);
            let xs: Vec<Lane<Fp2>> = lanes.iter().map(|&x| Lane::Const(x)).collect();
            b.absorb(&mut sp, &xs);
            (start, b.save(sp))
        })
        .expect("the transcript asserts nothing")
}

impl Case {
    fn new(seed: u64, m: usize, (w, centre): (u32, u64)) -> Case {
        let k = per_lane(w);
        assert_eq!(64 - (2 * centre).leading_zeros(), w, "2Z has w bits");
        let mut rng = Rng::new(seed);
        let n_z = CHUNK * m;
        let z: Vec<i64> = (0..n_z)
            .map(|_| (rng.next_u64() % (2 * centre + 1)) as i64 - centre as i64)
            .collect();
        let count = n_z.div_ceil(k);
        let mut fields: Vec<Fp> = z
            .iter()
            .map(|&x| Fp::from_u64((x + centre as i64) as u64))
            .collect();
        fields.resize(count * k, Fp::ZERO);
        let lanes = recompose(&fields, w, k);
        let (start, after) = states(&lanes);

        let alpha = fp2(&mut rng);
        let log_m = m.trailing_zeros() as usize;
        let points: [[Fp2; BITS]; FORMS] = core::array::from_fn(|_| {
            core::array::from_fn(|j| if j < log_m { fp2(&mut rng) } else { Fp2::ZERO })
        });
        let za: Vec<Fp2> = z.chunks(CHUNK).map(|c| horner(c, alpha)).collect();
        let sums: Vec<Fp2> = points
            .iter()
            .map(|p| {
                let e = poly::eq_table(&p[..log_m]);
                e.iter().zip(&za).fold(Fp2::ZERO, |a, (&x, &y)| a + x * y)
            })
            .collect();
        let norm: u64 = z.iter().map(|&x| (x * x) as u64).sum();
        let (plus, minus, scale) = (fp2(&mut rng), fp2(&mut rng), fp2(&mut rng));
        let deferred = Deferred {
            after: after.lanes,
            s_max: base(norm + 5),
            images: Fp2::ZERO,
            partials: plus * sums[0] + minus * sums[1],
            plus,
            minus,
            evaluation: Fp2::ZERO,
            fin: scale * sums[2],
            scale,
            merge: Fp2::ZERO,
            claim: Claim {
                rho: (0..pcs_verify::SETUP_VARS).map(|_| fp2(&mut rng)).collect(),
                s: fp2(&mut rng),
            },
        };
        let start = Walk {
            chunk: Fp2::ZERO,
            sponge: core::array::from_fn(|j| match j {
                0 => base(start.absorbed.into()),
                _ => start.lanes[j - 1],
            }),
            alpha,
            centre: base(centre),
            points,
            sums: [Fp2::ZERO; FORMS],
            norm: Fp2::ZERO,
            deferred: [Fp2::ZERO; 8],
        };
        let mut case = Case {
            w,
            centre,
            k,
            m,
            z,
            lanes,
            fields,
            start,
            deferred,
        };
        case.reseal();
        case
    }

    /// The walk's state holds the deferred checks' seal, as `TERMINAL` seals
    /// them.
    fn reseal(&mut self) {
        let d = verifier_core::seal(seal::BATCH, &native_lanes(&self.deferred.lanes()));
        self.start.deferred = d.map(Fp2::from);
    }

    /// Field `t`'s lane recomposed from the fields: a lane and its fields
    /// moved alike.
    fn relane(&mut self, t: usize) {
        let (w, k) = (self.w, self.k);
        let j = t / k;
        self.lanes[j] = recompose(&self.fields[k * j..k * (j + 1)], w, k)[0];
    }

    /// The fields are the walk's data: hints, below [`SPLIT_BITS`].
    fn hinted(&self) -> bool {
        self.w < SPLIT_BITS
    }

    /// The lanes from `at` on, `n` of them, and their fields if hinted.
    fn data(&self, at: usize, n: usize) -> Vec<Fp> {
        let k = self.k;
        let mut data = self.lanes[at..at + n].to_vec();
        if self.hinted() {
            data.extend_from_slice(&self.fields[k * at..k * (at + n)]);
        }
        data
    }

    fn norm(&self) -> u64 {
        self.z.iter().map(|&x| (x * x) as u64).sum()
    }

    /// The walk, a call a piece, then its end: the end's claim or the first
    /// refusal's class.
    fn run(&self) -> Result<Claim<Fp2>, VerifyError> {
        let (bits, k) = (self.w, self.k);
        let (bulk, r) = pieces(self.m, k);
        let mut walk = self.start.clone();
        let mut at = 0;
        for &n in &bulk {
            let mut data = native_lanes(&walk.lanes());
            data.extend(self.data(at, n));
            walk = call(&data, |b, cur| {
                let mut w = Walk::load(b, cur);
                piece(b, bits, n, &mut w, cur);
                w
            })?;
            at += n;
        }
        let n = last_lanes(k, r);
        let mut data = native_lanes(&walk.lanes());
        data.extend(native_lanes(&self.deferred.lanes()));
        data.extend(self.data(at, n));
        assert_eq!(at + n, self.lanes.len(), "the walk reads every lane");
        call(&data, |b, cur| {
            let mut w = Walk::load(b, cur);
            end(b, bits, r, &mut w, cur)
        })
    }
}

/// One call over `data` at `ADVICE_ORIGIN`.
fn call<T>(
    data: &[Fp],
    body: impl FnOnce(&mut Native, &mut Cursor) -> T,
) -> Result<T, VerifyError> {
    let mut n = Native::new(Tape::default());
    n.tape_mut().advice = data.iter().flat_map(|x| x.to_u64().to_le_bytes()).collect();
    n.call("walk", ADVICE_ORIGIN, |b| body(b, &mut Cursor(0)))
        .map_err(|f| f.class)
}

/// `m` of 1, 3, 8, 64 and 128 chunks; at three fields a lane: no bulk, a
/// tail of two fields; one bulk piece and no end lane; one bulk piece and a
/// tail of one; six bulk pieces; a piece of each size.
const MS: [usize; 5] = [1, 3, 8, 64, 128];

#[test]
fn the_walks_pieces_cover_every_lane_and_chunk() {
    for j in 0..=12 {
        let m = 1usize << j;
        for k in 1..CHUNK {
            let (bulk, r) = pieces(m, k);
            assert!(bulk.iter().all(|n| PIECES.contains(n)));
            assert!(bulk.windows(2).all(|w| w[0] >= w[1]), "largest first");
            let lanes: usize = bulk.iter().sum::<usize>() + last_lanes(k, r);
            assert_eq!(lanes, (CHUNK * m).div_ceil(k), "m {m}, k {k}: every lane");
            let chunks: usize = bulk.iter().map(|n| k * n / CHUNK).sum::<usize>() + r;
            assert_eq!(chunks, m, "m {m}, k {k}: every chunk");
            assert!(r < k && last_lanes(k, r) < CHUNK);
        }
    }
}

#[test]
fn an_honest_response_walks_to_the_merged_claim() {
    for field in FIELDS {
        for (i, m) in MS.into_iter().enumerate() {
            let c = Case::new(i as u64 + 1, m, field);
            assert_eq!(
                c.run(),
                Ok(c.deferred.claim.clone()),
                "w {}, m {m}: the walk accepts",
                c.w
            );
        }
    }
}

/// An edit of a case.
type Edit = Box<dyn Fn(&mut Case)>;

/// Every refusal of the walk, each alone, with its class.
fn edits(c: &Case) -> Vec<(&'static str, Edit, VerifyError)> {
    let twice = 2 * c.centre;
    let (w, k) = (c.w, c.k);
    let n_z = CHUNK * c.m;
    let tail = c.fields.len() - n_z;
    let mut out: Vec<(&'static str, Edit, VerifyError)> = vec![
        (
            "a lane with a bit past its fields",
            Box::new(move |c| {
                c.lanes[0] = Fp::from_u64(c.lanes[0].to_u64() | 1 << (w as usize * k));
            }),
            LANE,
        ),
        (
            "a lane and its field moved alike",
            Box::new(|c| {
                let f = c.fields[4].to_u64();
                c.fields[4] = Fp::from_u64(if f > 0 { f - 1 } else { f + 1 });
                c.relane(4);
            }),
            LANES,
        ),
        (
            "a field above 2Z",
            Box::new(move |c| {
                c.fields[7] = Fp::from_u64(twice + 1);
                c.relane(7);
            }),
            FIELD,
        ),
        // A hinted field of `p − 1` recomposes to its lane in the field, and
        // is refused as a field; the lane it makes is past its fields, and
        // `SPLIT` refuses it so: `pack_lanes` makes no such lane.
        (
            "a field below 0",
            Box::new(move |c| {
                let t = n_z - 1;
                c.fields[t] = -Fp::ONE;
                let j = t / k;
                c.lanes[j] = c.fields[k * j..k * (j + 1)]
                    .iter()
                    .enumerate()
                    .fold(Fp::ZERO, |a, (i, &x)| {
                        a + x * Fp::from_u64(1 << (w as usize * i))
                    });
            }),
            if c.hinted() { FIELD } else { LANE },
        ),
        (
            "S_max below the norm",
            Box::new(|c| {
                c.deferred.s_max = base(c.norm() - 1);
                c.reseal();
            }),
            BOUND,
        ),
        (
            "(159)",
            Box::new(|c| {
                c.deferred.images = Fp2::ONE;
                c.reseal();
            }),
            IMAGES,
        ),
        (
            "(160)",
            Box::new(|c| {
                c.deferred.partials += Fp2::ONE;
                c.reseal();
            }),
            PARTIALS,
        ),
        (
            "(161)",
            Box::new(|c| {
                c.deferred.evaluation = Fp2::ONE;
                c.reseal();
            }),
            EVALUATION,
        ),
        (
            "the scan",
            Box::new(|c| {
                c.deferred.fin += Fp2::ONE;
                c.reseal();
            }),
            SCAN,
        ),
        (
            "the merge",
            Box::new(|c| {
                c.deferred.merge = Fp2::ONE;
                c.reseal();
            }),
            MERGE,
        ),
        (
            "the deferred checks not their seal",
            Box::new(|c| c.deferred.images = Fp2::ONE),
            frame::BLOB,
        ),
        (
            "the walk's sponge at another position",
            Box::new(|c| c.start.sponge[0] = base(u64::from(AT) + 1)),
            frame::ORDER,
        ),
        (
            "(159) and the scan: (159) first",
            Box::new(|c| {
                c.deferred.images = Fp2::ONE;
                c.deferred.fin += Fp2::ONE;
                c.reseal();
            }),
            IMAGES,
        ),
        (
            "a field above 2Z and (159): the response first",
            Box::new(move |c| {
                c.fields[7] = Fp::from_u64(twice + 1);
                c.relane(7);
                c.deferred.images = Fp2::ONE;
                c.reseal();
            }),
            FIELD,
        ),
    ];
    if c.hinted() {
        out.push((
            "a hinted field not its lane's",
            Box::new(|c| c.fields[4] += Fp::ONE),
            LANE,
        ));
    }
    if tail > 0 {
        out.push((
            "a nonzero tail",
            Box::new(|c| {
                let last = c.fields.len() - 1;
                c.fields[last] = Fp::ONE;
                c.relane(last);
            }),
            TAIL,
        ));
    }
    out
}

#[test]
fn every_refusal_of_the_walk_has_verifys_class_in_its_order() {
    for field in FIELDS {
        for (i, m) in MS.into_iter().enumerate() {
            let honest = Case::new(10 + i as u64, m, field);
            for (what, edit, class) in edits(&honest) {
                let mut c = honest.clone();
                edit(&mut c);
                assert_eq!(c.run(), Err(class), "w {}, m {m}: {what}", c.w);
            }
        }
    }
}
