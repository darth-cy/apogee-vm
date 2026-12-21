//! Akita-G's fold challenges in check form (`pcs_verify::sample` under
//! P2BN254; `docs/spec/recursion.md` §6.7). Coordinate `i`'s `y` is lane 0
//! of a permutation of the fold's root, nonce and `i`; its member, unranked
//! natively from `y`'s value, is a hint on the data tape, held to `y` by its
//! index — each rank by falling factorials, `y = q·|C_0| + index` and
//! `q < K_r` — and spread to its dense coefficients, each plus 2, which
//! `c(α)` reads against `α`'s powers.

use field::{Fp, Fp2, Fr};
use pcs_verify::sample::{binomial, Family, Shell, CHALLENGE_DOMAIN, U192};

use super::{bitlen, fr, pow2, Op, Ops, Wire, FR, X, ZERO};
use crate::builder::Builder;

/// `α^0 … α^{dim−1}` of a family at one base, and their sum.
#[derive(Clone, Debug)]
pub struct Powers {
    pub(super) family: Family,
    pows: Vec<X>,
    sum: X,
}

/// `x⁻¹` in `Fr`, `x ≠ 0`: `x^(r−2)`.
fn inverse(x: Fr) -> Fr {
    let e = (Fr::ZERO - fr(2)).to_canonical();
    (0..256)
        .rev()
        .fold(fr(1), |acc, i| match e[i / 64] >> (i % 64) & 1 {
            1 => acc * acc * x,
            _ => acc * acc,
        })
}

fn wide(x: U192) -> Fr {
    Fr::from_canonical([x.0[0], x.0[1], x.0[2], 0]).expect("below 2^192 < r")
}

impl Ops {
    pub(super) fn powers(&mut self, family: Family, alpha: X) -> Powers {
        // The base reduced once, below `2^64`, as every power is a product by
        // it: a fold's `α` arrives reduced, but a packing level's ladder base
        // `α^stride` near `2^130`, and each power would be reduced from near
        // `2^195` rather than `2^130`.
        let alpha = self.reduce(alpha);
        let mut pows = vec![self.one()];
        for j in 1..family.dim {
            let x = self.mul(pows[j - 1], alpha);
            // Each power reduced once, here, below `2^64`: every block's
            // `c(α)` takes it times a coefficient below `2^3`, and the
            // `LIN` holds those products whole. A power left wide would
            // carry its products past the `LIN`'s budget, each reduced on
            // its own, every block again.
            let x = self.reduce(x);
            pows.push(x);
        }
        let sum = self.dot(&vec![Fp::ONE; family.dim], &pows);
        Powers { family, pows, sum }
    }

    /// `Σ_j (e_j − 2)·α^j`, at `p`'s base, of the member whose dense
    /// coefficients plus 2 are `e`.
    pub(super) fn at_powers(&mut self, e: &[Wire], p: &Powers) -> X {
        let mut terms = Vec::with_capacity(e.len());
        for (&e, a) in e.iter().zip(&p.pows) {
            terms.push(X([self.mul_w(e, a.0[0]), self.mul_w(e, a.0[1])]));
        }
        let s = self.dot(&vec![Fp::ONE; terms.len()], &terms);
        let two = self.constant(Fp2::from(Fp::from_u64(2)));
        let t = self.mul(two, p.sum);
        self.sub(s, t)
    }

    /// Coordinate `i`'s member at a fold's `root` and `nonce` in `f`
    /// (`Shell::coordinate`), its dense coefficients each plus 2, below
    /// `2^3`: the member `y mod |C_0|` names, its positions, twos and signs
    /// on the data tape bit by bit, then its dense positions, negatives and
    /// twos, each held to the sparse ones by the sum of their powers of two.
    /// A coordinate that refuses the nonce has no `q < K_r`, and the list
    /// refuses.
    pub(crate) fn member(&mut self, root: X, nonce: X, i: u32, f: Family) -> Vec<Wire> {
        let key = (root.0[0], root.0[1], nonce.0[0], i);
        if let Some(e) = self.members.get(&key) {
            return e.clone();
        }
        let [c0, c1] = root.0.map(|c| self.canonical(c));
        let n = self.base_of(nonce);
        let n = self.canonical(n);
        let x = self.fr_lin(&[(c0, fr(1)), (c1, pow2(64)), (n, pow2(128))]);
        let (iw, dom) = (
            self.konst(fr(i.into())),
            self.konst(fr(CHALLENGE_DOMAIN.into())),
        );
        let y = self.emit(Op::Perm(x, iw, dom), u32::from(FR), false)[0];
        let shell = Shell::new(f);
        let (q, index) = shell.div_wide(self.solve(y).to_canonical());
        let m = shell.unrank(index);
        let (s, dim) = (f.s(), f.dim);
        let bits = |o: &mut Ops, xs: &mut dyn Iterator<Item = bool>| -> Vec<Wire> {
            xs.map(|b| o.tape_small(b.into(), 1)).collect()
        };

        // index = 2^s·(C(s, twos)·r_S + r_T) + signs = y − q·|C_0|, q < K_r.
        let q = [0, 1].map(|j| self.tape_small(q.0[j], 64));
        let (r_s, ps) = self.combination(&m.support, dim);
        let (r_t, pt) = self.combination(&m.twos, s);
        let sg = bits(self, &mut (0..s).map(|k| m.signs >> k & 1 == 1));
        let tk = match f.twos {
            0 => Vec::new(),
            _ => bits(self, &mut (0..s as u32).map(|k| m.twos.contains(&k))),
        };
        let signs = self.binary(&sg);
        let places = fr(binomial(s, f.twos).expect("a family's ranks are below 2^128"));
        let shift = pow2(s as u32);
        let index = self.fr_lin(&[(r_s, shift * places), (r_t, shift), (signs, fr(1))]);
        let qv = self.fr_lin(&[(q[0], fr(1)), (q[1], pow2(64))]);
        let y2 = self.fr_lin(&[(qv, wide(shell.size())), (index, fr(1))]);
        self.check(Op::Equal(y, y2));
        let top = wide(shell.k_r()) - fr(1);
        let kw = self.konst(top);
        let d = self.push(Op::Sub(kw, qv), u32::from(FR), false);
        self.check(Op::Range(d, bitlen(top)));

        // The dense positions, negatives and twos: Σ_j b_j·2^j each, held to
        // Σ_k 2^{c_k} over the positions, the negative ones and the twos.
        let mut dense = [(); 3].map(|_| vec![false; dim]);
        for (k, &c) in m.support.iter().enumerate() {
            let c = c as usize;
            dense[0][c] = true;
            dense[1][c] = m.signs >> k & 1 == 1;
            dense[2][c] = m.twos.contains(&(k as u32));
        }
        let planes = match f.twos {
            0 => 2,
            _ => 3,
        };
        let dense: Vec<Vec<Wire>> = (dense.iter().take(planes))
            .map(|d| bits(self, &mut d.iter().copied()))
            .collect();
        let neg: Vec<Wire> = sg
            .iter()
            .zip(&ps)
            .map(|(&b, &p)| self.times(b, p))
            .collect();
        let two: Vec<Wire> = tk
            .iter()
            .zip(&ps)
            .map(|(&b, &p)| self.times(b, p))
            .collect();
        let sparse = [&ps, &neg, &two];
        for (d, sp) in dense.iter().zip(sparse).chain([(&tk, &pt)]) {
            let (a, b) = (self.binary(d), self.binary_sum(sp));
            self.check(Op::Equal(a, b));
        }

        // e_j = 2 + nz_j + two_j − 2·neg_j·(1 + two_j).
        let k2 = self.konst(fr(2));
        let e: Vec<Wire> = (0..dim)
            .map(|j| {
                let mut a = self.push(Op::Add(dense[0][j], k2), u32::from(FR), false);
                let mut m = dense[1][j];
                if planes == 3 {
                    a = self.push(Op::Add(a, dense[2][j]), u32::from(FR), false);
                    let t = self.times(m, dense[2][j]);
                    m = self.push(Op::Add(m, t), u32::from(FR), false);
                }
                let mm = self.push(Op::Add(m, m), u32::from(FR), false);
                self.push(Op::Sub(a, mm), 3, true)
            })
            .collect();
        self.members.insert(key, e.clone());
        e
    }

    /// `cs`, increasing below `n`, on the data tape a bit at a time: their
    /// rank `Σ_k C(c_k, k + 1)`, each binomial `c(c − 1)…(c − k)/(k + 1)!`,
    /// and each `2^{c_k} = Π_t (1 + b_t·(2^{2^t} − 1))`.
    fn combination(&mut self, cs: &[u32], n: usize) -> (Wire, Vec<Wire>) {
        let nb = usize::BITS - (n - 1).leading_zeros();
        let one = self.konst(fr(1));
        let (mut ranks, mut pows, mut prev, mut fact) = (Vec::new(), Vec::new(), None, fr(1));
        for (k, &c) in cs.iter().enumerate() {
            let bits: Vec<Wire> = (0..nb)
                .map(|t| self.tape_small(u64::from(c >> t & 1), 1))
                .collect();
            let c = self.binary(&bits);
            if let Some(p) = prev {
                let p1 = self.push(Op::Add(p, one), u32::from(FR), false);
                let d = self.push(Op::Sub(c, p1), u32::from(FR), false);
                self.check(Op::Range(d, nb));
            }
            prev = Some(c);
            let mut pw = self.push(Op::Add(bits[0], one), u32::from(FR), false);
            for (t, &b) in bits.iter().enumerate().skip(1) {
                let k = self.konst(pow2(1 << t) - fr(1));
                let f = self.times(b, k);
                let f = self.push(Op::Add(f, one), u32::from(FR), false);
                pw = self.times(pw, f);
            }
            pows.push(pw);
            fact = fact * fr(k as u128 + 1);
            let mut ff = c;
            for t in 1..=k {
                let kt = self.konst(fr(t as u128));
                let d = self.push(Op::Sub(c, kt), u32::from(FR), false);
                ff = self.times(ff, d);
            }
            ranks.push((ff, inverse(fact)));
        }
        if let (Some(p), true) = (prev, n < 1 << nb) {
            let kw = self.konst(fr(n as u128 - 1));
            let d = self.push(Op::Sub(kw, p), u32::from(FR), false);
            self.check(Op::Range(d, nb));
        }
        (self.fr_lin(&ranks), pows)
    }

    /// `a·b` in `Fr`.
    fn times(&mut self, a: Wire, b: Wire) -> Wire {
        self.push(Op::Mul(a, b), u32::from(FR), false)
    }

    /// `Σ_j b_j·2^j`.
    fn binary(&mut self, bits: &[Wire]) -> Wire {
        let terms: Vec<(Wire, Fr)> = (bits.iter().enumerate())
            .map(|(j, &b)| (b, pow2(j as u32)))
            .collect();
        self.fr_lin(&terms)
    }

    /// `Σ_j x_j` in `Fr`.
    fn binary_sum(&mut self, xs: &[Wire]) -> Wire {
        let terms: Vec<(Wire, Fr)> = xs.iter().map(|&x| (x, fr(1))).collect();
        match terms.len() {
            0 => ZERO,
            _ => self.fr_lin(&terms),
        }
    }
}
