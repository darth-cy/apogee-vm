//! The builder's native back end (`docs/spec/recursion.md` §6.1, §6.2) held
//! to what it mirrors: each op to field arithmetic and RX's integer rules
//! (rx.md §2.2), its sponges to `transcript::Transcript` on scripted
//! transcripts, a message in pieces over calls to one message, a folding
//! challenge's value to `pcs_verify`'s sampler and `ring::Sparse::eval`,
//! the ledger to its seal, and a false assertion to its class.

use constants::guest_memory::ADVICE_ORIGIN;
use field::{Fp, Fp2, A64_C5};
use pcs_verify::params::{FAMILY_128, FAMILY_64};
use pcs_verify::ring::powers;
use pcs_verify::sample::Shell;
use recursion::native::chal_value;
use recursion::{At, Builder, Fail, Lane, Ledger, Native, Tape};
use test_support::Rng;
use transcript::{Suite, Transcript};
use verifier_core::VerifyError;

/// The class the tests' assertions name, where any would do.
const CLASS: VerifyError = VerifyError::Constraint { layer: 7 };

/// `pcs-verify`'s known answers for the whole-shell sampler.
const SHELL_VECTORS: &str = include_str!("../../pcs-verify/tests/vectors/shell.txt");

fn fp(rng: &mut Rng) -> Fp {
    Fp::from_u64(rng.next_u64())
}

fn fp2(rng: &mut Rng) -> Fp2 {
    Fp2 {
        c0: fp(rng),
        c1: fp(rng),
    }
}

fn base(x: u64) -> Fp2 {
    Fp2::from(Fp::from_u64(x))
}

/// Lanes as the advice holds them, 8 bytes each, little-endian.
fn bytes(lanes: &[Fp]) -> Vec<u8> {
    lanes
        .iter()
        .flat_map(|x| x.to_u64().to_le_bytes())
        .collect()
}

/// `body` as one call with `dp` at the advice's start, which must accept.
fn accept<T>(advice: Vec<u8>, body: impl FnOnce(&mut Native) -> T) -> T {
    Native::new(Tape::new(advice))
        .call("test", ADVICE_ORIGIN, body)
        .expect("the call accepts")
}

/// `body` as one call named `refused`, `dp` at the advice's start, which
/// must fail.
fn refuse(advice: Vec<u8>, body: impl FnOnce(&mut Native)) -> Fail {
    Native::new(Tape::new(advice))
        .call("refused", ADVICE_ORIGIN, body)
        .expect_err("the call refuses")
}

fn failed(class: VerifyError, op: u64) -> Fail {
    Fail {
        class,
        program: "refused".to_string(),
        op,
    }
}

fn malformed(fail: &Fail) -> bool {
    matches!(fail.class, VerifyError::Malformed(_))
}

// ---------------------------------------------------------------------------
// Values (rx.md §2.2)
// ---------------------------------------------------------------------------

#[test]
fn each_op_is_its_field_arithmetic() {
    let mut rng = Rng::new(1);
    for _ in 0..64 {
        let (a, b, c) = (fp2(&mut rng), fp2(&mut rng), fp2(&mut rng));
        let got = accept(Vec::new(), |n| {
            let (x, y, z) = (n.constant(a), n.constant(b), n.constant(c));
            let inv = n.inv(x, CLASS);
            let d = n.sub(z, z);
            [
                x,
                n.add(x, y),
                n.sub(x, y),
                n.mul(x, y),
                n.muladd(x, y, z),
                n.mul(x, inv),
                n.assert_eq(y, y, CLASS),
                n.assert_zero(d, CLASS),
            ]
        });
        assert_eq!(
            got,
            [a, a + b, a - b, a * b, a * b + c, Fp2::ONE, b, Fp2::ZERO]
        );
    }
}

#[test]
fn range_split_and_read_are_their_integer_rules() {
    let mut rng = Rng::new(2);
    for bits in 16..=32u32 {
        let below = rng.next_u64() % (1 << bits);
        let x = rng.next_u64() % A64_C5;
        let got = accept(Vec::new(), |n| {
            let v = n.base(below);
            let a = n.base(x);
            let hi = n.split(a, bits, CLASS);
            [n.range(v, bits, CLASS), hi, n.low(a, hi, bits)]
        });
        assert_eq!(
            got,
            [base(below), base(x >> bits), base(x & ((1 << bits) - 1))]
        );

        // `2^bits`, and a value that is not a base value, are out of range.
        for v in [
            base(1 << bits),
            Fp2 {
                c0: Fp::ZERO,
                c1: Fp::ONE,
            },
        ] {
            let fail = refuse(Vec::new(), |n| {
                let v = n.constant(v);
                n.range(v, bits, CLASS);
            });
            assert_eq!(fail, failed(CLASS, 1), "{bits} bits");
        }
    }

    let xs: Vec<Fp2> = (0..10).map(|_| fp2(&mut rng)).collect();
    let got = accept(Vec::new(), |n| {
        let vs: Vec<_> = xs.iter().map(|&x| n.constant(x)).collect();
        let block = n.block(&vs);
        (0..10u64)
            .map(|i| {
                let i = n.base(i);
                n.read(&block, i, CLASS)
            })
            .collect::<Vec<_>>()
    });
    assert_eq!(got, xs);
}

#[test]
fn bound_composes_every_width_from_1_to_63_bits() {
    for bits in 1..=63u32 {
        let top = 1u64 << bits;
        for x in [0, 1, top - 1] {
            accept(Vec::new(), |n| {
                let v = n.base(x);
                n.bound(v, bits, CLASS);
            });
        }
        // The last op is the failing one: `RANGE` itself, or a `RANGE` of the
        // scaled value or of `SPLIT`'s high part.
        let fail = refuse(Vec::new(), |n| {
            let v = n.base(top);
            n.bound(v, bits, CLASS);
        });
        assert_eq!(fail.class, CLASS, "{bits} bits");
    }
}

#[test]
fn a_false_assertion_fails_with_its_class_program_and_op() {
    // Ops 0 and 1 define the operands; op 2 is the assertion.
    let fail = refuse(Vec::new(), |n| {
        let (a, b) = (n.one(), n.base(2));
        n.assert_eq(a, b, CLASS);
    });
    assert_eq!(fail, failed(CLASS, 2));

    let lookup = VerifyError::Lookup { channel: 3 };
    let fail = refuse(Vec::new(), |n| {
        let a = n.one();
        n.assert_zero(a, lookup);
    });
    assert_eq!(fail, failed(lookup, 1));

    let memory = VerifyError::MemoryArgument("a zero has no inverse");
    let fail = refuse(Vec::new(), |n| {
        let z = n.zero();
        n.inv(z, memory);
    });
    assert_eq!(fail, failed(memory, 1));

    let statement = VerifyError::Statement("a split of an extension value");
    let fail = refuse(Vec::new(), |n| {
        let x = n.constant(Fp2 {
            c0: Fp::ONE,
            c1: Fp::ONE,
        });
        n.split(x, 16, statement);
    });
    assert_eq!(fail, failed(statement, 1));

    let opening = VerifyError::Opening("an index past its block");
    let fail = refuse(Vec::new(), |n| {
        let x = n.one();
        let block = n.block(&[x, x]);
        let i = n.base(2);
        n.read(&block, i, opening);
    });
    assert_eq!(fail, failed(opening, 3));

    // The first false assertion is the call's, whatever follows it.
    let fail = refuse(Vec::new(), |n| {
        let (a, b) = (n.one(), n.zero());
        n.assert_zero(a, lookup);
        n.assert_eq(a, b, CLASS);
    });
    assert_eq!(fail, failed(lookup, 2));
}

// ---------------------------------------------------------------------------
// RAM (rx.md §2.3, §2.5; recursion.md §2.4)
// ---------------------------------------------------------------------------

#[test]
fn loads_read_the_advice_at_dp_and_ram_at_absolute_addresses() {
    let lanes = [5, 6, 7, 8, A64_C5 - 1].map(Fp::from_u64);
    let mut n = Native::new(Tape::new(bytes(&lanes)));
    n.poke_lane(0x2000, Fp::from_u64(99));
    let got = n
        .call("loads", ADVICE_ORIGIN + 8, |n| {
            (
                n.load(At::Dp(0), 2),
                n.load_ext(At::Dp(16), 1),
                n.load(At::Abs(0x2000), 1),
                n.hint(At::Abs(0x3000), 1),
                n.load(At::Abs(ADVICE_ORIGIN), 1),
            )
        })
        .expect("the call accepts");
    let ext = Fp2 {
        c0: Fp::from_u64(8),
        c1: Fp::MINUS_ONE,
    };
    assert_eq!(
        got,
        (
            vec![base(6), base(7)],
            vec![ext],
            vec![base(99)],
            vec![Fp2::ZERO],
            vec![base(5)],
        )
    );
}

#[test]
fn a_refused_call_stores_nothing_and_the_next_starts_clean() {
    let mut n = Native::new(Tape::default());
    let first = n.call("first", ADVICE_ORIGIN, |n| {
        let x = n.base(42);
        n.store(0x2000, &[x]);
        n.assert_zero(x, CLASS);
    });
    assert_eq!(
        first,
        Err(Fail {
            class: CLASS,
            program: "first".to_string(),
            op: 2,
        })
    );
    assert_eq!(n.peek_lane(0x2000), 0);

    n.call("second", ADVICE_ORIGIN, |n| {
        let x = n.base(42);
        let y = n.base(A64_C5 - 1);
        n.store(0x2000, &[x, y]);
    })
    .expect("the call accepts");
    assert_eq!(n.peek_lane(0x2000), 42);
    assert_eq!(n.peek_lane(0x2008), A64_C5 - 1);
}

#[test]
fn a_lane_no_rx_call_could_read_is_malformed() {
    // A lane at or above `p`, loaded or absorbed where it lies.
    assert!(malformed(&refuse(A64_C5.to_le_bytes().to_vec(), |n| {
        n.load(At::Dp(0), 1);
    })));
    assert!(malformed(&refuse(u64::MAX.to_le_bytes().to_vec(), |n| {
        let mut sp = n.fresh();
        n.absorb_ram(&mut sp, At::Dp(0), 1);
    })));
    // A lane past the advice, and one at no word's address.
    assert!(malformed(&refuse(vec![0; 12], |n| {
        n.load(At::Dp(8), 1);
    })));
    assert!(malformed(&refuse(vec![0; 16], |n| {
        n.load(At::Dp(2), 1);
    })));
    // A word a call touches twice: loaded, then absorbed.
    assert!(malformed(&refuse(vec![0; 16], |n| {
        n.load(At::Dp(0), 1);
        let mut sp = n.fresh();
        n.absorb_ram(&mut sp, At::Dp(0), 1);
    })));
    // A value absorbed as a lane that is not a base value.
    assert!(malformed(&refuse(Vec::new(), |n| {
        let x = n.constant(Fp2 {
            c0: Fp::ZERO,
            c1: Fp::ONE,
        });
        let mut sp = n.fresh();
        n.absorb(&mut sp, &[Lane::Base(x)]);
    })));
}

// ---------------------------------------------------------------------------
// Sponges (rx.md §2.3; transcript.md §2, §3)
// ---------------------------------------------------------------------------

/// One step of a scripted transcript.
enum Step {
    Scalars(u64, Vec<Fp>),
    Ext(u64, Vec<Fp2>),
    /// Lanes absorbed where they lie, at a byte offset of the advice.
    Ram(u64, u32, Vec<Fp>),
    /// The same, and loaded as values.
    Load(u64, u32, Vec<Fp>),
    /// `Fp2` values absorbed where their lanes lie, and loaded.
    LoadExt(u64, u32, Vec<Fp2>),
    Challenge(u64),
}

/// `len` random steps and the advice their RAM steps read. A payload is 0
/// to 18 lanes, so messages begin and end anywhere in the rate.
fn script(rng: &mut Rng, len: usize) -> (Vec<Step>, Vec<u8>) {
    let mut advice = Vec::new();
    let mut steps = Vec::new();
    for _ in 0..len {
        let tag = 1 + rng.next_u64() % 41;
        let n = (rng.next_u64() % 19) as usize;
        let at = advice.len() as u32;
        let step = match rng.next_u64() % 6 {
            0 => Step::Scalars(tag, (0..n).map(|_| fp(rng)).collect()),
            1 => Step::Ext(tag, (0..n).map(|_| fp2(rng)).collect()),
            2 | 3 => {
                let xs: Vec<Fp> = (0..n).map(|_| fp(rng)).collect();
                advice.extend(bytes(&xs));
                if steps.len() % 2 == 0 {
                    Step::Ram(tag, at, xs)
                } else {
                    Step::Load(tag, at, xs)
                }
            }
            4 => {
                let xs: Vec<Fp2> = (0..n).map(|_| fp2(rng)).collect();
                let lanes: Vec<Fp> = xs.iter().flat_map(|x| [x.c0, x.c1]).collect();
                advice.extend(bytes(&lanes));
                Step::LoadExt(tag, at, xs)
            }
            _ => Step::Challenge(tag),
        };
        steps.push(step);
    }
    (steps, advice)
}

#[test]
fn scripted_sponges_draw_the_transcripts_challenges_and_digest() {
    let mut rng = Rng::new(3);
    for _ in 0..16 {
        let (steps, advice) = script(&mut rng, 24);

        let mut t = Transcript::new();
        let mut want = Vec::new();
        for step in &steps {
            match step {
                Step::Scalars(tag, xs) | Step::Ram(tag, _, xs) | Step::Load(tag, _, xs) => {
                    t.append_scalars(*tag, xs)
                }
                Step::Ext(tag, xs) | Step::LoadExt(tag, _, xs) => t.append_ext(*tag, xs),
                Step::Challenge(tag) => want.push(t.challenge(*tag)),
            }
        }
        let want_digest = t.digest().map(Fp2::from);

        let (got, digest) = accept(advice, |n| {
            let mut sp = n.fresh();
            let mut got = Vec::new();
            for step in &steps {
                match step {
                    Step::Scalars(tag, xs) => {
                        let vs: Vec<_> = xs.iter().map(|&x| n.constant(Fp2::from(x))).collect();
                        n.append_scalars(&mut sp, *tag, &vs);
                    }
                    Step::Ext(tag, xs) => {
                        let vs: Vec<_> = xs.iter().map(|&x| n.constant(x)).collect();
                        n.append_ext(&mut sp, *tag, &vs);
                    }
                    Step::Ram(tag, at, xs) => n.append_ram(&mut sp, *tag, At::Dp(*at), xs.len()),
                    Step::Load(tag, at, xs) => {
                        let vs = n.append_load(&mut sp, *tag, At::Dp(*at), xs.len());
                        assert_eq!(vs, xs.iter().map(|&x| Fp2::from(x)).collect::<Vec<_>>());
                    }
                    Step::LoadExt(tag, at, xs) => {
                        let vs = n.append_load_ext(&mut sp, *tag, At::Dp(*at), xs.len());
                        assert_eq!(&vs, xs);
                    }
                    Step::Challenge(tag) => got.push(n.challenge(&mut sp, *tag)),
                }
            }
            (got, n.digest(sp))
        });
        assert_eq!(got, want);
        assert_eq!(digest, want_digest);
    }
}

#[test]
fn a_message_absorbed_in_pieces_over_calls_is_one_message() {
    const LEAD: u64 = 25;
    const TAG: u64 = 26;
    const DRAW: u64 = 29;
    let mut rng = Rng::new(4);
    for len in [0usize, 1, 7, 8, 9, 16, 17, 40] {
        for width in [1usize, 3, 8, 11] {
            // A message before, so the pieces start anywhere in the rate.
            let lead: Vec<Fp> = (0..rng.next_u64() % 9).map(|_| fp(&mut rng)).collect();
            let xs: Vec<Fp> = (0..len).map(|_| fp(&mut rng)).collect();
            let mut t = Transcript::new();
            t.append_scalars(LEAD, &lead);
            t.append_scalars(TAG, &xs);
            let want = t.challenge(DRAW);

            // The walk: a call opens the message, its length a value, and
            // saves the sponge; one call a piece restores it, from values or
            // from the advice, absorbs the piece, from values, where it lies
            // or loaded, and saves it; a last call draws.
            let mut n = Native::new(Tape::default());
            let mut saved = n
                .call("open", ADVICE_ORIGIN, |n| {
                    let mut sp = n.fresh();
                    let vs: Vec<_> = lead.iter().map(|&x| n.constant(Fp2::from(x))).collect();
                    n.append_scalars(&mut sp, LEAD, &vs);
                    let l = n.base(len as u64);
                    n.begin(&mut sp, TAG, Lane::Base(l));
                    n.save(sp)
                })
                .expect("the call accepts");
            for (k, piece) in xs.chunks(width).enumerate() {
                // The call's data: the saved state's lanes, then the piece's.
                let dp = ADVICE_ORIGIN + n.tape().advice.len() as u32;
                let state: Vec<Fp> = saved.lanes.iter().map(|v| v.c0).collect();
                n.tape_mut().advice.extend(bytes(&state));
                n.tape_mut().advice.extend(bytes(piece));
                let prev = saved;
                saved = n
                    .call(format!("piece {k}"), dp, |n| {
                        let mut sp = if k % 2 == 0 {
                            n.restore(&prev)
                        } else {
                            let (sp, lanes) =
                                n.restore_load(At::Dp(0), prev.absorbed, prev.squeezed);
                            assert_eq!(lanes, prev);
                            sp
                        };
                        let at = At::Dp(16 * 8);
                        match k % 3 {
                            0 => {
                                let lanes: Vec<_> = piece
                                    .iter()
                                    .map(|&x| Lane::Base(n.constant(Fp2::from(x))))
                                    .collect();
                                n.absorb(&mut sp, &lanes);
                            }
                            1 => n.absorb_ram(&mut sp, at, piece.len()),
                            _ => {
                                let vs = n.absorb_load(&mut sp, at, piece.len());
                                assert_eq!(
                                    vs,
                                    piece.iter().map(|&x| Fp2::from(x)).collect::<Vec<_>>()
                                );
                            }
                        }
                        n.save(sp)
                    })
                    .expect("the call accepts");
            }
            let got = n
                .call("draw", ADVICE_ORIGIN, |n| {
                    let mut sp = n.restore(&saved);
                    n.challenge(&mut sp, DRAW)
                })
                .expect("the call accepts");
            assert_eq!(got, want, "{len} lanes in pieces of {width}");
        }
    }
}

#[test]
fn a_saved_sponge_resumes_its_stream_at_every_position() {
    let mut rng = Rng::new(5);
    for k in 0..20usize {
        for squeezed in [false, true] {
            let xs: Vec<Fp> = (0..k).map(|_| fp(&mut rng)).collect();
            let y = fp(&mut rng);
            let mut t = Transcript::new();
            t.append_scalars(9, &xs);
            let first = squeezed.then(|| t.challenge(4));
            t.append_scalar(10, y);
            let second = t.challenge(14);
            let digest = t.digest().map(Fp2::from);

            let got = accept(Vec::new(), |n| {
                let mut sp = n.fresh();
                let vs: Vec<_> = xs.iter().map(|&x| n.constant(Fp2::from(x))).collect();
                n.append_scalars(&mut sp, 9, &vs);
                let first = squeezed.then(|| n.challenge(&mut sp, 4));
                let saved = n.save(sp);
                let mut sp = n.restore(&saved);
                let y = n.constant(Fp2::from(y));
                n.append_scalars(&mut sp, 10, &[y]);
                (first, n.challenge(&mut sp, 14), n.digest(sp))
            });
            assert_eq!(
                got,
                (first, second, digest),
                "{k} lanes, squeezed {squeezed}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Folding challenges (rx.md §2.4; pcs.md §2)
// ---------------------------------------------------------------------------

#[test]
fn chal_eval_is_the_samplers_member_at_alpha() {
    let mut rng = Rng::new(6);
    for family in [FAMILY_128, FAMILY_64] {
        let shell = Shell::new(family);
        for _ in 0..8 {
            let (root, alpha) = (fp2(&mut rng), fp2(&mut rng));
            let nonce = (rng.next_u64() % 256) as u32;
            let pows = powers(alpha, family.dim);
            let want: Vec<Fp2> = (0..4usize)
                .map(|i| {
                    shell
                        .coordinate(Suite::A64, root, nonce, i)
                        .expect("a coordinate refuses with probability below 2^-62")
                        .eval(&pows)
                })
                .collect();
            let got = accept(Vec::new(), |n| {
                let (r, k, a) = (n.constant(root), n.base(nonce as u64), n.constant(alpha));
                let block = n.chal_powers(family, a);
                (0..4u32)
                    .map(|i| n.chal_eval(r, k, i, &block, CLASS))
                    .collect::<Vec<_>>()
            });
            assert_eq!(got, want);
        }
    }
}

/// The data mode's `c(α)` is the constant mode's at the same coordinate,
/// and the sampler's at a coordinate no constant reaches, a lane past
/// `2^32`; a coordinate that is not a base value is refused.
#[test]
fn chal_eval_at_is_chal_eval_at_the_computed_coordinate() {
    let mut rng = Rng::new(7);
    for family in [FAMILY_128, FAMILY_64] {
        let shell = Shell::new(family);
        let (root, alpha) = (fp2(&mut rng), fp2(&mut rng));
        let nonce = (rng.next_u64() % 256) as u32;
        let pows = powers(alpha, family.dim);
        let far = (1u64 << 40) + 9;
        let key = [
            root.c0,
            root.c1,
            Fp::from_u64(nonce as u64),
            Fp::from_u64(far),
        ];
        let block = pcs_verify::sample::Stream::block(key, pcs_verify::sample::CHALLENGE_DOMAIN, 0);
        let want_far = shell
            .draw([block[0], block[1], block[2]])
            .expect("a coordinate refuses with probability below 2^-62")
            .sparse()
            .eval(&pows);
        let (constant, data, at_far) = accept(Vec::new(), |n| {
            let (r, k, a) = (n.constant(root), n.base(nonce as u64), n.constant(alpha));
            let block = n.chal_powers(family, a);
            let constant = n.chal_eval(r, k, 3, &block, CLASS);
            let (one, two) = (n.base(1), n.base(2));
            let i = n.add(one, two);
            let data = n.chal_eval_at(r, k, i, &block, CLASS);
            let i = n.base(far);
            let at_far = n.chal_eval_at(r, k, i, &block, CLASS);
            (constant, data, at_far)
        });
        assert_eq!(data, constant, "{family:?}: at 3, either mode");
        assert_eq!(at_far, want_far, "{family:?}: at 2^40 + 9");
        let fail = refuse(Vec::new(), |n| {
            let (r, k, a) = (n.constant(root), n.base(nonce as u64), n.constant(alpha));
            let block = n.chal_powers(family, a);
            let i = n.constant(Fp2 {
                c0: Fp::from_u64(3),
                c1: Fp::ONE,
            });
            n.chal_eval_at(r, k, i, &block, CLASS);
        });
        assert_eq!(
            fail.class, CLASS,
            "{family:?}: a coordinate off the base field"
        );
    }
}

#[test]
fn every_index_the_shell_vectors_refuse_has_no_value() {
    let alpha = Fp2 {
        c0: Fp::from_u64(3),
        c1: Fp::from_u64(5),
    };
    let shells = [Shell::new(FAMILY_128), Shell::new(FAMILY_64)];
    let (mut refused, mut drawn) = (0, 0);
    for line in SHELL_VECTORS.lines().filter(|l| l.starts_with("draw ")) {
        let f: Vec<&str> = line.split_whitespace().collect();
        let shell = &shells[usize::from(f[1] == "FAMILY_64")];
        assert_eq!(
            shell.family().dim.to_string(),
            f[1].trim_start_matches("FAMILY_")
        );
        let lanes = [f[2], f[3], f[4]].map(|l| {
            Fp::from_canonical(l.parse().expect("a decimal lane")).expect("a canonical lane")
        });
        let pows = powers(alpha, shell.family().dim);
        let value = chal_value(shell, lanes, &pows);
        if f[5] == "refuse" {
            assert_eq!(value, None, "{line}");
            refused += 1;
        } else {
            let member = shell.draw(lanes).expect("the vectors' draw");
            assert_eq!(value, Some(member.sparse().eval(&pows)), "{line}");
            drawn += 1;
        }
    }
    assert_eq!((refused, drawn), (5, 61));
}

// ---------------------------------------------------------------------------
// The ledger (recursion.md §3.2)
// ---------------------------------------------------------------------------

#[test]
fn the_ledger_checks_its_seal_and_stores_the_next() {
    // `NODE_SEAL` and `LEDGER` (transcript.md §4, recursion.md §3.4), as
    // `constants` is to number them; the builder takes any.
    let ledger = Ledger {
        input: 0x2000,
        output: 0x2040,
        tag: 40,
        kind: 1,
    };
    let seal = |x: &[Fp]| {
        let mut msg = vec![Fp::from_u64(ledger.kind)];
        msg.extend_from_slice(x);
        let mut t = Transcript::new();
        t.append_scalars(ledger.tag, &msg);
        t.digest()
    };
    let mut rng = Rng::new(8);
    let record: Vec<Fp> = (0..33).map(|_| fp(&mut rng)).collect();
    let mut next = record.clone();
    next[0] = Fp::from_u64(7);
    let sigma = seal(&record);

    // A phase call: `Σ` at `LEDGER_IN`, the record at `dp`; it checks the
    // record, writes phase 7 and stores the next `Σ′`.
    let run = |advice: &[Fp]| {
        let mut n = Native::new(Tape::new(bytes(advice)));
        for (j, &x) in sigma.iter().enumerate() {
            n.poke_lane(ledger.input + 8 * j as u32, x);
        }
        let out = n.call("phase", ADVICE_ORIGIN, |n| {
            let s = n.ledger_load(&ledger);
            let mut r = n.load(At::Dp(0), 33);
            let anchor = n.ledger_check(&ledger, &s, &r, CLASS);
            r[0] = n.base(7);
            n.ledger_store(&ledger, &r, anchor);
            anchor
        });
        let stored: Vec<u64> = (0..8u32)
            .map(|j| n.peek_lane(ledger.output + 8 * j))
            .collect();
        (out, stored)
    };

    let (anchor, stored) = run(&record);
    assert_eq!(anchor, Ok(Fp2::ZERO));
    assert_eq!(stored, seal(&next).map(|x| x.to_u64()).to_vec());

    // A record changed in any lane fails the check with its class and
    // stores nothing.
    for j in [0, 16, 32] {
        let mut bad = record.clone();
        bad[j] += Fp::ONE;
        let (out, stored) = run(&bad);
        assert_eq!(out.map_err(|f| f.class), Err(CLASS));
        assert_eq!(stored, vec![0; 8]);
    }
}

/// **The record absorbed where it lies is the record loaded**
/// (`docs/spec/recursion.md` §6.4 item 5): `ledger_check_at`, which every
/// phase program's entry now runs, returns the lanes `load` returns and the
/// anchor `ledger_check` returns, so the same `Σ′` is stored; and a record
/// changed in any lane, or a `Σ` changed, is refused with the class by
/// both, the record at `dp` nowhere else.
#[test]
fn the_record_absorbed_where_it_lies_checks_as_the_loaded_one() {
    let ledger = Ledger {
        input: 0x2000,
        output: 0x2040,
        tag: 40,
        kind: 1,
    };
    let seal = |x: &[Fp]| {
        let mut msg = vec![Fp::from_u64(ledger.kind)];
        msg.extend_from_slice(x);
        let mut t = Transcript::new();
        t.append_scalars(ledger.tag, &msg);
        t.digest()
    };
    let mut rng = Rng::new(9);
    let record: Vec<Fp> = (0..33).map(|_| fp(&mut rng)).collect();
    let sigma = seal(&record);

    // One phase call over `advice` with `Σ = sigma`, its entry absorbing
    // the record where it lies (`at`) or loading it: the lanes it read, the
    // anchor, and the `Σ′` stored after phase 7 is written.
    type Read = (Vec<Fp2>, Fp2);
    let run = |advice: &[Fp], sigma: &transcript::Digest, at: bool| {
        let mut n = Native::new(Tape::new(bytes(advice)));
        for (j, &x) in sigma.iter().enumerate() {
            n.poke_lane(ledger.input + 8 * j as u32, x);
        }
        let out = n.call("phase", ADVICE_ORIGIN, |n| -> Read {
            let s = n.ledger_load(&ledger);
            let (mut r, anchor) = match at {
                true => n.ledger_check_at(&ledger, &s, At::Dp(0), 33, CLASS),
                false => {
                    let r = n.load(At::Dp(0), 33);
                    let anchor = n.ledger_check(&ledger, &s, &r, CLASS);
                    (r, anchor)
                }
            };
            let read = r.clone();
            r[0] = n.base(7);
            n.ledger_store(&ledger, &r, anchor);
            (read, anchor)
        });
        let stored: Vec<u64> = (0..8u32)
            .map(|j| n.peek_lane(ledger.output + 8 * j))
            .collect();
        (out, stored)
    };

    let (held, stored_at) = run(&record, &sigma, true);
    let (loaded, stored) = run(&record, &sigma, false);
    let (held, loaded) = (held.expect("accepted"), loaded.expect("accepted"));
    assert_eq!(held, loaded, "the same lanes and anchor");
    assert_eq!(
        held.0,
        record.iter().map(|&x| Fp2::from(x)).collect::<Vec<_>>()
    );
    assert_eq!(held.1, Fp2::ZERO, "the anchor is a zero");
    assert_eq!(stored_at, stored, "the same Σ′");

    for j in [0, 7, 8, 16, 32] {
        let mut bad = record.clone();
        bad[j] += Fp::ONE;
        for at in [true, false] {
            let (out, stored) = run(&bad, &sigma, at);
            assert_eq!(out.map_err(|f| f.class), Err(CLASS), "lane {j}");
            assert_eq!(stored, vec![0; 8], "lane {j}: nothing stored");
        }
    }
    let mut other = sigma;
    other[3] += Fp::ONE;
    let (out, _) = run(&record, &other, true);
    assert_eq!(out.map_err(|f| f.class), Err(CLASS), "another Σ");
}
