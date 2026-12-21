package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"math/big"
	"slices"
	"testing"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/witness"
	"github.com/consensys/gnark/constraint"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
)

// vectors are d by Python's hashlib, as ApogeeVerifier.verify computes it, sha256(abi.encodePacked(TAG, f0, f1,
// identity, uint32(input.length), input, journal)) with its top 3 bits cleared, for the records vectorRecord makes:
// every string drawn by stream, or all 0x00 or all 0xff; journals of n bytes at the first and last blocks' edges, n
// mod 64 of 47 (the padding ends a block), 48 (the length goes to the next), 55 (0x80 is a block's last byte) and 56
// (the journal's last byte is), odd and at most. d(kind, n) of this script:
//
//	import hashlib
//
//	def stream(label, n):
//	    h = lambda i: hashlib.sha256(label.encode() + i.to_bytes(4, "big")).digest()
//	    return b"".join(map(h, range(n // 32 + 1)))[:n]
//
//	def d(kind, n):
//	    s = lambda label, k: stream(label, k) if kind == "stream" else bytes([0xFF if kind == "ones" else 0]) * k
//	    m = b"apogee-vm/eth/v1" + s("fam", 64) + s("identity", 64) + (308).to_bytes(4, "big") + s("input", 308)
//	    return int.from_bytes(hashlib.sha256(m + s("journal", n)).digest(), "big") & ((1 << 256) - 1 >> 3)
var vectors = []struct {
	kind string
	n    int
	d    string
}{
	{"zeros", 0, "1dece294dbfac0952334bd7f98d7176cace0606630dad42357185c16dc12787a"},
	{"stream", 0, "075456e846e039a451463e5f190d409bf429ad2c57ce1debcf550f364622aa57"},
	{"stream", 1, "0f8d2a738929b1fee9620c30ecefed4ed14ea3f9f2258842ee4e3bc1833953ea"},
	{"stream", 47, "14da2b9dd890edc22f556b0fe1a7c8267bba0fb3a2fb15bc0df41a8d5302ebd9"},
	{"stream", 48, "0dc893e3348f43a4c79e71f64dff833aeee7f5d02dffb1e3e354b7c5523ef936"},
	{"stream", 55, "114fdde4dbfabd94bbd6b5316659146789cbd3d97c1a8661e692992cab4b9a8c"},
	{"stream", 56, "027f55cf2e046347a84eb970d4a47070671200f2a42dc8770443d7d4d54237f2"},
	{"stream", 4097, "130a0e6d203ca3996de0d0432adeedc1c31b8fd1810f2a3e8c934d8e21dd6f03"},
	{"stream", 16367, "187a84a16b40a3089d100943a2ae4d23c0acfd1d4ff9b33017a9343ab57331a7"},
	{"stream", 16368, "0128d1ed8400784420660b8cfc72717792cff114176d8a8555678dbac52546b3"},
	{"stream", 16375, "0841a37ea854ceb728db57f6fae13fbf514a1c5d5e53bea7753097168b494edc"},
	{"stream", 16376, "016a24134effdbc6af30f4ec9c8320706e41342ebfb37abe1fdec128500e5680"},
	{"stream", 16379, "13f7b60e2d76e97db8df0f64cd8f7b435e5a173d95e902023cbeffc7e10a5315"},
	{"stream", 16380, "116adc965779eb4af236490f8a6d0cd21fd186edb1e803b9c82245eed2ccc5f2"},
	{"ones", 0, "15c542251f62ffe3f3773af13dde36f2fa53cdf0db5d04acfe8a082f15c42083"},
	{"ones", 16380, "0111d01cb0583114cdebc69df96a919fc6ac2e902f0ca4242d667da372956730"},
}

// stream is n bytes, SHA-256(label ‖ u32be(i)) for i = 0, 1, … in turn, as the vectors' script's.
func stream(label string, n int) []byte {
	var b []byte
	for i := uint32(0); len(b) < n; i++ {
		h := sha256.Sum256(binary.BigEndian.AppendUint32([]byte(label), i))
		b = append(b, h[:]...)
	}
	return b[:n]
}

// vectorRecord is a vector's record, of so many journal lanes, and d's preimage as the verifier builds it: fam, the
// identity, 368 bytes d leaves out, |input| = 308 and |journal| = n, the input, then the journal and its lanes' bytes
// past it, each string kind's.
func vectorRecord(kind string, n, lanes int) ([]uint64, []byte) {
	fill := func(label string, k int) []byte {
		switch kind {
		case "stream":
			return stream(label, k)
		case "ones":
			return bytes.Repeat([]byte{0xff}, k)
		}
		return make([]byte, k)
	}
	fixed := slices.Concat(fill("fam", 64), fill("identity", 64), fill("rest", 368), make([]byte, 8))
	binary.LittleEndian.PutUint32(fixed[496:], inputLen)
	binary.LittleEndian.PutUint32(fixed[500:], uint32(n))
	input, journal := fill("input", inputLen), fill("journal", n)
	past := fill("past", 7*lanes-n)
	m := slices.Concat(tag, fixed[:128], binary.BigEndian.AppendUint32(nil, uint32(len(input))), input, journal)
	return record(fixed, input, slices.Concat(journal, past), lanes), m
}

// digestCircuit is d's circuit alone over a record of so many journal lanes.
func digestCircuit(t *testing.T, lanes int) ([]op, *cs.R1CS) {
	list := []op{{code: opConst, k: new(big.Int)}, {code: opRecord, a: [3]uint32{uint32(lanes)}}}
	return list, compiled(t, list, fixedLanes+inputLanes+lanes, true)
}

// d against the vectors, over a record of 20 journal lanes and over W's, 2,340 (16,380 bytes): the message as the
// verifier builds it, statement's d and the circuit's; d + 1 refused.
func TestDigestVectors(t *testing.T) {
	if !bytes.Equal(stream("fam", 8), []byte{0xe3, 0xb7, 0x16, 0x66, 0x17, 0x79, 0xc5, 0x5a}) { // the script's
		t.Fatal("stream is not the script's")
	}
	for _, lanes := range []int{20, journalLanes} {
		list, ccs := digestCircuit(t, lanes)
		t.Logf("d over %d journal lanes: %d constraints", lanes, ccs.GetNbConstraints())
		for _, v := range vectors {
			if v.n > 7*lanes {
				continue
			}
			d, _ := new(big.Int).SetString(v.d, 16)
			rec, want := vectorRecord(v.kind, v.n, lanes)
			m, err := message(rec)
			if err != nil || !bytes.Equal(m, want) || statement(m).Cmp(d) != 0 {
				t.Fatalf("%s, n = %d: the message or d: %v", v.kind, v.n, err)
			}
			if err := ccs.IsSolved(witnessOf(t, list, len(rec), true, nil, rec, d)); err != nil {
				t.Fatalf("%s, n = %d, %d lanes: %v", v.kind, v.n, lanes, err)
			}
			var u *cs.UnsatisfiedConstraintError
			err = ccs.IsSolved(witnessOf(t, list, len(rec), true, nil, rec, new(big.Int).Add(d, big.NewInt(1))))
			if !errors.As(err, &u) {
				t.Errorf("%s, n = %d, %d lanes: d + 1: %v", v.kind, v.n, lanes, err)
			}
		}
	}
}

// Each lookup's hint moved, its outputs still summing as the circuit sums them, is refused by the constraints, the
// multiplicities, the digest's tables' and the range checker's (forge's), counting only the queries on their tables:
// a lane's or a word's first byte 256 more and its second 1 less, which the range checker's table refuses; a word's
// first chunk 2^width more and its second 1 less; a split's halves swapped; a table's first multiplicity 1 more. And
// the honest hints solve.
func TestDigestLookups(t *testing.T) {
	const lanes = 20
	list, ccs := digestCircuit(t, lanes)
	v := vectors[6] // stream, n = 56
	d, _ := new(big.Int).SetString(v.d, 16)
	rec, _ := vectorRecord(v.kind, v.n, lanes)
	w := witnessOf(t, list, len(rec), true, nil, rec, d)
	if err := ccs.IsSolved(w); err != nil {
		t.Fatal(err)
	}
	moved := func(f solver.Hint, move func(in, out []*big.Int)) []solver.Option {
		id, g := solver.GetHintID(f), f
		if id == solver.GetHintID(countHint) {
			g = lenientCount
		}
		return append(forge(t), solver.OverrideHint(solver.GetHintID(countHint), lenientCount),
			solver.OverrideHint(id, func(m *big.Int, in, out []*big.Int) error { // the later override stands
				err := g(m, in, out)
				move(in, out)
				return err
			}))
	}
	for name, o := range map[string][]solver.Option{
		"bytes": moved(bytesHint, func(in, out []*big.Int) {
			out[0].Add(out[0], big.NewInt(256))
			out[1].Sub(out[1], big.NewInt(1))
		}),
		"chunks": moved(chunksHint, func(in, out []*big.Int) {
			out[0].Add(out[0], pow2(int(in[3].Int64()-in[2].Int64())))
			out[1].Sub(out[1], big.NewInt(1))
		}),
		"split": moved(splitHint, func(in, out []*big.Int) {
			s := in[0].Uint64()
			n, o := compact(s>>1), compact(s)
			if in[1].Sign() != 0 {
				n, o = o, n
			}
			for i, x := range []uint64{n & 0xffff, n >> 16, spread(n & 0xffff), spread(n >> 16), spread(o & 0xffff)} {
				out[i].SetUint64(x)
			}
		}),
		"count": moved(countHint, func(in, out []*big.Int) { out[0].Add(out[0], big.NewInt(1)) }),
	} {
		var u *cs.UnsatisfiedConstraintError
		if err := ccs.IsSolved(w, o...); !errors.As(err, &u) {
			t.Errorf("a moved %s hint: %v", name, err)
		}
	}
}

// The digest's lookups are the circuit's one commitment, no public wire committed; the circuit's one range checker,
// the same however often asked for, holds the digest's bytes and another value in it; and no wire moves alone but
// the commitment's random mask, its one constraint mask·1 = mask.
func TestDigestCommitment(t *testing.T) {
	const lanes = 20
	list, ccs := digestCircuit(t, lanes)
	rec, m := vectorRecord("stream", 60, lanes)
	cm := ccs.GetCommitments().(constraint.Groth16Commitments)
	if len(cm) != 1 || cm[0].NbPublicCommitted != 0 || len(cm[0].PublicAndCommitmentCommitted) != 0 {
		t.Fatalf("commitments %+v", cm)
	}
	t.Logf("%d wires committed", len(cm[0].PrivateCommitted))
	mask := slices.Max(cm[0].PrivateCommitted)
	free, in := moving(t, ccs, witnessOf(t, list, len(rec), true, nil, rec, statement(m)))
	if !slices.Equal(free, []int{mask}) || len(in[mask]) != 1 {
		t.Errorf("wires %v move alone, the mask %d in %d constraints", free, mask, len(in[mask]))
	}

	c := &beside{Record: make([]frontend.Variable, len(rec))}
	cc, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, c)
	if err != nil {
		t.Fatal(err)
	}
	if cm := cc.GetCommitments().(constraint.Groth16Commitments); len(cm) != 1 || cm[0].NbPublicCommitted != 0 {
		t.Fatalf("commitments %+v", cm)
	}
	for x, ok := range map[uint64]bool{1<<20 - 1: true, 1 << 20: false} {
		a := &beside{Record: make([]frontend.Variable, len(rec)), D: statement(m), X: x}
		for i, l := range rec {
			a.Record[i] = l
		}
		w, err := frontend.NewWitness(a, ecc.BN254.ScalarField())
		if err != nil {
			t.Fatal(err)
		}
		if (cc.IsSolved(w) == nil) != ok {
			t.Errorf("X = %d", x)
		}
	}
}

// lenientCount is countHint passing over the queries off their tables.
func lenientCount(_ *big.Int, in, out []*big.Int) error {
	for i := range out {
		out[i].SetUint64(0)
	}
	for _, q := range in[1:] {
		x := q.Uint64()
		if in[0].Int64() == spreadTable {
			if x = compact(x); spread(x) != q.Uint64() {
				continue
			}
		}
		if q.IsUint64() && x < uint64(len(out)) {
			out[x].Add(out[x], big.NewInt(1))
		}
	}
	return nil
}

// beside is d beside a value the circuit's one range checker holds below 2^20.
type beside struct {
	Record []frontend.Variable
	D      frontend.Variable `gnark:",public"`
	X      frontend.Variable
}

func (c *beside) Define(api frontend.API) error {
	rc := checker(api)
	if rc != checker(api) {
		return errors.New("a second range checker")
	}
	rc.Check(c.X, 20)
	api.AssertIsEqual(c.D, digest(api, c.Record))
	return nil
}

// moving is pinned's list: the wires the constraints define, but no input, that can move alone at w's solution,
// each constraint they are in still holding; and, for each wire, the constraints it is in.
func moving(t *testing.T, ccs *cs.R1CS, w witness.Witness) (free []int, in [][]int) {
	sol, err := ccs.Solve(w)
	if err != nil {
		t.Fatal(err)
	}
	W, rs := sol.(*cs.R1CSSolution).W, ccs.GetR1Cs()
	in = make([][]int, len(W))
	for i, c := range rs {
		for _, e := range []constraint.LinearExpression{c.L, c.R, c.O} {
			for _, x := range e {
				if l := in[x.WireID()]; len(l) == 0 || l[len(l)-1] != i {
					in[x.WireID()] = append(l, i)
				}
			}
		}
	}
	eval := func(e constraint.LinearExpression) (s fr.Element) {
		for _, x := range e {
			var y fr.Element
			y.Mul(&ccs.Coefficients[x.CID], &W[x.VID])
			s.Add(&s, &y)
		}
		return s
	}
	one := fr.One()
	for v := ccs.GetNbPublicVariables() + ccs.GetNbSecretVariables(); v < len(W); v++ {
		W[v].Add(&W[v], &one)
		if !slices.ContainsFunc(in[v], func(i int) bool {
			l, r, o := eval(rs[i].L), eval(rs[i].R), eval(rs[i].O)
			return !l.Mul(&l, &r).Equal(&o)
		}) {
			free = append(free, v)
		}
		W[v].Sub(&W[v], &one)
	}
	return free, in
}
