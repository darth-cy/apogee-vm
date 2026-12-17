package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"io"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/consensys/gnark-crypto/ecc"
	curve "github.com/consensys/gnark-crypto/ecc/bn254"
	"github.com/consensys/gnark-crypto/ecc/bn254/fp"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/groth16"
	bn254 "github.com/consensys/gnark/backend/groth16/bn254"
	"github.com/consensys/gnark/backend/groth16/bn254/mpcsetup"
	"github.com/consensys/gnark/backend/witness"
	"github.com/consensys/gnark/constraint"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
)

// encode is the list's file, as ops::encode writes it.
func encode(list []op) []byte {
	b := binary.LittleEndian.AppendUint32(slices.Clone(magic), uint32(len(list)))
	for _, o := range list {
		b = append(b, o.code)
		for _, x := range o.a[:nOperands[o.code]] {
			b = binary.LittleEndian.AppendUint32(b, x)
		}
		if o.code == opConst {
			k := o.k.FillBytes(make([]byte, 32))
			slices.Reverse(k)
			b = append(b, k...)
		}
		for _, t := range o.terms {
			b = binary.LittleEndian.AppendUint64(binary.LittleEndian.AppendUint32(b, t.w), t.k)
		}
	}
	return b
}

// lister writes lists: each op's first wire.
type lister struct {
	list  []op
	wires uint32
}

func (l *lister) op(code byte, a ...uint32) uint32 {
	o := op{code: code}
	copy(o.a[:], a)
	l.list, l.wires = append(l.list, o), l.wires+nWires[code]
	return l.wires - nWires[code]
}

func (l *lister) konst(k *big.Int) uint32 {
	l.list = append(l.list, op{code: opConst, k: k})
	l.wires++
	return l.wires - 1
}

// fixture is testdata/<name>'s list, its witnesses, the honest one first, and checks of the values its wires must
// take: a CONST and an EQUAL each, to append to the list.
func fixture(t *testing.T, name string) (list []op, wits [][2][]uint64, checks []op) {
	read := func(ext string) []byte {
		b, err := os.ReadFile("testdata/" + name + "." + ext)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	list, err := decode(read("ops"))
	if err != nil {
		t.Fatal(name, err)
	}
	if !bytes.Equal(encode(list), read("ops")) {
		t.Fatal(name, ": the file round-trips")
	}
	for b := read("wit"); len(b) > 0; {
		var w [2][]uint64
		for i := range w {
			n := 4 + 8*int(binary.LittleEndian.Uint32(b))
			w[i], _ = lanes(b[4:n])
			b = b[n:]
		}
		wits = append(wits, w)
	}
	l := lister{wires: wiresOf(list)}
	for b := read("want"); len(b) > 0; b = b[36:] {
		k := l.konst(le(b[4:36]))
		l.op(opEqual, binary.LittleEndian.Uint32(b), k)
	}
	return list, wits, l.list
}

func wiresOf(list []op) (n uint32) {
	for _, o := range list {
		n += nWires[o.code]
	}
	return n
}

func compiled(t *testing.T, list []op, records int, hash bool) *cs.R1CS {
	ccs, err := compile(list, records, hash)
	if err != nil {
		t.Fatal(err)
	}
	return ccs
}

// witnessOf is the witness of list's circuit over a record of so many lanes, zero past those given.
func witnessOf(t *testing.T, list []op, records int, hash bool, data, record []uint64, d *big.Int) witness.Witness {
	c, err := newCircuit(list, records, hash)
	if err == nil {
		err = c.assign(data, append(slices.Clone(record), make([]uint64, records-len(record))...), d)
	}
	w, err2 := frontend.NewWitness(c, ecc.BN254.ScalarField())
	if err != nil || err2 != nil {
		t.Fatal(err, err2)
	}
	return w
}

// pinned fails t where a wire the constraints define, but no input, can move alone, every constraint it is in still
// holding at w's solution: a single-wire under-constraint.
func pinned(t *testing.T, ccs *cs.R1CS, w witness.Witness) {
	sol, err := ccs.Solve(w)
	if err != nil {
		t.Fatal(err)
	}
	W, rs := sol.(*cs.R1CSSolution).W, ccs.GetR1Cs()
	in := make([][]int, len(W))
	for i, c := range rs {
		for _, e := range []constraint.LinearExpression{c.L, c.R, c.O} {
			for _, x := range e {
				in[x.WireID()] = append(in[x.WireID()], i)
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
	one, free := fr.One(), 0
	for v := ccs.GetNbPublicVariables() + ccs.GetNbSecretVariables(); v < len(W); v++ {
		W[v].Add(&W[v], &one)
		if !slices.ContainsFunc(in[v], func(i int) bool {
			l, r, o := eval(rs[i].L), eval(rs[i].R), eval(rs[i].O)
			return !l.Mul(&l, &r).Equal(&o)
		}) {
			free++
		}
		W[v].Sub(&W[v], &one)
	}
	if free != 0 {
		t.Errorf("%d of %d wires move alone", free, len(W))
	}
}

func TestDecode(t *testing.T) {
	good, _ := os.ReadFile("testdata/arith.ops")
	z := op{code: opConst, k: new(big.Int)}
	for name, list := range map[string][]op{
		"a constant at r":    {{code: opConst, k: r}},
		"an operand ahead":   {z, {code: opAdd, a: [3]uint32{0, 1}}},
		"a RANGE ahead":      {{code: opRange, a: [3]uint32{0, 3}}},
		"a DIV by a wire":    {z, {code: opInput}, {code: opDiv, a: [3]uint32{0, 1}}},
		"a DIV by 0":         {z, {code: opDiv}},
		"a DIV by 2^64":      {{code: opConst, k: pow2(64)}, {code: opDiv}},
		"a PERM's 3rd ahead": {z, {code: opPerm, a: [3]uint32{0, 0, 1}}},
		"a LIN's term ahead": {z, {code: opLin, a: [3]uint32{1}, terms: []term{{1, 2}}}},
		"a LIN cut short":    {z, {code: opLin, a: [3]uint32{2}, terms: []term{{0, 2}}}},
	} {
		if _, err := decode(encode(list)); err == nil {
			t.Error(name)
		}
	}
	for name, b := range map[string][]byte{
		"no magic":    good[1:],
		"a byte over": append(slices.Clone(good), 0),
		"cut short":   good[:len(good)-1],
		"code 13":     append(binary.LittleEndian.AppendUint32(slices.Clone(magic), 1), 13),
	} {
		if _, err := decode(b); err == nil {
			t.Error(name)
		}
	}
}

// Each fixture: the honest witness solved with the wires the values ops::eval gives, each twin refused, and no wire
// free.
func TestFixtures(t *testing.T) {
	for _, name := range []string{"arith", "gkr", "record"} {
		list, wits, checks := fixture(t, name)
		t.Logf("%s: %d ops, %d constraints", name, len(list), compiled(t, list, recordLanes, false).GetNbConstraints())
		ccs := compiled(t, append(slices.Clone(list), checks...), recordLanes, false)
		for i, w := range wits {
			if err := ccs.IsSolved(witnessOf(t, list, recordLanes, false, w[0], w[1], new(big.Int))); (err == nil) != (i == 0) {
				t.Errorf("%s: witness %d: %v", name, i, err)
			}
		}
		pinned(t, ccs, witnessOf(t, list, recordLanes, false, wits[0][0], wits[0][1], new(big.Int)))
	}
}

// Every op, over six data lanes and a record lane; each refused when a hint's value is another (DIV's q ± 1, INV's
// m + 1, HALVES's decomposition of A + r, a bit flipped) or a lane moves; Poseidon2 at V1b's known answer.
func TestOps(t *testing.T) {
	var l lister
	l.konst(new(big.Int))
	x, y, x2, z := l.op(opInput, 0), l.op(opInput, 1), l.op(opInput, 2), l.op(opRecord, 0)
	l.op(opEqual, x, x2)
	l.op(opRange, z, 56)
	p := l.konst(p64)
	reduce := func(m uint32) uint32 { // m mod p, held below 2^64
		q := l.op(opDiv, m, p)
		l.op(opRange, q, 130)
		rem := l.op(opSub, m, l.op(opMul, q, p))
		l.op(opRange, rem, 64)
		return rem
	}
	reduce(l.op(opMul, l.op(opSub, l.op(opAdd, x, y), z), y))
	inv := l.op(opInv, x)
	l.op(opRange, inv, 64)
	l.op(opEqual, reduce(l.op(opMul, x, inv)), l.konst(big.NewInt(1)))
	l.op(opHalves, x)
	s := l.op(opPerm, l.op(opInput, 3), l.op(opInput, 4), l.op(opInput, 5))
	l.op(opHalves, s)
	for i, h := range []string{"234cf3831d2740de99de095b41164de7e762c500bcb1816098c011148c6243f6",
		"09309c309bc162ea4150c15a92541d0dc03616ab6977223c486ca73655435180",
		"20c9c9015211a8c4b2f34a0047c899e827899d8a241119f65fc92381bc7150cd"} {
		k, _ := new(big.Int).SetString(h, 16)
		l.op(opEqual, s+uint32(i), l.konst(k))
	}
	ccs := compiled(t, l.list, 1, false)
	data, record := []uint64{1<<64 - 1000, 1 << 63, 1<<64 - 1000, 0, 1, 2}, []uint64{1<<56 - 1}
	honest := witnessOf(t, l.list, 1, false, data, record, new(big.Int))
	if err := ccs.IsSolved(honest); err != nil {
		t.Fatal(err)
	}
	pinned(t, ccs, honest)
	other := func(f solver.Hint, g func(in, out []*big.Int)) solver.Option {
		return solver.OverrideHint(solver.GetHintID(f), func(m *big.Int, in, out []*big.Int) error {
			err := f(m, in, out)
			g(in, out)
			return err
		})
	}
	plus := func(k int64) func(_, out []*big.Int) {
		return func(_, out []*big.Int) { out[0].Add(out[0], big.NewInt(k)) }
	}
	for name, opt := range map[string]solver.Option{
		"DIV's q + 1": other(divHint, plus(1)),
		"DIV's q − 1": other(divHint, plus(-1)),
		"INV's m + 1": other(invHint, plus(1)),
		"a bit flipped": other(bitsHint, func(_, out []*big.Int) {
			out[0].Xor(out[0], big.NewInt(1))
		}),
		"HALVES's A + r": other(halvesHint, func(in, out []*big.Int) {
			halvesHint(nil, []*big.Int{new(big.Int).Add(in[0], r)}, out)
		}),
	} {
		if ccs.IsSolved(honest, opt) == nil {
			t.Error(name)
		}
	}
	for i, lane := range []int{2, 5, 6} { // x's twin, the permutation's input, the record lane
		d, rec := slices.Clone(data), slices.Clone(record)
		if lane < 6 {
			d[lane]++
		} else {
			rec[0]++
		}
		if ccs.IsSolved(witnessOf(t, l.list, 1, false, d, rec, new(big.Int))) == nil {
			t.Error("lane moved", i)
		}
	}
}

// LIN over 400 data lanes: its file round-trips; sums of three terms (a lane twice), of 400 and of none solve with
// their values, at no constraint a term; each refused when a lane moves or a sum is claimed one more; no wire free.
func TestLin(t *testing.T) {
	rng := rand.New(rand.NewPCG(3, 4))
	data := make([]uint64, 400)
	sums := [][]term{{{1, 3}, {2, 1<<64 - 1}, {1, 5}}, nil, nil}
	for i := range data {
		data[i] = rng.Uint64()
		sums[1] = append(sums[1], term{uint32(i + 1), rng.Uint64()})
	}
	list := func(more int) []op { // each sum held to its value, the more-th to one more
		var l lister
		l.konst(new(big.Int))
		for i := range data {
			l.op(opInput, uint32(i))
		}
		for i, ts := range sums {
			lin, want := l.op(opLin, uint32(len(ts))), new(big.Int)
			l.list[len(l.list)-1].terms = ts
			if i == more {
				want.SetInt64(1)
			}
			for _, x := range ts {
				want.Add(want, new(big.Int).Mul(new(big.Int).SetUint64(data[x.w-1]), new(big.Int).SetUint64(x.k)))
			}
			l.op(opEqual, lin, l.konst(want.Mod(want, r)))
		}
		return l.list
	}
	honest := list(-1)
	if got, err := decode(encode(honest)); err != nil || !bytes.Equal(encode(got), encode(honest)) {
		t.Fatal("the file round-trips", err)
	}
	ccs := compiled(t, honest, 0, false)
	w := witnessOf(t, honest, 0, false, data, nil, new(big.Int))
	if err := ccs.IsSolved(w); err != nil || ccs.GetNbConstraints() > 3 {
		t.Fatal(err, ccs.GetNbConstraints())
	}
	pinned(t, ccs, w)
	for _, lane := range []int{0, 399} {
		d := slices.Clone(data)
		d[lane]++
		if ccs.IsSolved(witnessOf(t, honest, 0, false, d, nil, new(big.Int))) == nil {
			t.Error("lane moved", lane)
		}
	}
	for i := range sums {
		if ccs, err := compile(list(i), 0, false); err == nil && ccs.IsSolved(w) == nil {
			t.Error("a sum one more", i)
		}
	}
}

// record is W's record lanes, with the journal's lanes given, of fixed bytes, input and journal, seven bytes a lane.
func record(fixed, input, journal []byte, lanes int) []uint64 {
	pack := func(b []byte, k int) []uint64 {
		out := make([]uint64, k)
		for i, x := range b {
			out[i/7] |= uint64(x) << (8 * (i % 7))
		}
		return out
	}
	return slices.Concat(pack(fixed, fixedLanes), pack(input, inputLanes), pack(journal, lanes))
}

// d against crypto/sha256 on random records, the journal's length at each block's edge; a wrong d, a record of
// another input length, a journal past its lanes, a lane at 2^56, a journal byte moved and d's hints moved refused;
// bytes past the journal ignored.
func TestDigest(t *testing.T) {
	const journal = 20 // lanes, 140 bytes: 8 to 10 blocks
	rng := rand.New(rand.NewPCG(5, 7))
	random := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Uint32())
		}
		return b
	}
	list := []op{{code: opConst, k: new(big.Int)}, {code: opRecord, a: [3]uint32{journal}}}
	ccs := compiled(t, list, fixedLanes+inputLanes+journal, true)
	t.Logf("d over %d journal bytes: %d constraints", 7*journal, ccs.GetNbConstraints())
	solves := func(rec []uint64, d *big.Int, opts ...solver.Option) bool {
		return ccs.IsSolved(witnessOf(t, list, len(rec), true, nil, rec, d), opts...) == nil
	}
	fixed, input := random(504), random(inputLen)
	for _, n := range []int{0, 1, 47, 48, 55, 56, 111, 112, 139, 140} {
		binary.LittleEndian.PutUint32(fixed[496:], inputLen)
		binary.LittleEndian.PutUint32(fixed[500:], uint32(n))
		j := random(n)
		rec := record(fixed, input, j, journal)
		m, err := message(rec)
		want := slices.Concat(tag, fixed[:128], []byte{0, 0, 1, 52}, input, j)
		h := sha256.Sum256(want)
		h[0] &= 0x1f
		d := new(big.Int).SetBytes(h[:])
		if err != nil || !bytes.Equal(m, want) || statement(m).Cmp(d) != 0 || !solves(rec, d) {
			t.Fatalf("n = %d: %v", n, err)
		}
		if solves(rec, new(big.Int).Add(d, big.NewInt(1))) {
			t.Errorf("n = %d: a wrong d", n)
		}
		if n == 0 || n == 140 {
			continue
		}
		moved := slices.Clone(rec)
		moved[fixedLanes+inputLanes+(n-1)/7] ^= 1 << (8 * ((n - 1) % 7))
		if solves(moved, d) {
			t.Errorf("n = %d: a journal byte moved", n)
		}
		past := slices.Clone(rec)
		past[len(rec)-1] |= 0xff << 48
		if !solves(past, d) {
			t.Errorf("n = %d: a byte past the journal hashed", n)
		}
		rotate := func(f solver.Hint) solver.Option { // each output the next's, the last the first's
			return solver.OverrideHint(solver.GetHintID(f), func(m *big.Int, in, out []*big.Int) error {
				err := f(m, in, out)
				first := new(big.Int).Set(out[0])
				for j := range len(out) - 1 {
					out[j].Set(out[j+1])
				}
				out[len(out)-1].Set(first)
				return err
			})
		}
		if solves(rec, d, rotate(prefixHint)) || solves(rec, d, rotate(lastHint)) {
			t.Errorf("n = %d: a moved hint", n)
		}
	}
	for name, edit := range map[string]func(f []byte) []uint64{
		"an input of 307 bytes": func(f []byte) []uint64 {
			binary.LittleEndian.PutUint32(f[496:], 307)
			return record(f, input, nil, journal)
		},
		"a journal past its lanes": func(f []byte) []uint64 {
			binary.LittleEndian.PutUint32(f[500:], 141)
			return record(f, input, random(141), journal+1)[:fixedLanes+inputLanes+journal]
		},
		"a lane at 2^56": func(f []byte) []uint64 {
			rec := record(f, input, nil, journal)
			rec[fixedLanes] += 1 << 56
			return rec
		},
	} {
		f := slices.Clone(fixed)
		binary.LittleEndian.PutUint32(f[500:], 0)
		rec := edit(f)
		if _, err := message(rec); err == nil || solves(rec, statement(slices.Concat(tag, f[:128], []byte{0, 0, 1, 52}, input))) {
			t.Error(name)
		}
	}
	binary.LittleEndian.PutUint32(fixed[500:], 60)
	rec := record(fixed, input, random(60), journal)
	m, _ := message(rec)
	pinned(t, ccs, witnessOf(t, list, len(rec), true, nil, rec, statement(m)))
}

// g1 and g2 read a point as eip197 writes it.
func g1(b []byte) (p curve.G1Affine) {
	p.X.SetBytes(b[:32])
	p.Y.SetBytes(b[32:64])
	return p
}

func g2(b []byte) (p curve.G2Affine) {
	p.X.A1.SetBytes(b[:32])
	p.X.A0.SetBytes(b[32:64])
	p.Y.A1.SetBytes(b[64:96])
	p.Y.A0.SetBytes(b[96:128])
	return p
}

// cli runs the command, its output.
func cli(t *testing.T, args ...string) string {
	var out bytes.Buffer
	if err := run(args, &out); err != nil {
		t.Fatal(args[0], ": ", err)
	}
	return out.String()
}

// The arithmetic fixture with d over a small record, through the CLI: the one-machine setup, the proof, gnark's
// check of its 256 bytes, the export, and ApogeeVerifier's pairing equation over the exported words, which a wrong d
// fails. WRAP_VECTOR names a file to write the statement, key and proof to, as the Suite's verifier.json.
func TestEndToEnd(t *testing.T) {
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, wits, _ := fixture(t, "arith")
	rng := rand.New(rand.NewPCG(9, 9))
	random := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Uint32())
		}
		return b
	}
	fixed, input, journal := random(504), random(inputLen), random(20)
	binary.LittleEndian.PutUint32(fixed[496:], inputLen)
	binary.LittleEndian.PutUint32(fixed[500:], 20)
	rec := record(fixed, input, journal, 3)
	ccs := compiled(t, list, len(rec), true)
	t.Logf("%d constraints", ccs.GetNbConstraints())
	u64s := func(xs []uint64) (b []byte) {
		for _, x := range xs {
			b = binary.LittleEndian.AppendUint64(b, x)
		}
		return b
	}
	for name, b := range map[string][]byte{"ops": encode(list), "data": u64s(wits[0][0]), "record": u64s(rec)} {
		if err := os.WriteFile(at(name), b, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := save(at("circuit"), ccs); err != nil {
		t.Fatal(err)
	}
	cli(t, "setup", at("circuit"), at("pk"), at("vk"))
	d, _ := new(big.Int).SetString(strings.TrimSpace(cli(t, "prove", at("circuit"), at("pk"), at("ops"), at("data"),
		at("record"), at("proof")))[2:], 16)
	proof, _ := os.ReadFile(at("proof"))
	vk := new(bn254.VerifyingKey)
	if err := load(at("vk"), vk); err != nil || len(proof) != 256 {
		t.Fatal(err, len(proof))
	}
	pub, _ := witnessOf(t, list, len(rec), true, wits[0][0], rec, d).Public()
	if err := groth16.Verify(&bn254.Proof{Ar: g1(proof), Bs: g2(proof[64:]), Krs: g1(proof[192:])}, vk, pub); err != nil {
		t.Fatal(err)
	}
	var e struct {
		VK         []string `json:"vk"`
		Circuit    string   `json:"circuit"`
		ProvingKey string   `json:"proving_key"`
	}
	if err := json.Unmarshal([]byte(cli(t, "export", at("vk"), at("circuit"), at("pk"))), &e); err != nil || len(e.VK) != 18 {
		t.Fatal(err)
	}
	var words []byte
	for _, w := range e.VK {
		b, _ := hex.DecodeString(w[2:])
		words = append(words, b...)
	}
	accepts := func(d *big.Int) bool { // e(−A, B)·e(α, β)·e(L, γ)·e(C, δ) = 1, L = IC0 + d·IC1
		var l, a curve.G1Affine
		ic0, ic1 := g1(words[448:]), g1(words[512:])
		l.ScalarMultiplication(&ic1, d).Add(&l, &ic0)
		a.Neg(&[]curve.G1Affine{g1(proof)}[0])
		ok, err := curve.PairingCheck([]curve.G1Affine{a, g1(words), l, g1(proof[192:])},
			[]curve.G2Affine{g2(proof[64:]), g2(words[64:]), g2(words[192:]), g2(words[320:])})
		return ok && err == nil
	}
	if !accepts(d) || accepts(new(big.Int).Add(d, big.NewInt(1))) {
		t.Fatal("the exported key's pairing equation")
	}
	if h, _ := fileHash(at("circuit")); h != e.Circuit || d.Cmp(statement(slices.Concat(tag, fixed[:128], []byte{0, 0, 1, 52}, input, journal))) != 0 {
		t.Fatal("the circuit's hash, or d")
	}
	if path := os.Getenv("WRAP_VECTOR"); path != "" {
		x := func(b []byte) string { return "0x" + hex.EncodeToString(b) }
		v, _ := json.MarshalIndent(map[string]any{"vk": e.VK, "fam": x(fixed[:64]), "identity": x(fixed[64:128]),
			"input": x(input), "journal": x(journal), "proof": x(proof)}, "", "  ")
		if err := os.WriteFile(path, v, 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// writePtau writes c as a ptau file of 2^power, sections 1–6.
func writePtau(path string, c *mpcsetup.SrsCommons, power uint32) error {
	var b bytes.Buffer
	u32 := func(x uint32) []byte { return binary.LittleEndian.AppendUint32(nil, x) }
	coords := func(es ...fp.Element) (out []byte) {
		for _, e := range es {
			for _, x := range e {
				out = binary.LittleEndian.AppendUint64(out, x)
			}
		}
		return out
	}
	g1s := func(ps []curve.G1Affine) (out []byte) {
		for _, p := range ps {
			out = append(out, coords(p.X, p.Y)...)
		}
		return out
	}
	g2s := func(ps ...curve.G2Affine) (out []byte) {
		for _, p := range ps {
			out = append(out, coords(p.X.A0, p.X.A1, p.Y.A0, p.Y.A1)...)
		}
		return out
	}
	q := fp.Modulus().FillBytes(make([]byte, 32))
	slices.Reverse(q)
	b.Write(slices.Concat([]byte("ptau"), u32(1), u32(6)))
	for i, body := range [][]byte{slices.Concat(u32(32), q, u32(power), u32(power)), g1s(c.G1.Tau), g2s(c.G2.Tau...),
		g1s(c.G1.AlphaTau), g1s(c.G1.BetaTau), g2s(c.G2.Beta)} {
		b.Write(slices.Concat(u32(uint32(i+1)), binary.LittleEndian.AppendUint64(nil, uint64(len(body))), body))
	}
	return os.WriteFile(path, b.Bytes(), 0o644)
}

// Phase 2 over a phase-1 file: initialised, two contributions, verified (and a chain missing its first refused),
// sealed; its keys prove and verify. A phase-1 file with a point moved is refused.
func TestCeremony(t *testing.T) {
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, wits, _ := fixture(t, "arith")
	ccs := compiled(t, list, 0, false)
	if err := save(at("circuit"), ccs); err != nil {
		t.Fatal(err)
	}
	n := ecc.NextPowerOfTwo(uint64(ccs.GetNbConstraints()))
	p1 := mpcsetup.NewPhase1(n)
	p1.Contribute()
	srs := p1.Seal([]byte("phase 1's beacon"))
	if err := writePtau(at("ptau"), &srs, uint32(bits.TrailingZeros64(n))); err != nil {
		t.Fatal(err)
	}
	cli(t, "p2-init", at("circuit"), at("ptau"), at("c0"))
	cli(t, "p2-contribute", at("c0"), at("c1"))
	cli(t, "p2-contribute", at("c1"), at("c2"))
	cli(t, "p2-verify", at("circuit"), at("ptau"), at("c1"), at("c2"))
	if run([]string{"p2-verify", at("circuit"), at("ptau"), at("c2")}, io.Discard) == nil {
		t.Fatal("a chain without its first contribution")
	}
	cli(t, "p2-final", at("circuit"), at("ptau"), "0123abcd", at("pk"), at("vk"), at("c1"), at("c2"))
	pk, vk := groth16.NewProvingKey(ecc.BN254), groth16.NewVerifyingKey(ecc.BN254)
	if err := errors.Join(load(at("pk"), pk), load(at("vk"), vk)); err != nil {
		t.Fatal(err)
	}
	w := witnessOf(t, list, 0, false, wits[0][0], nil, new(big.Int))
	pub, _ := w.Public()
	proof, err := groth16.Prove(ccs, pk, w)
	if err != nil || groth16.Verify(proof, vk, pub) != nil {
		t.Fatal("the ceremony's keys", err)
	}
	srs.G1.Tau[1] = srs.G1.Tau[2]
	if writePtau(at("ptau"), &srs, uint32(bits.TrailingZeros64(n))) != nil ||
		run([]string{"p2-init", at("circuit"), at("ptau"), at("c0")}, io.Discard) == nil {
		t.Fatal("a phase 1 with a point moved")
	}
}
