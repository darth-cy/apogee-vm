package main

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"

	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/hash/mimc"
	"github.com/consensys/gnark/std/multicommit"
)

// W's record (verifier_core::wrap, W17): seven bytes a lane, least first, the top byte zero. The 504 fixed bytes, in
// 72 lanes, are fam (bytes 0–63), the identity (64–127), (ρ*, s*), then |input| and |journal| as u32 little-endian
// (496 and 500); the input follows in 44 lanes, then the journal.
const (
	fixedLanes   = 72
	inputLanes   = 44
	journalLanes = 2340 // W's class: 16,380 bytes
	inputLen     = 308  // the vault's input, always (IApogeeVerifier)
	recordLanes  = fixedLanes + inputLanes + journalLanes
	journalAt    = 7 * (fixedLanes + inputLanes)
	prefixLen    = 16 + 64 + 64 + 4 + inputLen // tag ‖ fam ‖ identity ‖ u32be(|input|) ‖ input
)

var tag = []byte("apogee-vm/eth/v1")

// message is d's preimage from record lanes: tag ‖ fam ‖ identity ‖ u32be(308) ‖ input ‖ journal, refusing a lane at
// or above 2^56, an input of any length but 308 and a journal past its lanes.
func message(record []uint64) ([]byte, error) {
	b := make([]byte, 0, 8*len(record))
	for _, x := range record {
		if x >= 1<<56 {
			return nil, errors.New("a record lane at or above 2^56")
		}
		b = binary.LittleEndian.AppendUint64(b, x)
		b = b[:len(b)-1]
	}
	if len(record) < fixedLanes+inputLanes || binary.LittleEndian.Uint32(b[496:]) != inputLen {
		return nil, errors.New("the record's input is not 308 bytes")
	}
	n := int(binary.LittleEndian.Uint32(b[500:]))
	if n > len(b)-journalAt {
		return nil, errors.New("the record's journal passes its lanes")
	}
	m := append(append([]byte{}, tag...), b[:128]...)
	m = binary.BigEndian.AppendUint32(m, inputLen)
	m = append(m, b[7*fixedLanes:7*fixedLanes+inputLen]...)
	return append(m, b[journalAt:journalAt+n]...), nil
}

// statement is d: m's SHA-256, its top 3 bits cleared.
func statement(m []byte) *big.Int {
	h := sha256.Sum256(m)
	h[0] &= 0x1f
	return new(big.Int).SetBytes(h[:])
}

func init() { // prefixHint and lastHint circuit.go registers
	solver.RegisterHint(bytesHint, chunksHint, splitHint, countHint)
}

// prefixHint is e_j = [j < n] for each output j.
func prefixHint(_ *big.Int, in, out []*big.Int) error {
	for j := range out {
		out[j].SetUint64(0)
		if in[0].Cmp(big.NewInt(int64(j))) > 0 {
			out[j].SetUint64(1)
		}
	}
	return nil
}

// lastHint is s_k = [k = ⌈(L + 9)/64⌉ − 1 − in[1]], the one-hot block where a message of L bytes ends.
func lastHint(_ *big.Int, in, out []*big.Int) error {
	k := (in[0].Int64()+9+63)/64 - 1 - in[1].Int64()
	for j := range out {
		out[j].SetUint64(0)
		if int64(j) == k {
			out[j].SetUint64(1)
		}
	}
	return nil
}

// bytesHint is in[0]'s low len(out) bytes, least first.
func bytesHint(_ *big.Int, in, out []*big.Int) error {
	x := new(big.Int).Set(in[0])
	for i := range out {
		out[i].And(x, big.NewInt(0xff))
		x.Rsh(x, 8)
	}
	return nil
}

// chunksHint is in[0] mod 2^32's chunks, chunk i its bits from in[2+i] up to the next or 32: their values, but the
// last's when in[1] is 0, then the spreads of those wider than a bit.
func chunksHint(_ *big.Int, in, out []*big.Int) error {
	x := new(big.Int).Mod(in[0], big.NewInt(1<<32)).Uint64()
	at := in[2:]
	values := len(at)
	if in[1].Sign() == 0 {
		values--
	}
	k := values
	for i := range at {
		o, end := at[i].Uint64(), uint64(32)
		if i+1 < len(at) {
			end = at[i+1].Uint64()
		}
		c := x >> o & (1<<(end-o) - 1)
		if i < values {
			out[i].SetUint64(c)
		}
		if end-o > 1 {
			out[k].SetUint64(spread(c))
			k++
		}
	}
	return nil
}

// splitHint is a spread sum S's halves (in[0], each base-4 digit below 4): the wanted half n — the digits' high bits
// when in[1] is 1, their low bits else — as n's 16-bit halves and their spreads, then the other half's low 16 bits'
// spread.
func splitHint(_ *big.Int, in, out []*big.Int) error {
	if !in[0].IsUint64() {
		return errors.New("a spread sum at or above 2^64")
	}
	n, o := compact(in[0].Uint64()), compact(in[0].Uint64()>>1)
	if in[1].Sign() != 0 {
		n, o = o, n
	}
	out[0].SetUint64(n & 0xffff)
	out[1].SetUint64(n >> 16)
	out[2].SetUint64(spread(n & 0xffff))
	out[3].SetUint64(spread(n >> 16))
	out[4].SetUint64(spread(o & 0xffff))
	return nil
}

// The tables other than the pair tables, as countHint numbers them.
const (
	spreadTable = 32
	byteTable   = 33
)

// countHint is a table's multiplicities, each row's count among the queries in[1:]: in[0] is the table, a pair
// table's width w (a query its x, the rows x below 2^w), spreadTable (a query a spread, its row the value spread) or
// byteTable. A query off its table is an error.
func countHint(_ *big.Int, in, out []*big.Int) error {
	m := make([]uint64, len(out))
	for _, q := range in[1:] {
		x := q.Uint64()
		if in[0].Int64() == spreadTable {
			if x = compact(x); spread(x) != q.Uint64() {
				x = uint64(len(m))
			}
		}
		if !q.IsUint64() || x >= uint64(len(m)) {
			return errors.New("a lookup off its table")
		}
		m[x]++
	}
	for i := range out {
		out[i].SetUint64(m[i])
	}
	return nil
}

// spread16 is each 16-bit y's spread, its bit i at bit 2i. In a sum of spreads each base-4 digit counts the summands'
// ones there: its low bit is their XOR; its high bit, of two, their AND, of three, their majority.
var spread16 = func() (t [1 << 16]uint32) {
	for y := range t {
		for i := range 16 {
			t[y] |= uint32(y>>i&1) << (2 * i)
		}
	}
	return t
}()

// spread is x's spread, x below 2^32.
func spread(x uint64) uint64 { return uint64(spread16[x&0xffff]) | uint64(spread16[x>>16&0xffff])<<32 }

// compact is spread's inverse: the value of s's even bits.
func compact(s uint64) (x uint64) {
	for i := range 32 {
		x |= (s >> (2 * i) & 1) << i
	}
	return x
}

// tables collects the digest's lookups: pairs[w], for w from 2 to 16, the queries (x, s) of the table of rows
// (x, spread(x)) for x below 2^w; spread those of the rows spread(y) for y below 2^16; bytes those of the rows 0 to
// 255. build proves them once the circuit is defined.
type tables struct {
	api    frontend.API
	pairs  [17][2][]frontend.Variable
	spread []frontend.Variable
	bytes  []frontend.Variable
}

func newTables(api frontend.API) *tables {
	t := &tables{api: api}
	api.Compiler().Defer(t.build)
	return t
}

// constant is x's value if x is a constant, which must be below 2^64.
func (t *tables) constant(x frontend.Variable) (uint64, bool) {
	c, ok := t.api.Compiler().ConstantValue(x)
	if !ok {
		return 0, false
	}
	if !c.IsUint64() {
		panic("a constant lookup off its table")
	}
	return c.Uint64(), true
}

// pair holds x below 2^w and s its spread; for w = 1, s must be x, a bit its own spread.
func (t *tables) pair(w int, x, s frontend.Variable) {
	cx, okx := t.constant(x)
	cs, oks := t.constant(s)
	switch {
	case okx && oks:
		if cx>>w != 0 || cs != spread(cx) {
			panic("a constant pair off its table")
		}
	case w == 1:
		t.api.AssertIsBoolean(x)
	default:
		t.pairs[w][0] = append(t.pairs[w][0], x)
		t.pairs[w][1] = append(t.pairs[w][1], s)
	}
}

// spread16 holds s the spread of a value below 2^16.
func (t *tables) spread16(s frontend.Variable) {
	if c, ok := t.constant(s); !ok {
		t.spread = append(t.spread, s)
	} else if c>>32 != 0 || spread(compact(c)) != c {
		panic("a constant spread off its table")
	}
}

// byte holds b below 2^8.
func (t *tables) byte(b frontend.Variable) {
	if c, ok := t.constant(b); !ok {
		t.bytes = append(t.bytes, b)
	} else if c >= 256 {
		panic("a constant byte off its table")
	}
}

// build proves the lookups, a log-derivative argument a table (Haböck, ePrint 2022/1530). The queries' wires and each
// table's multiplicities m, from countHint, are committed, in the circuit's one commitment, through multicommit; with
// α the challenge it gives and β = MiMC(α), Σ_x m_x/(α − row_x) = Σ_q 1/(α − q) for each table, a pair compressed as
// x + β·s. A query off its table is a pole of the right side, as a rational function of α, that the left lacks,
// whatever the m, there being fewer queries than r: the two sides meet at α with probability at most (rows +
// queries)/r. An off-table pair compresses to a row for at most one β a row. A row costs a constraint, a query one,
// a pair query two.
func (t *tables) build(api frontend.API) error {
	type table struct {
		kind  int
		rows  int
		x, s  []frontend.Variable
		mults []frontend.Variable
	}
	var all []table
	for w := range t.pairs {
		if len(t.pairs[w][0]) > 0 {
			all = append(all, table{kind: w, rows: 1 << w, x: t.pairs[w][0], s: t.pairs[w][1]})
		}
	}
	if len(t.spread) > 0 {
		all = append(all, table{kind: spreadTable, rows: 1 << 16, x: t.spread})
	}
	if len(t.bytes) > 0 {
		all = append(all, table{kind: byteTable, rows: 256, x: t.bytes})
	}
	if len(all) == 0 {
		return nil
	}
	var committed []frontend.Variable
	for i := range all {
		all[i].mults = hint(api, countHint, all[i].rows, append([]frontend.Variable{all[i].kind}, all[i].x...)...)
		committed = append(append(append(committed, all[i].x...), all[i].s...), all[i].mults...)
	}
	multicommit.WithCommitment(api, func(api frontend.API, alpha frontend.Variable) error {
		h, err := mimc.NewMiMC(api)
		if err != nil {
			return err
		}
		h.Write(alpha)
		beta := h.Sum()
		for _, tb := range all {
			row := func(x int) frontend.Variable {
				switch tb.kind {
				case spreadTable:
					return spread(uint64(x))
				case byteTable:
					return x
				}
				return api.Add(x, api.Mul(beta, spread(uint64(x))))
			}
			left := make([]frontend.Variable, tb.rows)
			for x := range tb.rows {
				left[x] = api.DivUnchecked(tb.mults[x], api.Sub(alpha, row(x)))
			}
			right := make([]frontend.Variable, len(tb.x))
			for j, x := range tb.x {
				if tb.s != nil {
					x = api.Add(x, api.Mul(beta, tb.s[j]))
				}
				right[j] = api.Sub(alpha, x)
			}
			if b, ok := api.(frontend.BatchInverter); ok {
				right = b.BatchInvert(right)
			} else {
				for j := range right {
					right[j] = api.Inverse(right[j])
				}
			}
			api.AssertIsEqual(tree(api, left), tree(api, right))
		}
		return nil
	}, committed...)
	return nil
}

// tree is the sum of xs, added pairwise.
func tree(api frontend.API, xs []frontend.Variable) frontend.Variable {
	for len(xs) > 1 {
		for i := range len(xs) / 2 {
			xs[i] = api.Add(xs[2*i], xs[2*i+1])
		}
		if len(xs)%2 == 1 {
			xs[len(xs)/2] = xs[len(xs)-1]
		}
		xs = xs[:(len(xs)+1)/2]
	}
	return xs[0]
}

// Where a word's chunks start, for its uses: Σ0's rotations (2, 13, 22), and 29 where d's top 3 bits are cleared;
// Σ1's (6, 11, 25); σ0's (7, 18, and its shift, 3); σ1's (17, 19, and 10); both σs'; two halves.
var (
	atA   = []int{0, 2, 13, 22}
	atA0  = []int{0, 2, 13, 22, 29}
	atE   = []int{0, 6, 11, 25}
	atS0  = []int{0, 3, 7, 18}
	atS1  = []int{0, 10, 17, 19}
	atS01 = []int{0, 3, 7, 10, 17, 18, 19}
	atH   = []int{0, 16}
)

// word is a 32-bit word: its value v, below 2^32, and, unless it is a constant or only a value, its chunks, chunk i
// its bits from at[i] up to the next or 32, d[i] its value and s[i] its spread.
type word struct {
	v    frontend.Variable
	at   []int
	d, s []frontend.Variable
}

// sha is the digest's SHA-256 over words: each bitwise operation through spreads, each value bounded by lookups.
type sha struct {
	api frontend.API
	t   *tables
}

func (g *sha) constant(x frontend.Variable) (uint64, bool) {
	c, ok := g.api.Compiler().ConstantValue(x)
	if !ok {
		return 0, false
	}
	return c.Uint64(), true
}

// over is the field's 1/2^k.
var over = func() (o [49]*big.Int) {
	for k := range o {
		o[k] = new(big.Int).ModInverse(pow2(k), r)
	}
	return o
}()

// rot is the spread of x rotated right by r, or shifted right by r when shr: its chunks' spreads, each moved, so a
// chunk of x must start at r.
func (g *sha) rot(x word, r int, shr bool) frontend.Variable {
	if c, ok := g.constant(x.v); ok {
		y := uint32(c)>>r | uint32(c)<<(32-r)
		if shr {
			y = uint32(c) >> r
		}
		return spread(uint64(y))
	}
	found, t := false, make([]frontend.Variable, 0, len(x.at))
	for i, o := range x.at {
		found = found || o == r
		p := o - r
		if p < 0 {
			if shr {
				continue
			}
			p += 32
		}
		t = append(t, g.api.Mul(x.s[i], pow2(2*p)))
	}
	if !found {
		panic(fmt.Sprintf("a rotation by %d off the word's chunks %v", r, x.at))
	}
	return sum(g.api, t...)
}

// spreadOf is x's spread.
func (g *sha) spreadOf(x word) frontend.Variable { return g.rot(x, 0, false) }

// split is the value of the low bits (want 0: the summands' XOR) or the high bits (want 1: of two, their AND, of
// three, their majority) of S's base-4 digits, S a sum of at most three spreads. The wanted half n's 16-bit halves,
// with their spreads, are in the 16-bit pair table, the other half o's two 16-bit spreads in the spread table, the
// second S less the rest. So S = spread(n) + 2·spread(o) (2·spread(n) + spread(o)), both sides below 3·2^64 < r,
// holds over the integers, each digit n_j + 2·o_j (2·n_j + o_j) below 4: S's digits fix n's bits.
func (g *sha) split(S frontend.Variable, want int) frontend.Variable {
	api := g.api
	if c, ok := g.constant(S); ok {
		return compact(c >> want)
	}
	h := hint(api, splitHint, 5, S, want)
	g.t.pair(16, h[0], h[2])
	g.t.pair(16, h[1], h[3])
	sn := api.Add(h[2], api.Mul(h[3], pow2(32)))
	var so frontend.Variable
	if want == 1 {
		so = api.Sub(S, api.Mul(sn, 2))
	} else {
		so = api.Mul(api.Sub(S, sn), over[1])
	}
	g.t.spread16(h[4])
	g.t.spread16(api.Mul(api.Sub(so, h[4]), over[32]))
	return api.Add(h[0], api.Mul(h[1], 1<<16))
}

// word is X mod 2^32 with its chunks at at, or, for at nil, only its value, by its bytes: X a sum of values below
// 2^32, below 256·2^32 with carry, below 2^32 without. Each chunk is in the pair table of its width with its spread,
// a 1-bit chunk a bit, a byte in the byte table. With carry, c = (X − w)/2^32 is in the byte table, w the chunks'
// sum: X = w + 2^32·c over the integers, both sides below 2^41, so w is X mod 2^32. Without, the top chunk is X less
// the rest over 2^at: X = w over the integers, so the chunks are X's.
func (g *sha) word(X frontend.Variable, at []int, carry bool) word {
	api := g.api
	if c, ok := g.constant(X); ok {
		return word{v: c & (1<<32 - 1)}
	}
	bytes := at == nil
	if bytes {
		at = []int{0, 8, 16, 24}
	}
	width := func(i int) int {
		if i+1 < len(at) {
			return at[i+1] - at[i]
		}
		return 32 - at[i]
	}
	values, spreads := len(at), 0
	if !carry {
		values--
	}
	var h []frontend.Variable
	if bytes {
		h = hint(api, bytesHint, values, X)
	} else {
		ins := []frontend.Variable{X, 0}
		if carry {
			ins[1] = 1
		}
		for i, o := range at {
			ins = append(ins, o)
			if width(i) > 1 {
				spreads++
			}
		}
		h = hint(api, chunksHint, values+spreads, ins...)
	}
	x := word{at: at, d: h[:values:values]}
	terms := make([]frontend.Variable, values)
	for i := range values {
		terms[i] = api.Mul(x.d[i], pow2(at[i]))
	}
	w := sum(api, terms...)
	if carry {
		x.v = w
		g.t.byte(api.Mul(api.Sub(X, w), over[32]))
	} else {
		x.v = X
		x.d = append(x.d, api.Mul(api.Sub(X, w), over[at[values]]))
	}
	if bytes {
		for _, b := range x.d {
			g.t.byte(b)
		}
		return word{v: x.v}
	}
	k := values
	x.s = make([]frontend.Variable, len(at))
	for i := range at {
		if width(i) == 1 {
			x.s[i] = x.d[i]
		} else {
			x.s[i] = h[k]
			k++
		}
		g.t.pair(width(i), x.d[i], x.s[i])
	}
	return x
}

// SHA-256's initial state and round constants.
var (
	iv     = [8]uint32{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}
	roundK = [64]uint32{
		0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
		0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
		0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
		0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
		0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
		0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
		0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
		0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
	}
)

// ones is the spread of 2^32 − 1.
var ones = spread(1<<32 - 1)

// compress is SHA-256's compression function: m's words 1 to 13 with σ0's chunks, 14 and 15 with both σs', h's a
// with Σ0's, e with Σ1's, b, c, f and g with any. The schedule's and the rounds' sums are words, mod 2^32; σ0, σ1, Σ0
// and Σ1 the XOR of three spreads moved, Maj the majority of three, Ch the AND of e and f plus the AND of ¬e and g,
// ¬e's spread ones less e's.
func (g *sha) compress(h [8]word, m [16]word) [8]word {
	api := g.api
	w := append([]word{}, m[:]...)
	for t := 16; t < 64; t++ {
		at := atS01 // w[t] is σ0's at t + 15 if that is below 64, σ1's at t + 2
		switch {
		case t > 61:
			at = nil
		case t > 48:
			at = atS1
		}
		s0 := g.split(api.Add(g.rot(w[t-15], 7, false), g.rot(w[t-15], 18, false), g.rot(w[t-15], 3, true)), 0)
		s1 := g.split(api.Add(g.rot(w[t-2], 17, false), g.rot(w[t-2], 19, false), g.rot(w[t-2], 10, true)), 0)
		w = append(w, g.word(api.Add(s1, w[t-7].v, s0, w[t-16].v), at, true))
	}
	s := h
	for t := range 64 {
		a, b, c, d, e, f, gg, hh := s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]
		S1 := g.split(api.Add(g.rot(e, 6, false), g.rot(e, 11, false), g.rot(e, 25, false)), 0)
		ch := api.Add(g.split(api.Add(g.spreadOf(e), g.spreadOf(f)), 1),
			g.split(api.Add(api.Sub(ones, g.spreadOf(e)), g.spreadOf(gg)), 1))
		S0 := g.split(api.Add(g.rot(a, 2, false), g.rot(a, 13, false), g.rot(a, 22, false)), 0)
		maj := g.split(api.Add(g.spreadOf(a), g.spreadOf(b), g.spreadOf(c)), 1)
		t1 := api.Add(hh.v, S1, ch, roundK[t], w[t].v)
		atA, atE := atA, atE
		if t == 63 { // the last a and e: only their values
			atA, atE = nil, nil
		}
		s = [8]word{g.word(api.Add(t1, S0, maj), atA, true), a, b, c, g.word(api.Add(d.v, t1), atE, true), e, f, gg}
	}
	for i, at := range [8][]int{atA0, atH, atH, nil, atE, atH, atH, nil} {
		h[i] = g.word(api.Add(h[i].v, s[i].v), at, true)
	}
	return h
}

// digest is d in the circuit, from the record's lanes: each lane's seven bytes in the byte table, the seventh the
// lane less the rest over 2^48, which holds the lane below 2^56; |input| held to 308; the message's bytes with the
// journal's length n from the record, its bytes past n zeroed, 0x80 at its end and its bit length in the last word
// of the block where it ends; SHA-256 over every block it may reach, and the state after the last selected, its top
// 3 bits cleared.
func digest(api frontend.API, record []frontend.Variable) frontend.Variable {
	g := &sha{api: api, t: newTables(api)}
	var bytes []frontend.Variable // the record's bytes
	for _, lane := range record {
		b := hint(api, bytesHint, 6, lane)
		t := make([]frontend.Variable, 6)
		for j := range 6 {
			g.t.byte(b[j])
			t[j] = api.Mul(b[j], pow2(8*j))
		}
		b = append(b, api.Mul(api.Sub(lane, sum(api, t...)), over[48]))
		g.t.byte(b[6])
		bytes = append(bytes, b...)
	}
	number := func(at int) frontend.Variable { // the u32 at byte `at`, little-endian
		return api.Add(bytes[at], api.Mul(bytes[at+1], 1<<8), api.Mul(bytes[at+2], 1<<16), api.Mul(bytes[at+3], 1<<24))
	}
	api.AssertIsEqual(number(496), inputLen)
	n, most := number(500), len(bytes)-journalAt

	// e_j = [j < n]: with e_−1 = 1 and e_most = 0, each δ_j = e_(j−1) − e_j a bit; they sum to 1, so one is, the e_j
	// are bits, non-increasing, and their sum, n, is at most most.
	e := hint(api, prefixHint, most, n)
	ej := func(j int) frontend.Variable {
		switch {
		case j < 0:
			return 1
		case j >= most:
			return 0
		}
		return e[j]
	}
	for j := 0; j <= most; j++ {
		api.AssertIsBoolean(api.Sub(ej(j-1), ej(j)))
	}
	api.AssertIsEqual(sum(api, e...), n)

	var msg []frontend.Variable
	for _, c := range tag {
		msg = append(msg, c)
	}
	msg = append(msg, bytes[:128]...)
	msg = append(msg, 0, 0, inputLen>>8, inputLen&0xff)
	msg = append(msg, bytes[7*fixedLanes:7*fixedLanes+inputLen]...)
	for j := 0; j <= most; j++ {
		var b frontend.Variable = 0
		if j < most {
			b = api.Mul(bytes[journalAt+j], e[j])
		}
		msg = append(msg, api.Add(b, api.Mul(api.Sub(ej(j-1), ej(j)), 0x80))) // 0x80 where the journal ends
	}
	blocks, first := (prefixLen+most+9+63)/64, (prefixLen+9+63)/64-1
	for len(msg) < 64*blocks {
		msg = append(msg, 0)
	}

	// L = prefixLen + n bytes; s_k = [the message ends in block first + k]: 64(k + first + 1) − L − 9 in [0, 64), so
	// s_k is e_(end−64) − e_end, end the largest n that block ends.
	length := api.Add(n, prefixLen)
	s := hint(api, lastHint, blocks-first, length, first)
	for k := range s {
		end := 64*(k+first+1) - prefixLen - 9
		api.AssertIsEqual(s[k], api.Sub(ej(end-64), ej(end)))
	}

	var h [8]word
	for i, x := range iv {
		h[i] = word{v: x}
	}
	var d []frontend.Variable
	for k := range blocks {
		var m [16]word
		for i := range m {
			at := 4 * (16*k + i)
			v := api.Add(api.Mul(msg[at], 1<<24), api.Mul(msg[at+1], 1<<16), api.Mul(msg[at+2], 1<<8), msg[at+3])
			if i == 15 && k >= first {
				v = api.Add(v, api.Mul(s[k-first], api.Mul(length, 8))) // 8L, over the last block's zero bytes
			}
			switch {
			case i == 0: // only its value, by its bytes
				m[i] = word{v: v}
			case i < 14:
				m[i] = g.word(v, atS0, false)
			default:
				m[i] = g.word(v, atS01, false)
			}
		}
		h = g.compress(h, m)
		if k >= first { // the state's low 253 bits: h0's but its top chunk, and the other words
			t := []frontend.Variable{api.Mul(api.Sub(h[0].v, api.Mul(h[0].d[4], pow2(29))), pow2(224))}
			for w := 1; w < 8; w++ {
				t = append(t, api.Mul(h[w].v, pow2(32*(7-w))))
			}
			d = append(d, api.Mul(s[k-first], sum(api, t...)))
		}
	}
	return sum(api, d...)
}
