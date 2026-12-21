package main

import (
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"

	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/multicommit"
)

// Circuit is an op list's: its wires, each op's value and checks (docs/spec/recursion.md §6.7), over the witness, the
// data tape's and W's record's lanes; and, when it hashes, d of the record, its one public input.
type Circuit struct {
	D      frontend.Variable `gnark:",public"`
	Data   []frontend.Variable
	Record []frontend.Variable

	list []op
	hash bool
}

// newCircuit is list's circuit over a record of so many lanes, the data tape as long as the list reads, hashing d
// when hash is set; the CLI compiles W's (recordLanes, hashing).
func newCircuit(list []op, records int, hash bool) (*Circuit, error) {
	if hash && records < fixedLanes+inputLanes {
		return nil, errors.New("a record without its fixed lanes and input")
	}
	for i, o := range list {
		if o.code == opRecord && int(o.a[0]) >= records {
			return nil, fmt.Errorf("op %d: no record lane %d", i, o.a[0])
		}
	}
	return &Circuit{list: list, hash: hash, Data: make([]frontend.Variable, inputs(list)),
		Record: make([]frontend.Variable, records)}, nil
}

// inputs is how many data lanes list reads: its highest INPUT lane and one.
func inputs(list []op) (n int) {
	for _, o := range list {
		if o.code == opInput {
			n = max(n, int(o.a[0])+1)
		}
	}
	return n
}

// assign sets the witness: the data tape's first lanes, the record's and d.
func (c *Circuit) assign(data, record []uint64, d *big.Int) error {
	if len(data) < len(c.Data) || len(record) != len(c.Record) {
		return fmt.Errorf("the witness has %d data and %d record lanes, the circuit reads %d and %d",
			len(data), len(record), len(c.Data), len(c.Record))
	}
	for i := range c.Data {
		c.Data[i] = data[i]
	}
	for i := range c.Record {
		c.Record[i] = record[i]
	}
	c.D = d
	return nil
}

// Define holds each op to its definition, adding only what that requires: the back end placed every reduction and
// range check. The circuit's one range checker is made first, so that its lookups join the circuit's one commitment
// before any other gadget's can close it.
func (c *Circuit) Define(api frontend.API) error {
	checker(api)
	w := make([]frontend.Variable, 0, len(c.list))
	for _, o := range c.list {
		x := func(j int) frontend.Variable { return w[o.a[j]] }
		switch o.code {
		case opConst:
			w = append(w, o.k)
		case opInput:
			w = append(w, c.Data[o.a[0]])
		case opRecord:
			w = append(w, c.Record[o.a[0]])
		case opAdd:
			w = append(w, api.Add(x(0), x(1)))
		case opSub:
			w = append(w, api.Sub(x(0), x(1)))
		case opMul:
			w = append(w, api.Mul(x(0), x(1)))
		case opDiv:
			w = append(w, hint(api, divHint, 1, x(0), x(1))...)
		case opInv:
			w = append(w, hint(api, invHint, 1, x(0))...)
		case opRange:
			rangeCheck(api, x(0), int(o.a[1]))
		case opEqual:
			api.AssertIsEqual(x(0), x(1))
		case opPerm:
			s := permute(api, [3]frontend.Variable{x(0), x(1), x(2)})
			w = append(w, s[:]...)
		case opHalves:
			lo, hi := halves(api, x(0))
			w = append(w, lo, hi)
		case opLin:
			// One linear combination, no constraint a term: gnark makes one of 300 terms or more a wire by one.
			s := make([]frontend.Variable, len(o.terms)+2)
			s[0], s[1] = 0, 0
			for j, t := range o.terms {
				s[j+2] = api.Mul(w[t.w], t.k)
			}
			w = append(w, api.Add(s[0], s[1], s[2:]...))
		}
	}
	if c.hash {
		api.AssertIsEqual(c.D, digest(api, c.Record))
	}
	return nil
}

func init() {
	solver.RegisterHint(divHint, invHint, bitsHint, halvesHint, prefixHint, lastHint, limbsHint, countsHint)
}

var (
	p64    = new(big.Int).SetUint64(1<<64 - 59) // A64's p
	two127 = new(big.Int).Lsh(big.NewInt(1), 127)
	// r = rHi·2^127 + rLo
	rHi, rLo = new(big.Int).Rsh(r, 127), new(big.Int).Mod(r, two127)
)

// divHint is DIV's ⌊A/d⌋, d a nonzero constant.
func divHint(_ *big.Int, in, out []*big.Int) error {
	out[0].Quo(in[0], in[1])
	return nil
}

// invHint is INV's (A mod p)⁻¹ mod p, 0 for 0.
func invHint(_ *big.Int, in, out []*big.Int) error {
	if out[0].ModInverse(new(big.Int).Mod(in[0], p64), p64) == nil {
		out[0].SetUint64(0)
	}
	return nil
}

// bitsHint is A's low bits, least first.
func bitsHint(_ *big.Int, in, out []*big.Int) error {
	for i := range out {
		out[i].SetUint64(uint64(in[0].Bit(i)))
	}
	return nil
}

// halvesHint is HALVES's lo and hi, and the borrow of r − 1 − A's low half.
func halvesHint(_ *big.Int, in, out []*big.Int) error {
	out[0].Mod(in[0], two127)
	out[1].Rsh(in[0], 127)
	out[2].SetUint64(0)
	if out[0].Cmp(rLo) >= 0 {
		out[2].SetUint64(1)
	}
	return nil
}

func hint(api frontend.API, f solver.Hint, n int, in ...frontend.Variable) []frontend.Variable {
	out, err := api.Compiler().NewHint(f, n, in...)
	if err != nil {
		panic(err)
	}
	return out
}

// sum is the linear combination of xs, free.
func sum(api frontend.API, xs ...frontend.Variable) frontend.Variable {
	switch len(xs) {
	case 0:
		return 0
	case 1:
		return xs[0]
	}
	return api.Add(xs[0], xs[1], xs[2:]...)
}

// pow2 is 2^i.
func pow2(i int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(i)) }

// bitsOf holds v below 2^k, k below 254, by its k bits, least first, which it returns: k + 1 constraints, none for a
// constant. It is for a value whose bits are used; a bound alone is rangeCheck's, a few constraints.
func bitsOf(api frontend.API, v frontend.Variable, k int) []frontend.Variable {
	b := make([]frontend.Variable, k)
	if c, ok := api.Compiler().ConstantValue(v); ok {
		for i := range b {
			b[i] = c.Bit(i)
		}
	} else if k > 0 {
		b = hint(api, bitsHint, k, v)
	}
	terms := make([]frontend.Variable, k)
	for i := range b {
		api.AssertIsBoolean(b[i])
		terms[i] = api.Mul(b[i], pow2(i))
	}
	api.AssertIsEqual(sum(api, terms...), v)
	return b
}

// halves is HALVES: lo and hi below 2^127, lo + 2^127·hi = A, and that sum below r as integers, r − 1 − A being
// y·2^127 + x for x and y below 2^127 and a borrow bit c: x = rLo − 1 − lo + 2^127·c, y = rHi − hi − c. Its four
// bounds are the range checker's.
func halves(api frontend.API, a frontend.Variable) (lo, hi frontend.Variable) {
	h := hint(api, halvesHint, 3, a)
	lo, hi, c := h[0], h[1], h[2]
	rangeCheck(api, lo, 127)
	rangeCheck(api, hi, 127)
	api.AssertIsBoolean(c)
	api.AssertIsEqual(api.Add(lo, api.Mul(hi, two127)), a)
	rangeCheck(api, api.Add(api.Sub(new(big.Int).Sub(rLo, big.NewInt(1)), lo), api.Mul(c, two127)), 127)
	rangeCheck(api, api.Sub(rHi, hi, c), 127)
	return lo, hi
}

// checker is the circuit's one range checker, the way into it for every range check of the circuit, the op list's
// and digest.go's alike, by rangeCheck or by its Check: each value's limbs looked up in tables of small integers
// (lookups.commit). The builder keeps one a compile in its key-value store, so each call returns the same one; Define
// makes it first, so that its lookups join the circuit's one commitment before any other gadget's can close it.
func checker(api frontend.API) frontend.Rangechecker {
	kv := api.Compiler().(interface {
		SetKeyValue(key, value any)
		GetKeyValue(key any) any
	})
	if l, ok := kv.GetKeyValue(lookupsKey{}).(*lookups); ok {
		return l
	}
	l := &lookups{api: api}
	kv.SetKeyValue(lookupsKey{}, l)
	api.Compiler().Defer(l.commit)
	return l
}

// rangeCheck holds v below 2^k, v's canonical value, by the circuit's one checker.
func rangeCheck(api frontend.API, v frontend.Variable, k int) {
	checker(api).Check(v, k)
}

type lookupsKey struct{}

// lookups is the circuit's range checks of 2 to 253 bits, each a value and its width k, until they are drawn.
type lookups struct {
	api    frontend.API
	v      []frontend.Variable
	k      []int
	closed bool
}

// Check holds v below 2^k, v's canonical value: nothing from k = 254, every value being below r < 2^254; nothing for
// a constant, the compile refused for one at or above 2^k; v = 0 for k = 0 and v·(1 − v) = 0 for k = 1; else
// lookups, made once Define is done.
func (l *lookups) Check(v frontend.Variable, k int) {
	if k >= 254 {
		return
	}
	if c, ok := l.api.Compiler().ConstantValue(v); ok {
		if c.BitLen() > k {
			panic(fmt.Sprintf("a constant %v held below 2^%d", c, k))
		}
		return
	}
	switch {
	case k < 0:
		panic(fmt.Sprintf("a range check of %d bits", k))
	case k == 0:
		l.api.AssertIsEqual(v, 0)
	case k == 1:
		l.api.AssertIsBoolean(v)
	case l.closed:
		panic("a range check after the lookups")
	default:
		l.v, l.k = append(l.v, v), append(l.k, k)
	}
}

// lookupWidth is the limbs' width b for checks of the widths ks, the fewest constraints over b from 2 to 20: a check
// of k bits ⌈k/b⌉, one a limb; a table of the integers below 2^w, for w = b and each top width k − b(⌈k/b⌉ − 1),
// 2^w + 1; the smallest b of equals.
func lookupWidth(ks []int) int {
	n := map[int]int{}
	for _, k := range ks {
		n[k]++
	}
	best, least := 0, 0
	for b := 2; b <= 20; b++ {
		widths, cost := map[int]bool{}, 0
		for k, c := range n {
			m := (k + b - 1) / b
			widths[k-b*(m-1)] = true
			if m > 1 {
				widths[b] = true
			}
			cost += c * m
		}
		for w := range widths {
			cost += 1<<w + 1
		}
		if best == 0 || cost < least {
			best, least = b, cost
		}
	}
	return best
}

// commit holds each value v below 2^k, k = b(n − 1) + w, 1 ≤ w ≤ b, by n lookups: its n − 1 low limbs l_j, hinted, in
// the table of the integers below 2^b, and its top t = (v − Σ l_j·2^(bj))·2^(−b(n−1)), no wire but a sum of them, in
// the table of those below 2^w, each width its own table. Each lookup is one constraint, (x − q)·u = 1 for the query
// q and its inverse u; each table T, with its queries Q, Σ_{e∈T} m_e/(x − e) = Σ_{q∈Q} u_q, m_e e's hinted count,
// one constraint an entry and one the sum. x is the circuit's one BSB22 commitment, to every limb, every value's
// wires and every count, drawn after them.
func (l *lookups) commit(api frontend.API) error {
	l.closed = true
	if len(l.v) == 0 {
		return nil
	}
	b := lookupWidth(l.k)
	queries := map[int][]frontend.Variable{}
	for i, v := range l.v {
		n := (l.k[i] + b - 1) / b
		top := v
		if n > 1 {
			for j, x := range hint(api, limbsHint, n-1, b, v) {
				queries[b] = append(queries[b], x)
				top = api.Sub(top, api.Mul(x, pow2(b*j)))
			}
			top = api.Mul(top, new(big.Int).ModInverse(pow2(b*(n-1)), r))
		}
		w := l.k[i] - b*(n-1)
		queries[w] = append(queries[w], top)
	}
	widths := slices.Sorted(maps.Keys(queries))
	counts := map[int][]frontend.Variable{}
	var committed []frontend.Variable
	for _, w := range widths {
		counts[w] = hint(api, countsHint, 1<<w, append([]frontend.Variable{w}, queries[w]...)...)
		committed = append(append(committed, queries[w]...), counts[w]...)
	}
	multicommit.WithCommitment(api, func(api frontend.API, x frontend.Variable) error {
		for _, w := range widths {
			left := make([]frontend.Variable, 1<<w)
			for e := range left {
				left[e] = api.DivUnchecked(counts[w][e], api.Sub(x, e))
			}
			right := make([]frontend.Variable, len(queries[w]))
			for i, q := range queries[w] {
				right[i] = api.Sub(x, q)
			}
			if bi, ok := api.(frontend.BatchInverter); ok {
				right = bi.BatchInvert(right)
			} else {
				for i := range right {
					right[i] = api.Inverse(right[i])
				}
			}
			api.AssertIsEqual(sum(api, left...), sum(api, right...))
		}
		return nil
	}, committed...)
	return nil
}

// limbsHint is v's low base-2^b digits, as many as the outputs, least first; b and v its inputs.
func limbsHint(_ *big.Int, in, out []*big.Int) error {
	b, v := uint(in[0].Uint64()), new(big.Int).Set(in[1])
	mask := new(big.Int).Sub(pow2(int(b)), big.NewInt(1))
	for i := range out {
		out[i].And(v, mask)
		v.Rsh(v, b)
	}
	return nil
}

// countsHint is the count of each integer below 2^w among the queries, w its first input; it refuses a query outside.
func countsHint(_ *big.Int, in, out []*big.Int) error {
	for i := range out {
		out[i].SetUint64(0)
	}
	for _, q := range in[1:] {
		if !q.IsUint64() || q.Uint64() >= uint64(len(out)) {
			return fmt.Errorf("a limb %v outside the table of %d", q, len(out))
		}
		out[q.Uint64()].Add(out[q.Uint64()], big.NewInt(1))
	}
	return nil
}
