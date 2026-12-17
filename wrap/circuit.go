package main

import (
	"errors"
	"fmt"
	"math/big"

	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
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
// range check.
func (c *Circuit) Define(api frontend.API) error {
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
			// A < 2^k by its k bits, unique as 2^k < r; from k = 254 every A is.
			if k := int(o.a[1]); k < 254 {
				bitsOf(api, x(0), k)
			}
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
	solver.RegisterHint(divHint, invHint, bitsHint, halvesHint, prefixHint, lastHint)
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
// constant.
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
// y·2^127 + x for x and y below 2^127 and a borrow bit c: x = rLo − 1 − lo + 2^127·c, y = rHi − hi − c.
func halves(api frontend.API, a frontend.Variable) (lo, hi frontend.Variable) {
	h := hint(api, halvesHint, 3, a)
	lo, hi, c := h[0], h[1], h[2]
	bitsOf(api, lo, 127)
	bitsOf(api, hi, 127)
	api.AssertIsBoolean(c)
	api.AssertIsEqual(api.Add(lo, api.Mul(hi, two127)), a)
	bitsOf(api, api.Add(api.Sub(new(big.Int).Sub(rLo, big.NewInt(1)), lo), api.Mul(c, two127)), 127)
	bitsOf(api, api.Sub(rHi, hi, c), 127)
	return lo, hi
}
