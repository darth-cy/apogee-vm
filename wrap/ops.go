package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"slices"

	"github.com/consensys/gnark-crypto/ecc"
)

// The ops' codes (docs/spec/recursion.md §6.7).
const (
	opConst byte = iota
	opInput
	opRecord
	opAdd
	opSub
	opMul
	opDiv
	opInv
	opRange
	opEqual
	opPerm
	opHalves
	opLin
)

// Each code's operands, a u32 each, and the wires it defines; a LIN's operand is its term count.
var (
	nOperands = [...]int{0, 1, 1, 2, 2, 2, 2, 1, 2, 2, 3, 1, 1}
	nWires    = [...]uint32{1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 2, 1}
)

// r is BN254's scalar field's order, the wires' field.
var r = ecc.BN254.ScalarField()

// op is one op: its code; its operands, earlier wires, but a lane for INPUT and RECORD, a width for RANGE's second
// and LIN's term count; CONST's constant; and LIN's terms.
type op struct {
	code  byte
	a     [3]uint32
	k     *big.Int
	terms []term
}

// term is a LIN's: an earlier wire and its constant.
type term struct {
	w uint32
	k uint64
}

var magic = []byte("apogee-ops/v1\x00\x00\x00")

// decode reads the list's file: the magic, the op count, then each op's code, its operands, CONST's 32 bytes and
// LIN's terms, a u32 wire and a u64 constant each, little-endian. It refuses what §6.7's ops::decode refuses: an
// unknown code, a constant at or above r, an operand or term that names no earlier wire, a DIV by anything but a
// nonzero constant below 2^64, and bytes left over. It also refuses a list of no ops, which ops::decode reads: its
// circuit would hold d to the record and check nothing else, so a key set up over it would accept any statement.
func decode(b []byte) ([]op, error) {
	if !bytes.HasPrefix(b, magic) || len(b) < len(magic)+4 {
		return nil, errors.New("not an op list")
	}
	count := binary.LittleEndian.Uint32(b[len(magic):])
	if count == 0 {
		return nil, errors.New("a list of no ops")
	}
	b = b[len(magic)+4:]
	list := make([]op, 0, min(int(count), len(b)))
	small := map[uint32]bool{} // the wires CONST defines in (0, 2^64)
	var wires uint32
	for i := range count {
		if len(b) == 0 || b[0] > opLin {
			return nil, fmt.Errorf("op %d: no such code", i)
		}
		o := op{code: b[0]}
		n, named := nOperands[o.code], nOperands[o.code]
		switch o.code {
		case opConst:
			n = 8 // its 32 bytes
		case opInput, opRecord, opLin:
			named = 0
		case opRange:
			named = 1
		}
		if len(b) < 1+4*n {
			return nil, fmt.Errorf("op %d: cut short", i)
		}
		for j := range nOperands[o.code] {
			o.a[j] = binary.LittleEndian.Uint32(b[1+4*j:])
		}
		if o.code == opConst {
			o.k = le(b[1:33])
		}
		b = b[1+4*n:]
		if o.code == opLin {
			if uint64(len(b)) < 12*uint64(o.a[0]) {
				return nil, fmt.Errorf("op %d: cut short", i)
			}
			o.terms = make([]term, o.a[0])
			for j := range o.terms {
				o.terms[j] = term{binary.LittleEndian.Uint32(b[12*j:]), binary.LittleEndian.Uint64(b[12*j+4:])}
				if o.terms[j].w >= wires {
					return nil, fmt.Errorf("op %d: term %d names no earlier wire", i, j)
				}
			}
			b = b[12*len(o.terms):]
		}
		for j := range named {
			if o.a[j] >= wires {
				return nil, fmt.Errorf("op %d: operand %d names no earlier wire", i, j)
			}
		}
		if o.code == opDiv && !small[o.a[1]] {
			return nil, fmt.Errorf("op %d: a DIV by no nonzero constant below 2^64", i)
		}
		if o.code == opConst {
			if o.k.Cmp(r) >= 0 {
				return nil, fmt.Errorf("op %d: a constant at or above r", i)
			}
			small[wires] = o.k.Sign() > 0 && o.k.BitLen() <= 64
		}
		wires += nWires[o.code]
		list = append(list, o)
	}
	if len(b) != 0 {
		return nil, errors.New("bytes left over")
	}
	return list, nil
}

// le is the integer of little-endian bytes.
func le(b []byte) *big.Int {
	c := slices.Clone(b)
	slices.Reverse(c)
	return new(big.Int).SetBytes(c)
}

// lanes reads a witness file's u64 lanes, little-endian.
func lanes(b []byte) ([]uint64, error) {
	if len(b)%8 != 0 {
		return nil, errors.New("not whole lanes")
	}
	out := make([]uint64, len(b)/8)
	for i := range out {
		out[i] = binary.LittleEndian.Uint64(b[8*i:])
	}
	return out, nil
}
