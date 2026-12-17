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
)

// Each code's operands, a u32 each, and the wires it defines.
var (
	nOperands = [...]int{0, 1, 1, 2, 2, 2, 2, 1, 2, 2, 3, 1}
	nWires    = [...]uint32{1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 2}
)

// r is BN254's scalar field's order, the wires' field.
var r = ecc.BN254.ScalarField()

// op is one op: its code; its operands, earlier wires, but a lane for INPUT and RECORD and a width for RANGE's
// second; and CONST's constant.
type op struct {
	code byte
	a    [3]uint32
	k    *big.Int
}

var magic = []byte("apogee-ops/v1\x00\x00\x00")

// decode reads the list's file: the magic, the op count, then each op's code, its operands and CONST's 32 bytes,
// little-endian. It refuses what §6.7's ops::decode refuses: an unknown code, a constant at or above r, an operand
// that names no earlier wire, a DIV by anything but a nonzero constant below 2^64, and bytes left over.
func decode(b []byte) ([]op, error) {
	if !bytes.HasPrefix(b, magic) || len(b) < len(magic)+4 {
		return nil, errors.New("not an op list")
	}
	count := binary.LittleEndian.Uint32(b[len(magic):])
	b = b[len(magic)+4:]
	list := make([]op, 0, min(int(count), len(b)))
	small := map[uint32]bool{} // the wires CONST defines in (0, 2^64)
	var wires uint32
	for i := range count {
		if len(b) == 0 || b[0] > opHalves {
			return nil, fmt.Errorf("op %d: no such code", i)
		}
		o := op{code: b[0]}
		n, named := nOperands[o.code], nOperands[o.code]
		switch o.code {
		case opConst:
			n = 8 // its 32 bytes
		case opInput, opRecord:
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
