package main

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"math/big"
	mbits "math/bits"

	"github.com/consensys/gnark/frontend"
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

// word is a 32-bit word's bits, least first; a bit is a wire or the constant 0 or 1.
type word [32]frontend.Variable

// digest is d in the circuit, from the record's lanes: each unpacked into seven bytes' bits, which holds it below
// 2^56; |input| held to 308; the message assembled with the journal's length n from the record, its bytes past n
// zeroed, 0x80 at its end and its bit length in the last word of the block where it ends; SHA-256 over every block
// it may reach, and the state after the last selected, its top 3 bits cleared.
func digest(api frontend.API, record []frontend.Variable) frontend.Variable {
	var bytes [][]frontend.Variable // the record's bytes, each its eight bits
	for _, lane := range record {
		b := bitsOf(api, lane, 56)
		for j := 0; j < 56; j += 8 {
			bytes = append(bytes, b[j:j+8])
		}
	}
	number := func(at int) frontend.Variable { // the u32 at byte `at`, little-endian
		var t []frontend.Variable
		for i := range 32 {
			t = append(t, api.Mul(bytes[at+i/8][i%8], pow2(i)))
		}
		return sum(api, t...)
	}
	api.AssertIsEqual(number(496), inputLen)
	n, most := number(500), len(bytes)-journalAt

	// e_j = [j < n]: bits, non-increasing, summing to n, so n ≤ most.
	e := hint(api, prefixHint, most, n)
	for j := range e {
		api.AssertIsBoolean(e[j])
		if j > 0 {
			api.AssertIsEqual(api.Mul(e[j], api.Sub(1, e[j-1])), 0)
		}
	}
	api.AssertIsEqual(sum(api, e...), n)

	var msg [][]frontend.Variable
	constant := func(bs ...byte) {
		for _, c := range bs {
			b := make([]frontend.Variable, 8)
			for i := range b {
				b[i] = int(c>>i) & 1
			}
			msg = append(msg, b)
		}
	}
	constant(tag...)
	msg = append(msg, bytes[:128]...)
	constant(0, 0, inputLen>>8, inputLen&0xff)
	msg = append(msg, bytes[7*fixedLanes:7*fixedLanes+inputLen]...)
	for j := 0; j <= most; j++ {
		b, before, at := make([]frontend.Variable, 8), frontend.Variable(1), frontend.Variable(0)
		if j > 0 {
			before = e[j-1]
		}
		for i := range b {
			b[i] = 0
			if j < most {
				b[i], at = api.Mul(bytes[journalAt+j][i], e[j]), e[j]
			}
		}
		b[7] = api.Add(b[7], api.Sub(before, at)) // 0x80 where the journal ends
		msg = append(msg, b)
	}
	blocks, first := (prefixLen+most+9+63)/64, (prefixLen+9+63)/64-1
	for len(msg) < 64*blocks {
		constant(0)
	}

	// L = prefixLen + n bytes; s_k = [the message ends in block first + k]: one-hot, 64(k + first + 1) − L − 9 in
	// [0, 64).
	length := api.Add(n, prefixLen)
	lbits := bitsOf(api, length, mbits.Len(uint(prefixLen+most)))
	s := hint(api, lastHint, blocks-first, length, first)
	var at []frontend.Variable
	for k := range s {
		api.AssertIsBoolean(s[k])
		at = append(at, api.Mul(s[k], 64*(k+first+1)))
	}
	api.AssertIsEqual(sum(api, s...), 1)
	bitsOf(api, api.Sub(sum(api, at...), length, 9), 6)

	h := iv
	var d []frontend.Variable
	for k := range blocks {
		var m [16]word
		for i := range m {
			for j := range 32 {
				m[i][j] = msg[64*k+4*i+3-j/8][j%8]
			}
		}
		if k >= first {
			for i, b := range lbits { // 8L in the last word
				m[15][i+3] = api.Add(m[15][i+3], api.Mul(s[k-first], b))
			}
		}
		h = compress(api, h, m)
		if k >= first {
			var t []frontend.Variable
			for w := range h {
				for i := range 32 {
					if w > 0 || i < 29 {
						t = append(t, api.Mul(h[w][i], pow2(32*(7-w)+i)))
					}
				}
			}
			d = append(d, api.Mul(s[k-first], sum(api, t...)))
		}
	}
	return sum(api, d...)
}

// SHA-256's initial state and round constants.
var (
	iv = func() (h [8]word) {
		for i, x := range [8]uint32{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
			0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19} {
			h[i] = constWord(x)
		}
		return h
	}()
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

func constWord(x uint32) (w word) {
	for i := range w {
		w[i] = int(x>>i) & 1
	}
	return w
}

// compress is SHA-256's compression function over bits: a XOR of two bits is a + b − 2ab, Ch is g + e(f − g), Maj is
// ab + c(a + b − 2ab), and a sum mod 2^32 is the integer sum's low 32 bits.
func compress(api frontend.API, h [8]word, m [16]word) [8]word {
	xor := func(a, b frontend.Variable) frontend.Variable {
		return api.Sub(api.Add(a, b), api.Mul(2, api.Mul(a, b)))
	}
	// x rotated right by r0, r1 and r2 (shifted by r2, if shift), XOR'd.
	sigma := func(x word, r0, r1, r2 int, shift bool) (out word) {
		for i := range out {
			var c frontend.Variable = 0
			if !shift || i+r2 < 32 {
				c = x[(i+r2)%32]
			}
			out[i] = xor(xor(x[(i+r0)%32], x[(i+r1)%32]), c)
		}
		return out
	}
	value := func(x word) frontend.Variable {
		t := make([]frontend.Variable, 32)
		for i := range x {
			t[i] = api.Mul(x[i], pow2(i))
		}
		return sum(api, t...)
	}
	add := func(xs ...frontend.Variable) (out word) {
		b := bitsOf(api, sum(api, xs...), 32+mbits.Len(uint(len(xs)-1)))
		copy(out[:], b)
		return out
	}
	w := append([]word{}, m[:]...)
	for t := 16; t < 64; t++ {
		w = append(w, add(value(sigma(w[t-2], 17, 19, 10, true)), value(w[t-7]),
			value(sigma(w[t-15], 7, 18, 3, true)), value(w[t-16])))
	}
	s := h
	for t := range 64 {
		a, b, c, e, f, g := s[0], s[1], s[2], s[4], s[5], s[6]
		var ch, maj word
		for i := range ch {
			ch[i] = api.Add(g[i], api.Mul(e[i], api.Sub(f[i], g[i])))
			ab := api.Mul(a[i], b[i])
			maj[i] = api.Add(ab, api.Mul(c[i], api.Sub(api.Add(a[i], b[i]), api.Mul(2, ab))))
		}
		t1 := []frontend.Variable{value(s[7]), value(sigma(e, 6, 11, 25, false)), value(ch), roundK[t], value(w[t])}
		t2 := []frontend.Variable{value(sigma(a, 2, 13, 22, false)), value(maj)}
		s = [8]word{add(append(t1, t2...)...), a, b, c, add(append(t1, value(s[3]))...), e, f, g}
	}
	for i := range h {
		h[i] = add(value(h[i]), value(s[i]))
	}
	return h
}
