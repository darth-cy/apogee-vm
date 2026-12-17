package main

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"runtime"
	"sync"
	"sync/atomic"

	curve "github.com/consensys/gnark-crypto/ecc/bn254"
	"github.com/consensys/gnark-crypto/ecc/bn254/fp"
	ratio "github.com/consensys/gnark-crypto/ecc/bn254/mpcsetup"
	groth16 "github.com/consensys/gnark/backend/groth16/bn254"
	"github.com/consensys/gnark/backend/groth16/bn254/mpcsetup"
)

// eip197 is points' coordinates in EIP-197's order, 32 bytes big-endian each: a G1 point's x, y; a G2 point's x and
// y, each imaginary part first.
func eip197(points ...any) []byte {
	var out []byte
	for _, p := range points {
		var es []fp.Element
		switch p := p.(type) {
		case curve.G1Affine:
			es = []fp.Element{p.X, p.Y}
		case curve.G2Affine:
			es = []fp.Element{p.X.A1, p.X.A0, p.Y.A1, p.Y.A0}
		}
		for _, e := range es {
			b := e.Bytes()
			out = append(out, b[:]...)
		}
	}
	return out
}

// proofBytes is the proof as the verifier contract takes it, A ‖ B ‖ C, 256 bytes.
func proofBytes(p *groth16.Proof) ([]byte, error) {
	if len(p.Commitments) != 0 {
		return nil, errors.New("a proof with commitments")
	}
	return eip197(p.Ar, p.Bs, p.Krs), nil
}

// vkWords is ApogeeVerifier's Key.vk: α, β, γ, δ, IC0 and IC1, 18 words in EIP-197's order.
func vkWords(vk *groth16.VerifyingKey) ([]byte, error) {
	if len(vk.G1.K) != 2 || len(vk.CommitmentKeys) != 0 {
		return nil, fmt.Errorf("a key of %d public inputs and %d commitments, not 1 and 0", len(vk.G1.K)-1, len(vk.CommitmentKeys))
	}
	return eip197(vk.G1.Alpha, vk.G2.Beta, vk.G2.Gamma, vk.G2.Delta, vk.G1.K[0], vk.G1.K[1]), nil
}

// readPtau reads phase 1's parameters for a domain of n from a Perpetual Powers of Tau file in snarkjs's ptau
// format: section 1's header (32-byte coordinates, BN254's base field, the file's power), then the first 2n − 1 of
// τ's powers in G1 (section 2), n in G2 (3), of ατ's (4) and βτ's (5) in G1, and β in G2 (6), each coordinate
// little-endian in Montgomery form, an F_p² one real part first. It holds every point in its group, the powers to
// start at the generators, and each sequence to τ's ratio, β alike in both groups.
func readPtau(path string, n int) (*mpcsetup.SrsCommons, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var head struct {
		Magic             [4]byte
		Version, Sections uint32
	}
	if err := binary.Read(f, binary.LittleEndian, &head); err != nil || string(head.Magic[:]) != "ptau" {
		return nil, errors.New("not a ptau file")
	}
	at, pos := map[uint32][2]int64{}, int64(12)
	for range head.Sections {
		var s struct {
			Type uint32
			Size uint64
		}
		if err := binary.Read(io.NewSectionReader(f, pos, 12), binary.LittleEndian, &s); err != nil {
			return nil, err
		}
		at[s.Type], pos = [2]int64{pos + 12, int64(s.Size)}, pos+12+int64(s.Size)
	}
	section := func(t uint32) *bufio.Reader {
		return bufio.NewReaderSize(io.NewSectionReader(f, at[t][0], at[t][1]), 1<<20)
	}
	var h struct {
		N8    uint32
		Q     [32]byte
		Power uint32
	}
	if err := binary.Read(section(1), binary.LittleEndian, &h); err != nil {
		return nil, err
	}
	if h.N8 != 32 || le(h.Q[:]).Cmp(fp.Modulus()) != 0 || h.Power > 30 || n > 1<<h.Power {
		return nil, fmt.Errorf("not BN254's phase 1 for a domain of %d", n)
	}
	var bad error
	coordinate := func(rd *bufio.Reader) (e fp.Element) {
		var b [32]byte
		if _, err := io.ReadFull(rd, b[:]); err != nil {
			bad = err
		} else if le(b[:]).Cmp(fp.Modulus()) >= 0 {
			bad = errors.New("a coordinate at or above p")
		}
		for i := range e {
			e[i] = binary.LittleEndian.Uint64(b[8*i:])
		}
		return e
	}
	g1 := func(t uint32, k int) []curve.G1Affine {
		rd, ps := section(t), make([]curve.G1Affine, k)
		for i := range ps {
			ps[i].X, ps[i].Y = coordinate(rd), coordinate(rd)
		}
		return ps
	}
	g2 := func(t uint32, k int) []curve.G2Affine {
		rd, ps := section(t), make([]curve.G2Affine, k)
		for i := range ps {
			ps[i].X.A0, ps[i].X.A1 = coordinate(rd), coordinate(rd)
			ps[i].Y.A0, ps[i].Y.A1 = coordinate(rd), coordinate(rd)
		}
		return ps
	}
	var c mpcsetup.SrsCommons
	c.G1.Tau, c.G1.AlphaTau, c.G1.BetaTau = g1(2, 2*n-1), g1(4, n), g1(5, n)
	c.G2.Tau, c.G2.Beta = g2(3, n), g2(6, 1)[0]
	if bad != nil {
		return nil, bad
	}
	_, _, one1, one2 := curve.Generators()
	var minus curve.G1Affine
	minus.Neg(&one1)
	ok, _ := curve.PairingCheck([]curve.G1Affine{c.G1.BetaTau[0], minus}, []curve.G2Affine{one2, c.G2.Beta})
	g1ok := func(ps []curve.G1Affine) bool {
		return all(len(ps), func(i int) bool { return ps[i].IsOnCurve() && !ps[i].IsInfinity() })
	}
	g2ok := func(ps ...curve.G2Affine) bool {
		return all(len(ps), func(i int) bool { return ps[i].IsInSubGroup() && !ps[i].IsInfinity() })
	}
	if !ok || !c.G1.Tau[0].Equal(&one1) || !c.G2.Tau[0].Equal(&one2) || !g1ok(c.G1.Tau) ||
		!g1ok(c.G1.AlphaTau) || !g1ok(c.G1.BetaTau) || !g2ok(c.G2.Tau...) || !g2ok(c.G2.Beta) {
		return nil, errors.New("not a powers of tau")
	}
	if err := ratio.SameRatioMany(c.G1.Tau, c.G2.Tau, c.G1.AlphaTau, c.G1.BetaTau); err != nil {
		return nil, fmt.Errorf("not a powers of tau: %w", err)
	}
	return &c, nil
}

// all is whether ok holds at every index below n, checked in parallel.
func all(n int, ok func(int) bool) bool {
	var (
		bad   atomic.Bool
		wg    sync.WaitGroup
		chunk = n/runtime.NumCPU() + 1
	)
	for lo := 0; lo < n; lo += chunk {
		wg.Go(func() {
			for i := lo; i < min(lo+chunk, n) && !bad.Load(); i++ {
				if !ok(i) {
					bad.Store(true)
				}
			}
		})
	}
	wg.Wait()
	return !bad.Load()
}
