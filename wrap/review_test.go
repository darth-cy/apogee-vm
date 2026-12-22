package main

// Attacks on the wrap step's circuit and keys, beyond the cases of the package's other tests. The wrap step is the
// Groth16 circuit this package compiles from an op list, which checks the core's top proof so that Ethereum can
// verify a batch. Its one public input is d, the SHA-256 digest of the statement, which the verifier contract
// recomputes; its range checks and d's SHA-256 are proved by lookups, whose challenge comes from one commitment, D,
// that the proof carries with D's proof of knowledge (PoK). The tests:
//   - TestReviewCoverage: every wire made before the challenge that is in a constraint beside it, or beside any wire
//     made after it, is committed, so the prover fixes it before the challenge is drawn, and a circuit that leaves
//     one out is flagged. d and the challenge (h, D's hash) are each in a constraint, so their points in the key,
//     IC1 and IC2, are not at infinity.
//   - TestReviewHalves, TestReviewRangeEdges, TestReviewRangeConstants: HALVES (a value cut into two 127-bit halves)
//     with its borrow flipped or its halves moved, and RANGE (a value held below 2^k) at the edges of the lookups'
//     limb width, its limbs forged to keep the value's sum, are refused, and values in range solve; RANGE of a
//     constant at or above 2^k does not compile.
//   - TestReviewLengthHints, TestReviewDigestSpreads, TestReviewTopBits: d's SHA-256 refuses forged hints: the
//     journal's length, by the length's own constraints; the spreads of its bitwise steps (a spread is a value's
//     bits with a zero between each pair); and chunks of the digest's first word moved so that d would gain 2^253,
//     in the top 3 bits that d clears, by the lookups.
//   - TestReviewHashToField: gnark's hash of D into the field is the contract's, SHA-256 of D's 64 bytes mod r.
//   - TestReviewUnconstrainedD: a circuit where d is in no constraint leaves IC1 at infinity, and then the contract's
//     equations accept the proof at any d: wrap export refuses that key.
//   - TestReviewDev, TestReviewCeremony: real proofs through the CLI, under a one-machine setup's keys and under a
//     ceremony's (phase 1 run in the test, then two phase-2 contributions): gnark and the contract's equations refuse
//     each forged variant of the proof and the honest proof for another statement, and the proving key's commitment
//     basis agrees with the verifying key's. A PoK forged to move the proof to another d passes the contract's two
//     pairing checks multiplied into one without its random weight ρ exactly where G = γ (the commitment key's G2
//     point is Groth16's γ), as in the ceremony's key; the two checks apart refuse it under both keys.
//
// The slow tests, TestReviewRangeEdges, TestReviewDev, TestReviewCeremony and TestReviewCoverage's three fixtures
// over the wrap step's whole record, run only with APOGEE_WRAP_SLOW=1. Give go test -timeout 0 with it: on an
// 18-core Apple M5 Pro the package's tests then took 9 min 48 s, the ceremony 8 min 33 s of it, near go test's
// default limit of 10 min. With it, APOGEE_WRAP_VECTORS, if it names a folder, gets each key's proofs, honest and
// forged, with gnark's verdicts, as JSON (dev.json, ceremony.json), to check the verifier contract against.

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/consensys/gnark-crypto/ecc"
	curve "github.com/consensys/gnark-crypto/ecc/bn254"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend"
	"github.com/consensys/gnark/backend/groth16"
	bn254 "github.com/consensys/gnark/backend/groth16/bn254"
	"github.com/consensys/gnark/backend/groth16/bn254/mpcsetup"
	"github.com/consensys/gnark/constraint"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/std/multicommit"
)

const (
	slowEnv    = "APOGEE_WRAP_SLOW"    // 1 runs the slow tests
	vectorsEnv = "APOGEE_WRAP_VECTORS" // a folder for each key's proofs as JSON
)

// onlySlow skips t unless APOGEE_WRAP_SLOW is 1.
func onlySlow(t *testing.T) {
	t.Helper()
	if os.Getenv(slowEnv) != "1" {
		t.Skipf("slow: set %s=1 to run it (and give go test -timeout 0)", slowEnv)
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 1. Commitment coverage: every wire made before the commitment's wire h that sits in a constraint beside h or any
// wire made after h (the lookups' callbacks, MiMC, the inverses) must be committed, or be the ONE wire. Otherwise the
// prover could pick it after seeing the challenge.
// ---------------------------------------------------------------------------------------------------------------

type cover struct {
	h, post, needed, committed int
	uncommitted                []int
	committedUnused            []int
	publicInPost               []int
}

func coverage(ccs *cs.R1CS) (c cover, err error) {
	cm := ccs.GetCommitments().(constraint.Groth16Commitments)
	if len(cm) != 1 {
		return c, fmt.Errorf("%d commitments", len(cm))
	}
	c.h = cm[0].CommitmentIndex
	committed := map[int]bool{}
	for _, w := range cm[0].PrivateCommitted {
		committed[w] = true
		if w >= c.h {
			return c, fmt.Errorf("committed wire %d made after h %d", w, c.h)
		}
	}
	c.committed = len(committed)
	need := map[int]bool{}
	nbPub := ccs.GetNbPublicVariables()
	for _, r := range ccs.GetR1Cs() {
		post := false
		for _, e := range []constraint.LinearExpression{r.L, r.R, r.O} {
			for _, x := range e {
				if x.WireID() >= c.h {
					post = true
				}
			}
		}
		if !post {
			continue
		}
		c.post++
		for _, e := range []constraint.LinearExpression{r.L, r.R, r.O} {
			for _, x := range e {
				if v := x.WireID(); v != 0 && v < c.h {
					need[v] = true
				}
			}
		}
	}
	c.needed = len(need)
	for v := range need {
		if v < nbPub {
			c.publicInPost = append(c.publicInPost, v)
		}
		if !committed[v] {
			c.uncommitted = append(c.uncommitted, v)
		}
	}
	for v := range committed {
		if !need[v] {
			c.committedUnused = append(c.committedUnused, v)
		}
	}
	slices.Sort(c.uncommitted)
	slices.Sort(c.committedUnused)
	return c, nil
}

// leaky draws a challenge from A and uses it beside B, which it does not commit: the coverage check must flag B.
type leaky struct{ A, B frontend.Variable }

func (c *leaky) Define(api frontend.API) error {
	multicommit.WithCommitment(api, func(api frontend.API, x frontend.Variable) error {
		api.AssertIsDifferent(api.Add(x, c.B), 0)
		return nil
	}, c.A)
	return nil
}

// synthetic is a list with RANGE at every width 0..260 and HALVES, its honest data lanes.
func synthetic() ([]op, []uint64) {
	var l lister
	var data []uint64
	l.konst(new(big.Int))
	for k := 0; k <= 260; k++ {
		lane := uint32(len(data))
		in := l.op(opInput, lane)
		m := min(k, 64)
		v := uint64(0)
		if m > 0 {
			v = 1<<m - 1
			if m == 64 {
				v = ^uint64(0)
			}
		}
		data = append(data, v)
		x := in
		if k > 64 {
			x = l.op(opMul, in, l.konst(pow2(min(k, 253)-64)))
		}
		l.op(opRange, x, uint32(k))
	}
	// HALVES of a few values, among them the largest products of lanes.
	a := l.op(opInput, uint32(len(data)))
	data = append(data, ^uint64(0))
	sq := l.op(opMul, a, a)
	big4 := l.op(opMul, sq, sq)
	l.op(opHalves, big4)
	l.op(opHalves, a)
	l.op(opHalves, l.op(opSub, l.konst(new(big.Int)), a)) // r − a, a value near r
	return l.list, data
}

func TestReviewCoverage(t *testing.T) {
	// Negative control: the check finds an uncommitted wire beside the challenge.
	lc, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, &leaky{})
	if err != nil {
		t.Fatal(err)
	}
	c, err := coverage(lc.(*cs.R1CS))
	if err != nil || len(c.uncommitted) != 1 {
		t.Fatalf("the negative control: %+v %v", c, err)
	}
	t.Logf("negative control flagged wire %v", c.uncommitted)

	syn, _ := synthetic()
	type coverageCase struct {
		name    string
		list    []op
		records int
		hash    bool
	}
	cases := []coverageCase{
		{"synthetic, no d", syn, 0, false},
		{"synthetic + d (3 journal lanes)", syn, fixedLanes + inputLanes + 3, true},
	}
	for _, name := range []string{"arith", "gkr", "record"} {
		list, _, _ := fixture(t, name)
		cases = append(cases, coverageCase{name + " + d (W's record)", list, recordLanes, true})
	}
	for _, k := range cases {
		t.Run(k.name, func(t *testing.T) {
			if k.records == recordLanes { // d over the wrap step's whole record: 1.37M to 1.45M constraints
				onlySlow(t)
			}
			ccs := compiled(t, k.list, k.records, k.hash)
			c, err := coverage(ccs)
			if err != nil {
				t.Fatal(k.name, err)
			}
			t.Logf("%s: %d constraints, h at wire %d, %d constraints after the commitment, %d earlier wires in them, "+
				"%d committed, uncommitted %v, committed but unused %d (%v), public in them %v",
				k.name, ccs.GetNbConstraints(), c.h, c.post, c.needed, c.committed, c.uncommitted,
				len(c.committedUnused), c.committedUnused, c.publicInPost)
			if len(c.uncommitted) != 0 || len(c.publicInPost) != 0 {
				t.Errorf("%s: a wire beside the challenge is not committed: %v %v", k.name, c.uncommitted, c.publicInPost)
			}
			if k.hash {
				// IC1 (d's) and IC2 (h's) must not vanish: d and h are in constraints.
				inD, inH := false, false
				for _, r := range ccs.GetR1Cs() {
					for _, e := range []constraint.LinearExpression{r.L, r.R, r.O} {
						for _, x := range e {
							inD = inD || x.WireID() == 1
							inH = inH || x.WireID() == c.h
						}
					}
				}
				if !inD || !inH {
					t.Errorf("%s: d in a constraint %v, h in one %v", k.name, inD, inH)
				}
			}
		})
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 2. Gadget forgeries the other tests do not try: HALVES's borrow flipped and its boundaries; RANGE at the limb
// width's edges (k < b, k = b, k = b + 1 whose top is one bit, k = 2b, 2b + 1) with forged limbs that keep the sum,
// values 2^k − 1 (solve), 2^k, 2^k + 2^(k−1), r − 1, r − 2^k (refused).
// ---------------------------------------------------------------------------------------------------------------

func TestReviewHalves(t *testing.T) {
	var l lister
	l.konst(new(big.Int))
	a := l.op(opInput, 0)
	b := l.op(opInput, 1)
	x := l.op(opMul, a, b)
	y := l.op(opSub, l.konst(new(big.Int)), x) // −x, near r
	l.op(opHalves, x)
	l.op(opHalves, y)
	ccs := compiled(t, l.list, 0, false)
	t.Logf("HALVES circuit: %d constraints, b = %d", ccs.GetNbConstraints(), lookupWidth([]int{127, 127, 127, 127, 127, 127, 127, 127}))
	wit := func(p, q uint64) []uint64 { return []uint64{p, q} }
	for _, v := range [][]uint64{{0, 0}, {1, 1}, {^uint64(0), ^uint64(0)}, {1 << 63, 2}, {12345, 67891}} {
		if err := ccs.IsSolved(witnessOf(t, l.list, 0, false, wit(v[0], v[1]), nil, new(big.Int))); err != nil {
			t.Errorf("honest %v: %v", v, err)
		}
	}
	// The borrow flipped, lo and hi kept: x or y leaves [0, 2^127).
	flip := solver.OverrideHint(solver.GetHintID(halvesHint), func(m *big.Int, in, out []*big.Int) error {
		err := halvesHint(m, in, out)
		out[2].Xor(out[2], big.NewInt(1))
		return err
	})
	// lo moved by 2^127 and hi by −1, the sum kept: lo leaves its range unless forged limbs hide it.
	shift := solver.OverrideHint(solver.GetHintID(halvesHint), func(m *big.Int, in, out []*big.Int) error {
		err := halvesHint(m, in, out)
		out[0].Add(out[0], two127)
		out[1].Sub(out[1], big.NewInt(1)).Mod(out[1], r)
		return err
	})
	// The decomposition of A + r (an integer above r − 1), its borrow recomputed.
	plusR := solver.OverrideHint(solver.GetHintID(halvesHint), func(m *big.Int, in, out []*big.Int) error {
		return halvesHint(m, []*big.Int{new(big.Int).Add(in[0], r)}, out)
	})
	for _, v := range [][]uint64{{0, 0}, {1, 1}, {^uint64(0), ^uint64(0)}, {12345, 67891}} {
		h := witnessOf(t, l.list, 0, false, wit(v[0], v[1]), nil, new(big.Int))
		for name, o := range map[string]solver.Option{"borrow flipped": flip, "lo + 2^127": shift, "A + r": plusR} {
			if ccs.IsSolved(h, o) == nil || ccs.IsSolved(h, append(forge(t), o)...) == nil {
				t.Errorf("%v: %s accepted", v, name)
			}
		}
	}
}

func TestReviewRangeEdges(t *testing.T) {
	onlySlow(t)
	for _, base := range []int{4, 8, 12, 16} {
		// A histogram that makes lookupWidth pick base: many checks of exactly base bits.
		fill := 20000
		if base == 16 {
			fill = 70000
		}
		ks := slices.Repeat([]int{base}, fill)
		if b := lookupWidth(ks); b != base {
			t.Logf("base %d: lookupWidth gives %d, skipped", base, b)
			continue
		}
		for _, k := range []int{2, base - 1, base, base + 1, 2*base - 1, 2 * base, 2*base + 1, 3*base + 1, 64, 253} {
			if k < 2 {
				continue
			}
			var l lister
			l.konst(new(big.Int))
			// Many fillers of base bits keep b = base; then the checked value v = lane + c, c a constant.
			f := l.op(opInput, 0)
			for range fill {
				l.op(opRange, f, uint32(base))
			}
			if got := lookupWidth(append(slices.Clone(ks), k)); got != base {
				t.Logf("b = %d, k = %d: b moves to %d, skipped", base, k, got)
				continue
			}
			in := l.op(opInput, 1)
			for _, target := range []struct {
				name string
				v    *big.Int
				ok   bool
			}{
				{"2^k − 1", new(big.Int).Sub(pow2(k), big.NewInt(1)), true},
				{"0", new(big.Int), true},
				{"2^k", pow2(k), false},
				{"2^k + 2^(k−1)", new(big.Int).Add(pow2(k), pow2(k-1)), false},
				{"r − 1", new(big.Int).Sub(r, big.NewInt(1)), false},
				{"r − 2^k", new(big.Int).Sub(r, pow2(k)), false},
				{"2^(b·n)", pow2(base * ((k + base - 1) / base)), false},
			} {
				var ll lister
				ll.list, ll.wires = slices.Clone(l.list), l.wires
				c := ll.konst(new(big.Int).Mod(new(big.Int).Sub(target.v, big.NewInt(5)), r))
				v := ll.op(opAdd, in, c)
				ll.op(opRange, v, uint32(k))
				ccs := compiled(t, ll.list, 0, false)
				wt := witnessOf(t, ll.list, 0, false, []uint64{1<<base - 1, 5}, nil, new(big.Int))
				// The op's definition: v's canonical value below 2^k.
				want := new(big.Int).Mod(target.v, r).Cmp(pow2(k)) < 0
				if want != target.ok {
					t.Logf("b = %d, k = %d, v = %s: canonical value in range (%v), as the op defines it", base, k, target.name, want)
				}
				for _, opts := range [][]solver.Option{nil, forge(t)} {
					err := ccs.IsSolved(wt, opts...)
					if (err == nil) != want {
						t.Errorf("b = %d, k = %d, v = %s, forged %v: solved %v", base, k, target.name, opts != nil, err == nil)
					}
				}
			}
		}
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 3. Real proofs through the CLI, a dev setup's and a ceremony's keys, over a circuit with both lookups (the op
// list's RANGE and HALVES, d's SHA-256) and d constrained; vectors for the Solidity verifier, with gnark's verdicts,
// written where APOGEE_WRAP_VECTORS says.
// ---------------------------------------------------------------------------------------------------------------

// vectorOut is a key's vectors: its 28 words, the statement, and each proof with its h and the verdicts on it.
type vectorOut struct {
	VK       []string          `json:"vk"`
	Fam      string            `json:"fam"`
	Identity string            `json:"identity"`
	Input    string            `json:"input"`
	Journal  string            `json:"journal"`
	Journal2 string            `json:"journal2"` // the journal's first byte flipped: another d
	D        string            `json:"d"`
	D2       string            `json:"d2"`
	Proofs   map[string]string `json:"proofs"`
	H        map[string]string `json:"h"`
	Gnark    map[string]bool   `json:"gnark"`
	Pok      map[string]bool   `json:"pok"`
	Swapped  []string          `json:"swapped"` // vk with IC1 and IC2 swapped
	GIsGamma bool              `json:"g_is_gamma"`
}

func hex0x(b []byte) string { return "0x" + hex.EncodeToString(b) }

// hOfGnark is gnark's h for D with SHA-256: SHA-256(D.Marshal()) reduced by SetBytes, as prove.go and verify.go do.
func hOfGnark(d curve.G1Affine) *big.Int {
	hh := sha256.New()
	hh.Write(constraint.SerializeCommitment(d.Marshal(), nil, (fr.Bits-1)/8+1))
	var e fr.Element
	e.SetBytes(hh.Sum(nil)[:fr.Bytes])
	return e.BigInt(new(big.Int))
}

// endToEnd proves with the CLI under the keys in dir (pk, vk), checks the key, the proof and its forged variants, by
// gnark and by the contract's equations, and returns them as the key's vectors.
func endToEnd(t *testing.T, dir string, list []op, data, rec []uint64, ccs *cs.R1CS, fixed, input, journal []byte,
	kind string) vectorOut {
	at := func(name string) string { return filepath.Join(dir, name) }
	d, _ := new(big.Int).SetString(strings.TrimSpace(cli(t, "prove", at("circuit"), at("pk"), at("ops"), at("data"),
		at("record"), at("proof")))[2:], 16)
	proof, _ := os.ReadFile(at("proof"))
	vk := new(bn254.VerifyingKey)
	pk := groth16.NewProvingKey(ecc.BN254)
	if err := errors.Join(load(at("vk"), vk), load(at("pk"), readFunc(pk.(*bn254.ProvingKey).UnsafeReadFrom))); err != nil {
		t.Fatal(err)
	}
	bpk := pk.(*bn254.ProvingKey)
	var e struct {
		VK []string `json:"vk"`
	}
	if err := json.Unmarshal([]byte(cli(t, "export", at("vk"), at("circuit"), at("pk"))), &e); err != nil || len(e.VK) != 28 {
		t.Fatal(err)
	}
	var words []byte
	for _, w := range e.VK {
		b, _ := hex.DecodeString(w[2:])
		words = append(words, b...)
	}
	sha := backend.WithVerifierHashToFieldFunction(hashToField())
	pubOf := func(dd *big.Int) []fr.Element {
		var x fr.Element
		x.SetBigInt(dd)
		return []fr.Element{x}
	}
	gv := func(p []byte, dd *big.Int) bool { return bn254.Verify(proofOf(p), vk, pubOf(dd), sha) == nil }
	ck := vk.CommitmentKeys[0]
	pokOK := func(p []byte) bool { return ck.Verify(g1(p[256:]), g1(p[320:])) == nil }

	out := vectorOut{VK: e.VK, Fam: hex0x(fixed[:64]), Identity: hex0x(fixed[64:128]), Input: hex0x(input),
		Journal: hex0x(journal), Proofs: map[string]string{}, H: map[string]string{}, Gnark: map[string]bool{},
		Pok: map[string]bool{}}
	j2 := slices.Clone(journal)
	j2[0] ^= 1
	out.Journal2 = hex0x(j2)
	d2 := statement(slices.Concat(tag, fixed[:128], []byte{0, 0, 1, 52}, input, j2))
	out.D, out.D2 = fmt.Sprintf("0x%064x", d), fmt.Sprintf("0x%064x", d2)
	if d.Cmp(statement(slices.Concat(tag, fixed[:128], []byte{0, 0, 1, 52}, input, journal))) != 0 {
		t.Fatal("d")
	}
	// G = γ?
	out.GIsGamma = ck.G.Equal(&vk.G2.Gamma)
	// IC points at infinity?
	for i, p := range vk.G1.K {
		if p.IsInfinity() {
			t.Errorf("%s: IC%d at infinity", kind, i)
		}
	}
	// σ: every basis point against its σ multiple, by a random combination.
	var sb, ssb curve.G1Jac
	var coeffs []fr.Element
	for range bpk.CommitmentKeys[0].Basis {
		var c fr.Element
		c.SetRandom()
		coeffs = append(coeffs, c)
	}
	sb.MultiExp(bpk.CommitmentKeys[0].Basis, coeffs, ecc.MultiExpConfig{})
	ssb.MultiExp(bpk.CommitmentKeys[0].BasisExpSigma, coeffs, ecc.MultiExpConfig{})
	var sba, ssba curve.G1Affine
	sba.FromJacobian(&sb)
	ssba.FromJacobian(&ssb)
	if ck.Verify(sba, ssba) != nil {
		t.Errorf("%s: the basis and its σ multiples disagree", kind)
	}
	// The proving key's basis is the circuit's committed wires', one a wire, the mask's among them.
	cm := ccs.GetCommitments().(constraint.Groth16Commitments)
	if len(bpk.CommitmentKeys[0].Basis) != len(cm[0].PrivateCommitted) {
		t.Errorf("%s: %d basis points for %d committed wires", kind, len(bpk.CommitmentKeys[0].Basis), len(cm[0].PrivateCommitted))
	}

	eth := map[string]bool{} // the contract's equations' verdict on each proof, for d
	add := func(name string, p []byte) {
		out.Proofs[name] = hex0x(p)
		out.H[name] = fmt.Sprintf("0x%064x", hOfGnark(g1(p[256:])))
		out.Gnark[name] = gv(p, d)
		out.Pok[name] = pokOK(p)
		eth[name] = ethAccepts(words, p, d)
	}
	add("honest", proof)
	// D moved by the generator, h recomputed by each verifier.
	add("d_gen", moved(proof, 256))
	// D moved along a committed wire's basis point and the PoK by its σ multiple: the PoK still holds, so only
	// Groth16's check, through L's D and h, can refuse it.
	for _, i := range []int{0, len(bpk.CommitmentKeys[0].Basis) / 2, len(bpk.CommitmentKeys[0].Basis) - 1} {
		var tt fr.Element
		tt.SetUint64(1 + uint64(i))
		var dd, pp curve.G1Affine
		dd.ScalarMultiplication(&bpk.CommitmentKeys[0].Basis[i], tt.BigInt(new(big.Int)))
		pp.ScalarMultiplication(&bpk.CommitmentKeys[0].BasisExpSigma[i], tt.BigInt(new(big.Int)))
		D, P := g1(proof[256:]), g1(proof[320:])
		D.Add(&D, &dd)
		P.Add(&P, &pp)
		add(fmt.Sprintf("d_basis_%d", i), slices.Concat(proof[:256], eip197(D), eip197(P)))
	}
	// PoK at infinity; D and PoK at infinity; D = −D.
	var inf curve.G1Affine
	add("pok_inf", slices.Concat(proof[:320], eip197(inf)))
	add("d_pok_inf", slices.Concat(proof[:256], eip197(inf), eip197(inf)))
	D := g1(proof[256:])
	var nd curve.G1Affine
	nd.Neg(&D)
	add("d_neg", slices.Concat(proof[:256], eip197(nd), proof[320:]))
	// A moved by the generator: Groth16 fails.
	add("a_gen", moved(proof, 0))
	// The naive product forgery for d2 (PoK + (d − d2)·IC1), which E1·E2 alone would accept where G = γ.
	{
		var c fr.Element
		var dd, d2e fr.Element
		dd.SetBigInt(d)
		d2e.SetBigInt(d2)
		c.Sub(&dd, &d2e)
		var shift curve.G1Affine
		shift.ScalarMultiplication(&vk.G1.K[1], c.BigInt(new(big.Int)))
		P := g1(proof[320:])
		P.Add(&P, &shift)
		p := slices.Concat(proof[:320], eip197(P))
		out.Proofs["naive_for_d2"] = hex0x(p)
		out.Gnark["naive_for_d2"] = gv(p, d2)
		out.Pok["naive_for_d2"] = pokOK(p)
		out.H["naive_for_d2"] = fmt.Sprintf("0x%064x", hOfGnark(g1(p[256:])))
		// Without ρ the product accepts it where G = γ, and only there; the two checks apart refuse it.
		ok, apart := productNoRho(words, p, d2), ethAccepts(words, p, d2)
		t.Logf("%s: the naive forgery's product without ρ accepts it: %v (G = γ %v)", kind, ok, out.GIsGamma)
		if ok != out.GIsGamma || apart {
			t.Errorf("%s: the naive forgery: the product without ρ accepts it %v, G = γ %v, the two checks apart %v",
				kind, ok, out.GIsGamma, apart)
		}
	}
	// The proof gnark's default hash to field makes (RFC 9380 with DST).
	{
		ccs2 := ccs
		c, err := newCircuit(list, ccs2.GetNbSecretVariables()-inputs(list), true)
		if err != nil {
			t.Fatal(err)
		}
		if err := c.assign(data, rec, d); err != nil {
			t.Fatal(err)
		}
		w, _ := frontend.NewWitness(c, ecc.BN254.ScalarField())
		pr, err := groth16.Prove(ccs2, pk, w)
		if err != nil {
			t.Fatal(err)
		}
		p, _ := proofBytes(pr.(*bn254.Proof))
		add("default_hash", p)
		pub, _ := w.Public()
		if groth16.Verify(pr, vk, pub) != nil {
			t.Error("gnark's default verify refuses gnark's default proof")
		}
	}
	// The order of the public inputs: IC1 and IC2 swapped.
	out.Swapped = slices.Clone(e.VK)
	out.Swapped[16], out.Swapped[17], out.Swapped[18], out.Swapped[19] = e.VK[18], e.VK[19], e.VK[16], e.VK[17]
	// Go's references agree with gnark on the honest proof and refuse the rest.
	if !gv(proof, d) || !ethAccepts(words, proof, d) || gv(proof, d2) || ethAccepts(words, proof, d2) {
		t.Errorf("%s: the honest proof", kind)
	}
	for name, ok := range out.Gnark {
		if ok != (name == "honest") {
			t.Errorf("%s: gnark's verdict on %s: %v", kind, name, ok)
		}
	}
	for name, ok := range eth {
		if ok != (name == "honest") {
			t.Errorf("%s: the contract's equations' verdict on %s: %v", kind, name, ok)
		}
	}
	return out
}

// productNoRho is E1·E2 = 1: ethAccepts's two pairing checks, Groth16's (E1) and D's proof of knowledge (E2),
// multiplied without ρ, the random weight the contract gives E2.
func productNoRho(words, proof []byte, d *big.Int) bool {
	sum := sha256.Sum256(proof[256:320])
	h := new(big.Int).Mod(new(big.Int).SetBytes(sum[:]), r)
	var l, tt, a curve.G1Affine
	ic0, ic1, ic2, dd := g1(words[448:]), g1(words[512:]), g1(words[576:]), g1(proof[256:])
	l.Add(&ic0, tt.ScalarMultiplication(&ic1, d))
	l.Add(&l, tt.ScalarMultiplication(&ic2, h))
	l.Add(&l, &dd)
	a.Neg(&[]curve.G1Affine{g1(proof)}[0])
	ok, err := curve.PairingCheck([]curve.G1Affine{a, g1(words), l, g1(proof[192:]), dd, g1(proof[320:])},
		[]curve.G2Affine{g2(proof[64:]), g2(words[64:]), g2(words[192:]), g2(words[320:]), g2(words[768:]), g2(words[640:])})
	return ok && err == nil
}

// The circuit for the end-to-end runs: the synthetic list (every RANGE width, HALVES) with d over 3 journal lanes.
func e2eCircuit(t *testing.T, dir string) ([]op, []uint64, []uint64, *cs.R1CS, []byte, []byte, []byte) {
	at := func(name string) string { return filepath.Join(dir, name) }
	list, data := synthetic()
	rng := rand.New(rand.NewPCG(11, 13))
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
	t.Logf("end-to-end circuit: %d constraints", ccs.GetNbConstraints())
	u64s := func(xs []uint64) (b []byte) {
		for _, x := range xs {
			b = binary.LittleEndian.AppendUint64(b, x)
		}
		return b
	}
	for name, b := range map[string][]byte{"ops": encode(list), "data": u64s(data), "record": u64s(rec)} {
		if err := os.WriteFile(at(name), b, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := save(at("circuit"), ccs); err != nil {
		t.Fatal(err)
	}
	return list, data, rec, ccs, fixed, input, journal
}

// writeVectors writes a key's vectors, as JSON, to name in the folder APOGEE_WRAP_VECTORS names, if it names one.
func writeVectors(t *testing.T, name string, v vectorOut) {
	dir := os.Getenv(vectorsEnv)
	if dir == "" {
		return
	}
	b, err := json.MarshalIndent(v, "", "  ")
	if err == nil {
		err = os.WriteFile(filepath.Join(dir, name), b, 0o644)
	}
	if err != nil {
		t.Fatal(err)
	}
}

// The end-to-end circuit under the one-machine setup's keys (wrap setup): endToEnd's checks.
func TestReviewDev(t *testing.T) {
	onlySlow(t)
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, data, rec, ccs, fixed, input, journal := e2eCircuit(t, dir)
	cli(t, "setup", at("circuit"), at("pk"), at("vk"))
	writeVectors(t, "dev.json", endToEnd(t, dir, list, data, rec, ccs, fixed, input, journal, "dev"))
}

// The end-to-end circuit under a ceremony's keys: phase 1 in this process, one contribution, sealed with a fixed
// beacon; phase 2 through the CLI, two contributions, verified and sealed. endToEnd's checks, and G = γ.
func TestReviewCeremony(t *testing.T) {
	onlySlow(t)
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, data, rec, ccs, fixed, input, journal := e2eCircuit(t, dir)
	n := ecc.NextPowerOfTwo(uint64(ccs.GetNbConstraints()))
	p1 := mpcsetup.NewPhase1(n)
	p1.Contribute()
	srs := p1.Seal([]byte("review phase 1 beacon"))
	if err := writePtau(at("ptau"), &srs, uint32(bits.TrailingZeros64(n))); err != nil {
		t.Fatal(err)
	}
	t.Log("phase 1 done")
	cli(t, "p2-init", at("circuit"), at("ptau"), at("c0"))
	cli(t, "p2-contribute", at("c0"), at("c1"))
	cli(t, "p2-contribute", at("c1"), at("c2"))
	cli(t, "p2-verify", at("circuit"), at("ptau"), at("c1"), at("c2"))
	cli(t, "p2-final", at("circuit"), at("ptau"), "feedface", at("pk"), at("vk"), at("c1"), at("c2"))
	t.Log("phase 2 done")
	v := endToEnd(t, dir, list, data, rec, ccs, fixed, input, journal, "ceremony")
	if !v.GIsGamma {
		t.Error("a ceremony key with G ≠ γ")
	}
	writeVectors(t, "ceremony.json", v)
}

// The hash to field at D's edge cases, gnark's against plain SHA-256 of the EIP-197 words.
func TestReviewHashToField(t *testing.T) {
	var inf curve.G1Affine
	if m := inf.Marshal(); len(m) != 64 || !slices.Equal(m, make([]byte, 64)) {
		t.Errorf("the point at infinity marshals as %x", m)
	}
	_, _, gen, _ := curve.Generators()
	for i, p := range []curve.G1Affine{inf, gen} {
		s := sha256.Sum256(eip197(p))
		want := new(big.Int).Mod(new(big.Int).SetBytes(s[:]), r)
		if hOfGnark(p).Cmp(want) != 0 {
			t.Errorf("point %d: gnark's h differs", i)
		}
	}
	// Many random points, the reduction exercised (most SHA-256 values are at least r).
	above := 0
	for i := range 2000 {
		var p curve.G1Affine
		p.ScalarMultiplication(&gen, big.NewInt(int64(i*7919+1)))
		s := sha256.Sum256(eip197(p))
		x := new(big.Int).SetBytes(s[:])
		if x.Cmp(r) >= 0 {
			above++
		}
		if hOfGnark(p).Cmp(new(big.Int).Mod(x, r)) != 0 {
			t.Fatalf("point %d: gnark's h differs", i)
		}
	}
	t.Logf("2000 points agree; %d of their hashes were at or above r", above)
}

// d's length hints replaced by well-formed ones of another length: e a prefix of n ± 1 ones (monotone, bits), and s
// one-hot at the block of n ± 64; each refused, by Σe = n and by s_k = e_(end−64) − e_end alone. d's own equality,
// the one constraint that holds D, would refuse the moved digest without them, so the refusal must come from another
// constraint: the solver stops at the first level of constraints that fails, and the length's come before d's.
// k = 0 and k = 1 RANGE checks refuse 1, 2 and r − 1 (k = 0) or 2 and r − 1 (k = 1).
func TestReviewLengthHints(t *testing.T) {
	const lanes = 20
	list := []op{{code: opConst, k: new(big.Int)}, {code: opRecord, a: [3]uint32{lanes}}}
	ccs := compiled(t, list, fixedLanes+inputLanes+lanes, true)
	dEqual := -1 // d's own equality: the constraint that holds D, wire 1
	for i, c := range ccs.GetR1Cs() {
		for _, e := range []constraint.LinearExpression{c.L, c.R, c.O} {
			for _, x := range e {
				if x.WireID() == 1 {
					dEqual = i
				}
			}
		}
	}
	if dEqual < 0 {
		t.Fatal("no constraint holds D")
	}
	refused := func(err error) bool {
		var u *cs.UnsatisfiedConstraintError
		return errors.As(err, &u) && u.CID != dEqual
	}
	for _, n := range []int{0, 1, 47, 48, 111, 112, 139, 140} {
		rec, m := vectorRecord("stream", n, lanes)
		d := statement(m)
		w := witnessOf(t, list, len(rec), true, nil, rec, d)
		if err := ccs.IsSolved(w); err != nil {
			t.Fatalf("n = %d: %v", n, err)
		}
		for _, delta := range []int{-1, 1, -64, 64} {
			if n+delta < 0 || n+delta > 7*lanes {
				continue
			}
			prefix := solver.OverrideHint(solver.GetHintID(prefixHint), func(m *big.Int, in, out []*big.Int) error {
				return prefixHint(m, []*big.Int{big.NewInt(int64(n + delta))}, out)
			})
			last := solver.OverrideHint(solver.GetHintID(lastHint), func(m *big.Int, in, out []*big.Int) error {
				return lastHint(m, []*big.Int{new(big.Int).Add(in[0], big.NewInt(int64(delta))), in[1]}, out)
			})
			block := func(n int) int { return (prefixLen+n+9+63)/64 - 1 }
			if err := ccs.IsSolved(w, prefix); !refused(err) {
				t.Errorf("n = %d, e of n %+d: not refused by the length's constraints: %v", n, delta, err)
			}
			if block(n) != block(n+delta) {
				if err := ccs.IsSolved(w, last); !refused(err) {
					t.Errorf("n = %d, s of n %+d (block %d, not %d): not refused by the length's constraints: %v", n,
						delta, block(n+delta), block(n), err)
				}
			}
			if err := ccs.IsSolved(w, prefix, last); !refused(err) {
				t.Errorf("n = %d, e and s of n %+d: not refused by the length's constraints: %v", n, delta, err)
			}
			// Even the statement of the other length is refused with those hints: the record's n is bound.
			_, m2 := vectorRecord("stream", n+delta, lanes)
			if ccs.IsSolved(witnessOf(t, list, len(rec), true, nil, rec, statement(m2)), prefix, last) == nil {
				t.Errorf("n = %d: d of n %+d accepted", n, delta)
			}
		}
	}
	for _, c := range []struct {
		k   uint32
		bad []*big.Int
	}{{0, []*big.Int{big.NewInt(1), big.NewInt(2), new(big.Int).Sub(r, big.NewInt(1))}},
		{1, []*big.Int{big.NewInt(2), new(big.Int).Sub(r, big.NewInt(1))}}} {
		var l lister
		in := l.op(opInput, 0)
		for _, b := range c.bad {
			var ll lister
			ll.list, ll.wires = slices.Clone(l.list), l.wires
			v := ll.op(opAdd, in, ll.konst(b))
			ll.op(opRange, v, c.k)
			ccs := compiled(t, ll.list, 0, false)
			if ccs.IsSolved(witnessOf(t, ll.list, 0, false, []uint64{0}, nil, new(big.Int))) == nil {
				t.Errorf("RANGE %d of %v accepted", c.k, b)
			}
		}
	}
}

// A circuit that leaves d free, the arithmetic fixture's without d (TestCeremony's before it bound d): d is in no
// constraint, so the setup leaves IC1, d's point in the key, at infinity, and under the key's points the contract's
// equations accept the proof at any d. vkWords, and so wrap export, refuses the key.
func TestReviewUnconstrainedD(t *testing.T) {
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, wits, _ := fixture(t, "arith")
	ccs := compiled(t, list, 0, false)
	pk, vk, err := groth16.Setup(ccs)
	if err != nil {
		t.Fatal(err)
	}
	k := vk.(*bn254.VerifyingKey)
	if k.G1.K[0].IsInfinity() || !k.G1.K[1].IsInfinity() || k.G1.K[2].IsInfinity() {
		t.Fatalf("IC0 at infinity %v, IC1 (d's) at infinity %v, IC2 (h's) at infinity %v: IC1 alone should be",
			k.G1.K[0].IsInfinity(), k.G1.K[1].IsInfinity(), k.G1.K[2].IsInfinity())
	}
	w := witnessOf(t, list, 0, false, wits[0][0], nil, new(big.Int))
	proof, err := groth16.Prove(ccs, pk, w, backend.WithProverHashToFieldFunction(hashToField()))
	if err != nil {
		t.Fatal(err)
	}
	b, err := proofBytes(proof.(*bn254.Proof))
	if err != nil {
		t.Fatal(err)
	}
	// The key's nine points as vkWords writes a key's: under them every d passes.
	ck := k.CommitmentKeys[0]
	words := eip197(k.G1.Alpha, k.G2.Beta, k.G2.Gamma, k.G2.Delta, k.G1.K[0], k.G1.K[1], k.G1.K[2], ck.G, ck.GSigmaNeg)
	for _, d := range []*big.Int{new(big.Int), big.NewInt(1), new(big.Int).Lsh(big.NewInt(12345), 200)} {
		if !ethAccepts(words, b, d) {
			t.Errorf("d = %v: the equations refuse the proof", d)
		}
	}
	if _, err := vkWords(k); err == nil || !strings.Contains(err.Error(), "IC1") {
		t.Errorf("vkWords: %v, not a refusal of IC1 at infinity", err)
	}
	err = errors.Join(save(at("circuit"), ccs), save(at("pk"), writeFunc(pk.WriteRawTo)),
		save(at("vk"), writeFunc(vk.WriteRawTo)))
	if err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"export", at("vk"), at("circuit"), at("pk")}, io.Discard); err == nil ||
		!strings.Contains(err.Error(), "IC1") {
		t.Errorf("wrap export: %v, not a refusal of IC1 at infinity", err)
	}
}

// The digest's spreads forged, the values kept: a chunk's spread not its value's (one more, or another chunk's), a
// split's n spread wrong, o's spread off the spread table, n's low half moved by one with its spread recomputed (n + 1
// whose spread is a true spread, the identity S = spread(n) + 2·spread(o) (2·spread(n) + spread(o)) then failing);
// counts lenient (only on-table queries counted), so that only a constraint can refuse: the lookups', or, where a
// forgery moves the digest, d's own equality first, D being the honest d.
func TestReviewDigestSpreads(t *testing.T) {
	const lanes = 20
	list := []op{{code: opConst, k: new(big.Int)}, {code: opRecord, a: [3]uint32{lanes}}}
	ccs := compiled(t, list, fixedLanes+inputLanes+lanes, true)
	rec, m := vectorRecord("stream", 77, lanes)
	w := witnessOf(t, list, len(rec), true, nil, rec, statement(m))
	if err := ccs.IsSolved(w); err != nil {
		t.Fatal(err)
	}
	lenient := solver.OverrideHint(solver.GetHintID(countHint), lenientCount)
	over := func(f solver.Hint, edit func(in, out []*big.Int)) []solver.Option {
		var calls atomic.Int32 // the solver runs a level's hints in parallel
		return append(forge(t), lenient, solver.OverrideHint(solver.GetHintID(f), func(m *big.Int, in, out []*big.Int) error {
			err := f(m, in, out)
			if calls.Add(1) == 7 { // one call, the seventh the solver makes
				edit(in, out)
			}
			return err
		}))
	}
	cases := map[string][]solver.Option{
		"a chunk's spread plus one": over(chunksHint, func(in, out []*big.Int) {
			out[len(out)-1].Add(out[len(out)-1], big.NewInt(1))
		}),
		"a chunk's spread times 4 (its value moved up a bit)": over(chunksHint, func(in, out []*big.Int) {
			out[len(out)-1].Lsh(out[len(out)-1], 2)
		}),
		"split: n's low spread plus 2 (a spread digit carried)": over(splitHint, func(in, out []*big.Int) {
			out[2].Add(out[2], big.NewInt(2))
		}),
		"split: o's spread plus one (no spread)": over(splitHint, func(in, out []*big.Int) {
			out[4].Add(out[4], big.NewInt(1))
		}),
		"split: n + 1, its spreads true": over(splitHint, func(in, out []*big.Int) {
			out[0].Add(out[0], big.NewInt(1)).And(out[0], big.NewInt(0xffff))
			out[2].SetUint64(spread(out[0].Uint64()))
		}),
		"split: n and o swapped": over(splitHint, func(in, out []*big.Int) {
			s := in[0].Uint64()
			n, o := compact(s>>1), compact(s)
			if in[1].Sign() != 0 {
				n, o = o, n
			}
			// n, o are now the other half's: compact(S>>1) where the low bits are wanted, and the reverse
			for i, x := range []uint64{n & 0xffff, n >> 16, spread(n & 0xffff), spread(n >> 16), spread(o & 0xffff)} {
				out[i].SetUint64(x)
			}
		}),
	}
	for name, o := range cases {
		var u *cs.UnsatisfiedConstraintError
		err := ccs.IsSolved(w, o...)
		if !errors.As(err, &u) {
			t.Errorf("%s: %v", name, err)
		} else {
			t.Logf("%s: refused (%v)", name, strings.SplitN(err.Error(), "\n", 2)[0][:min(80, len(strings.SplitN(err.Error(), "\n", 2)[0]))])
		}
	}
	if err := ccs.IsSolved(w, append(forge(t), lenient)...); err != nil {
		t.Errorf("the lenient hints on honest values: %v", err)
	}
}

// d's top 3 bits: the last block's h0, chunked at 29, its chunk 3 (bits 22..29, 7 bits) moved up by 2^7 and its top
// chunk (bits 29..32) down by one, the spreads recomputed, so h0's value is kept but its low 29 bits gain 2^29: the
// circuit's d would be d + 2^253 (mod r). With D set to that and lenient counts (only on-table queries counted), only
// the lookups' constraints can refuse. A control: the same override, the forgery off, D = d, solves.
func TestReviewTopBits(t *testing.T) {
	const lanes = 20
	list := []op{{code: opConst, k: new(big.Int)}, {code: opRecord, a: [3]uint32{lanes}}}
	ccs := compiled(t, list, fixedLanes+inputLanes+lanes, true)
	lenient := solver.OverrideHint(solver.GetHintID(countHint), lenientCount)
	// where is the constraint u names, and whether it holds a wire made at or after the commitment's: one of the
	// lookups' checks, made after the challenge.
	h, all := ccs.GetCommitments().(constraint.Groth16Commitments)[0].CommitmentIndex, ccs.GetR1Cs()
	where := func(u *cs.UnsatisfiedConstraintError) (string, bool) {
		past := false
		for _, e := range []constraint.LinearExpression{all[u.CID].L, all[u.CID].R, all[u.CID].O} {
			for _, x := range e {
				past = past || x.WireID() >= h
			}
		}
		return fmt.Sprintf("constraint #%d, past the commitment: %v", u.CID, past), past
	}
	tried := 0
	for n := 0; n <= 7*lanes && tried < 6; n += 13 {
		rec, m := vectorRecord("stream", n, lanes)
		sum := sha256.Sum256(m)
		top := uint64(binary.BigEndian.Uint32(sum[:4]))
		if top>>29 == 0 {
			continue
		}
		tried++
		d := statement(m)
		over := func(on bool, fired *int32) solver.Option {
			return solver.OverrideHint(solver.GetHintID(chunksHint), func(f *big.Int, in, out []*big.Int) error {
				err := chunksHint(f, in, out)
				x := new(big.Int).Mod(in[0], big.NewInt(1<<32)).Uint64()
				if len(in) == 7 && in[1].Sign() != 0 && in[6].Uint64() == 29 && x == top {
					*fired++
					if on {
						d3, d4 := out[3].Uint64()+128, out[4].Uint64()-1
						out[3].SetUint64(d3)
						out[4].SetUint64(d4)
						out[8].SetUint64(spread(d3))
						out[9].SetUint64(spread(d4))
					}
				}
				return err
			})
		}
		var fired int32
		w := witnessOf(t, list, len(rec), true, nil, rec, d)
		if err := ccs.IsSolved(w, append(forge(t), lenient, over(false, &fired))...); err != nil || fired == 0 {
			t.Fatalf("n = %d: the control (fired %d): %v", n, fired, err)
		}
		fired = 0
		dd := new(big.Int).Add(d, new(big.Int).Lsh(big.NewInt(1), 253))
		dd.Mod(dd, r)
		w2 := witnessOf(t, list, len(rec), true, nil, rec, dd)
		err := ccs.IsSolved(w2, append(forge(t), lenient, over(true, &fired))...)
		var u *cs.UnsatisfiedConstraintError
		switch {
		case fired == 0:
			t.Errorf("n = %d: the forgery never fired", n)
		case err == nil:
			t.Errorf("n = %d: D = d + 2^253 mod r ACCEPTED (d + 2^253 < r: %v)", n, new(big.Int).Add(d, new(big.Int).Lsh(big.NewInt(1), 253)).Cmp(r) < 0)
		case !errors.As(err, &u):
			t.Errorf("n = %d: refused, but not by a constraint: %v", n, err)
		default:
			at, past := where(u)
			if !past { // D is the digest the forgery gives, so d's own equality holds and a lookup must refuse
				t.Errorf("n = %d: refused by %s, not by a lookup", n, at)
			}
			t.Logf("n = %d (top 3 bits %d, d + 2^253 < r: %v): refused by %s", n, top>>29,
				new(big.Int).Add(d, new(big.Int).Lsh(big.NewInt(1), 253)).Cmp(r) < 0, at)
		}
	}
	if tried == 0 {
		t.Fatal("no statement with its top bits set")
	}
	// The forgery with D = d: the circuit's d moved, so D's own equality (in Define, before the tables) refuses first.
	rec, m := vectorRecord("stream", 0, lanes)
	sum := sha256.Sum256(m)
	top := uint64(binary.BigEndian.Uint32(sum[:4]))
	o := solver.OverrideHint(solver.GetHintID(chunksHint), func(f *big.Int, in, out []*big.Int) error {
		err := chunksHint(f, in, out)
		if x := new(big.Int).Mod(in[0], big.NewInt(1<<32)).Uint64(); len(in) == 7 && in[1].Sign() != 0 &&
			in[6].Uint64() == 29 && x == top {
			d3, d4 := out[3].Uint64()+128, out[4].Uint64()-1
			out[3].SetUint64(d3)
			out[4].SetUint64(d4)
			out[8].SetUint64(spread(d3))
			out[9].SetUint64(spread(d4))
		}
		return err
	})
	err := ccs.IsSolved(witnessOf(t, list, len(rec), true, nil, rec, statement(m)), append(forge(t), lenient, o)...)
	var u *cs.UnsatisfiedConstraintError
	if !errors.As(err, &u) {
		t.Fatalf("the forgery with D = d: %v", err)
	}
	at, _ := where(u)
	t.Logf("the forgery with D = d: refused by %s; %d constraints", at, ccs.GetNbConstraints())
}

// RANGE of a constant operand: the compile refuses one at or above 2^k (canonical value), and takes one below; from
// k = 254 every constant passes, being below r < 2^254.
func TestReviewRangeConstants(t *testing.T) {
	two := func(k int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(k)) }
	sub := func(a *big.Int, b int64) *big.Int { return new(big.Int).Sub(a, big.NewInt(b)) }
	for _, c := range []struct {
		k  uint32
		v  *big.Int
		ok bool
	}{
		{0, big.NewInt(0), true}, {0, big.NewInt(1), false}, {1, big.NewInt(1), true}, {1, big.NewInt(2), false},
		{8, big.NewInt(255), true}, {8, big.NewInt(256), false}, {13, sub(two(13), 1), true}, {13, two(13), false},
		{253, sub(two(253), 1), true}, {253, two(253), false}, {253, sub(r, 1), false}, {254, sub(r, 1), true},
		{8, sub(r, 1), false}, // −1
	} {
		var l lister
		l.op(opInput, 0)
		l.op(opRange, l.konst(c.v), c.k)
		_, err := compile(l.list, 0, false)
		if (err == nil) != c.ok {
			t.Errorf("RANGE %d of the constant %v: compiled %v, want %v (%v)", c.k, c.v, err == nil, c.ok, err)
		}
	}
}
