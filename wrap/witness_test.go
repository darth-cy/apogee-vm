package main

import (
	"cmp"
	"encoding/binary"
	"errors"
	"fmt"
	"maps"
	"math/big"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/witness"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
)

// The witness check: the wrap step's compiled circuit refuses a cheating prover's witness. The wrap step is the check
// of the top proof that the Groth16 circuit runs, an op list (ops.go) compiled to constraints (circuit.go); a witness
// is a value for every wire of the circuit. The prover supplies the data tape's lanes (the top proof's values), the
// record's lanes (the statement: fam, the digest of the program identities the verifier admits; the program's
// identity; the setup claim the opening proves; the input and the journal), d (the circuit's one public input, the
// SHA-256 digest of the statement that the verifier contract recomputes), and every hint's outputs, which may be
// anything: the constraints alone must hold them. p is 2^64 − 59, the prime of the proof's field.
//
// The check loads the circuit from its file as prove loads it, and solves it with the witness prove makes from the op
// list, a batch's data tape and its record; then each case changes that witness, or the outputs of one call of a hint,
// and the circuit must refuse it by a constraint that does not hold (gnark's UnsatisfiedConstraintError), not by any
// other error. The cases run with forging hints (forge, lenientCount, lenientSplit): each lookup table's counts taken
// over the queries in the table only, and a value past its bound put in the limb that leaves its table, so that no
// hint stops the solver with an error of its own and only a constraint can refuse.
//
// The full-size check, on the wrap step's circuit as compiled, is skipped unless APOGEE_WRAP_FULL names the folder of
// w.circuit and, unless APOGEE_WRAP_FULL_LIST names another, of the op list it was compiled from with a batch's data
// tape and record: w.ops, w.data and w.record, as the Rust test a_final_proof_wraps writes them
// (crates/recursion/tests/wrap.rs). Run it with -v and -timeout 0: a line a case, then the line "WITNESS CHECK: N
// cases, all refused", or how many were not. The package's test files must be those of the commit whose wrap CLI
// compiled the circuit, as the witness is built by this package's code.
const (
	fullEnv     = "APOGEE_WRAP_FULL"
	fullListEnv = "APOGEE_WRAP_FULL_LIST"
)

// witnessFiles are the check's files, each as the CLI reads it: the compiled circuit (compile's output), the op list
// it was compiled from, and a batch's data tape and record (prove's inputs).
type witnessFiles struct{ circuit, ops, data, record string }

// The witness check on a small circuit of the wrap step's make (smallWrap, 20 journal lanes), compiled here, its files
// written and read back as the full-size check reads the wrap step's: every case refused, on every run.
func TestWitness(t *testing.T) {
	list, data, rec := smallWrap(t, 20)
	f := writeWitnessFiles(t, list, data, rec)
	if err := save(f.circuit, compiled(t, list, len(rec), true)); err != nil {
		t.Fatal(err)
	}
	checkWitness(t, f)
}

// The witness check on a small circuit of the wrap step's make over the wrap step's whole record (smallWrap, 2340
// journal lanes), compiled as the wrap step's was: by the wrap CLI, built here from this package with go build, its
// compile command run. The CLI names this package's hints otherwise than a test binary does (see circuitHints): this
// test runs the full-size check's path, at a small size.
func TestWitnessCLI(t *testing.T) {
	gobin, err := exec.LookPath("go")
	if err != nil {
		t.Skip("no go command to build the wrap CLI with")
	}
	list, data, rec := smallWrap(t, journalLanes)
	f := writeWitnessFiles(t, list, data, rec)
	bin := filepath.Join(filepath.Dir(f.circuit), "wrap")
	start := time.Now()
	if out, err := exec.Command(gobin, "build", "-buildvcs=false", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("go build: %v\n%s", err, out)
	}
	built := time.Since(start)
	start = time.Now()
	if out, err := exec.Command(bin, "compile", f.ops, f.circuit).CombinedOutput(); err != nil {
		t.Fatalf("wrap compile: %v\n%s", err, out)
	}
	t.Logf("the CLI built in %s, its compile run in %s", secs(built), secs(time.Since(start)))
	checkWitness(t, f)
}

// writeWitnessFiles writes the list, the data tape and the record, each as the CLI reads it, in a new folder, the
// circuit's file to be written beside them.
func writeWitnessFiles(t *testing.T, list []op, data, rec []uint64) witnessFiles {
	t.Helper()
	dir := t.TempDir()
	f := witnessFiles{filepath.Join(dir, "w.circuit"), filepath.Join(dir, "w.ops"), filepath.Join(dir, "w.data"),
		filepath.Join(dir, "w.record")}
	u64s := func(xs []uint64) (b []byte) {
		for _, x := range xs {
			b = binary.LittleEndian.AppendUint64(b, x)
		}
		return b
	}
	var err error
	for path, b := range map[string][]byte{f.ops: encode(list), f.data: u64s(data), f.record: u64s(rec)} {
		err = errors.Join(err, os.WriteFile(path, b, 0o644))
	}
	if err != nil {
		t.Fatal(err)
	}
	return f
}

// The witness check on the wrap step's circuit, from the folders APOGEE_WRAP_FULL and APOGEE_WRAP_FULL_LIST name.
func TestWitnessFull(t *testing.T) {
	dir := os.Getenv(fullEnv)
	if dir == "" {
		t.Skipf("%s names no folder of w.circuit, w.ops, w.data and w.record", fullEnv)
	}
	lists := cmp.Or(os.Getenv(fullListEnv), dir)
	checkWitness(t, witnessFiles{filepath.Join(dir, "w.circuit"), filepath.Join(lists, "w.ops"),
		filepath.Join(lists, "w.data"), filepath.Join(lists, "w.record")})
}

// smallWrap is an op list of the wrap step's make at a small size: the lists of the arithmetic and GKR fixtures (the
// Rust builder's, in testdata), each with its checks of the values its wires must take (fixture), one after the other
// (join); then each lane of a record of the journal lanes given read, held below 2^56, and held equal to a lane of the
// data tape held below p, as the wrap step's list binds its record to the proof it checks. Its data tape is the
// fixtures' honest ones, then the record's lanes; its record random, with the vault's 308-byte input and a 100-byte
// journal.
func smallWrap(t *testing.T, journal int) (list []op, data, rec []uint64) {
	var parts [][]op
	for _, name := range []string{"arith", "gkr"} {
		l, wits, checks := fixture(t, name)
		if len(wits[0][0]) != inputs(l) {
			t.Fatalf("%s: %d data lanes, the list reads %d", name, len(wits[0][0]), inputs(l))
		}
		parts = append(parts, append(l, checks...))
		data = append(data, wits[0][0]...)
	}
	rng := rand.New(rand.NewPCG(11, 13))
	random := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Uint32())
		}
		return b
	}
	fixed, input, out := random(504), random(inputLen), random(100)
	binary.LittleEndian.PutUint32(fixed[496:], inputLen)
	binary.LittleEndian.PutUint32(fixed[500:], uint32(len(out)))
	rec = record(fixed, input, out, journal)
	l := lister{list: join(parts...)}
	l.wires = wiresOf(l.list)
	at, gap := uint32(len(data)), l.konst(new(big.Int).Sub(pow2(64), p64))
	for j := range rec {
		x := l.op(opRecord, uint32(j))
		l.op(opRange, x, 56)
		y := l.op(opInput, at+uint32(j))
		l.op(opRange, y, 64)
		l.op(opRange, l.op(opAdd, y, gap), 64)
		l.op(opEqual, y, x)
	}
	return l.list, append(data, rec...), rec
}

// join is the lists one after another, each one's wires and data lanes numbered on from those of the lists before
// it; they share the record.
func join(lists ...[]op) (out []op) {
	var wires uint32
	var lanes int
	for _, list := range lists {
		for _, o := range list {
			o.terms = slices.Clone(o.terms)
			switch o.code {
			case opConst, opRecord:
			case opInput:
				o.a[0] += uint32(lanes)
			case opRange: // its second operand a width
				o.a[0] += wires
			case opLin: // its operand the term count
				for j := range o.terms {
					o.terms[j].w += wires
				}
			default:
				for j := range nOperands[o.code] {
					o.a[j] += wires
				}
			}
			out = append(out, o)
		}
		wires, lanes = wires+wiresOf(list), lanes+inputs(list)
	}
	return out
}

// witnessFor is the witness prove makes (main.go) of the list's circuit ccs: a circuit of the record lanes ccs has,
// assigned the data tape's first lanes, the record and d. edit, if any, then changes the assignment, as a prover may
// give any value of the field for any lane.
func witnessFor(ccs *cs.R1CS, list []op, data, rec []uint64, d *big.Int, edit func(*Circuit)) (witness.Witness, error) {
	c, err := newCircuit(list, ccs.GetNbSecretVariables()-inputs(list), true)
	if err != nil {
		return nil, err
	}
	if err := c.assign(data, rec, d); err != nil {
		return nil, err
	}
	if edit != nil {
		edit(c)
	}
	return frontend.NewWitness(c, ecc.BN254.ScalarField())
}

// dOf is d of a record, as prove computes it.
func dOf(rec []uint64) (*big.Int, error) {
	m, err := message(rec)
	if err != nil {
		return nil, err
	}
	return statement(m), nil
}

// wcase is a witness the circuit must refuse: the honest one with a lane, d or a record byte changed, or with the
// outputs of one call of a hint changed.
type wcase struct {
	name string
	w    func() (witness.Witness, error) // nil: the honest witness
	pick *pick                           // the hint call it changes, if any
	skip string                          // why it cannot run on this circuit, if it cannot
}

// checkWitness is the witness check over the files: the circuit loaded once for every case, a line a case with its
// outcome and time, then the line "WITNESS CHECK: N cases, all refused", or how many were not, which fails t.
func checkWitness(t *testing.T, f witnessFiles) {
	t.Helper()
	ccs, list, data, rec := loadWitnessFiles(t, f)
	rekey, note, err := circuitHints(ccs)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("hints     %s", note)
	as := func(opts ...solver.Option) []solver.Option { return append(slices.Clone(opts), rekey) }
	d, err := dOf(rec)
	if err != nil {
		t.Fatalf("the record: %v", err)
	}
	honest, err := witnessFor(ccs, list, data, rec, d, nil)
	if err != nil {
		t.Fatalf("the honest witness: %v", err)
	}
	pub, err := honest.Public()
	if err != nil {
		t.Fatal(err)
	}
	if v, ok := pub.Vector().(fr.Vector); !ok || len(v) != 1 || v[0].BigInt(new(big.Int)).Cmp(d) != 0 {
		t.Fatal("the honest witness's public input is not d")
	}
	start := time.Now()
	if err := ccs.IsSolved(honest, as()...); err != nil {
		t.Fatalf("the honest witness, the honest hints: %v", err)
	}
	t.Logf("solved    %s  the honest witness, the honest hints; d = 0x%064x", secs(time.Since(start)), d)

	// The forging hints, each case's base, and the hint calls the cases change, chosen as the honest witness solves.
	lenient := append(forge(t), solver.OverrideHint(solver.GetHintID(countHint), lenientCount),
		solver.OverrideHint(solver.GetHintID(splitHint), lenientSplit))
	cfg, err := solver.NewConfig(lenient...)
	if err != nil {
		t.Fatal(err)
	}
	base, picks := cfg.HintFunctions, hintPicks()
	start = time.Now()
	if err := ccs.IsSolved(honest, as(append(slices.Clone(lenient), recording(base, picks)...)...)...); err != nil {
		t.Fatalf("the honest witness, the forging hints: %v", err)
	}
	t.Logf("solved    %s  the honest witness, the forging hints", secs(time.Since(start)))

	var cases []wcase
	cases = append(cases, laneCases(t, ccs, list, data, rec, d)...)
	for _, p := range picks {
		c := wcase{name: p.name, pick: p}
		if p.first == nil {
			c.skip = "no such call in this circuit"
		} else {
			c.name += fmt.Sprintf(" (1 of its %d calls; %d with those inputs)", p.calls.Load(), p.same)
		}
		cases = append(cases, c)
	}
	cases = append(cases, recordCases(ccs, list, data, rec, d)...)

	var refused, bad, skipped int
	for _, c := range cases {
		if c.skip != "" {
			t.Logf("skipped   %s: %s", c.name, c.skip)
			skipped++
			continue
		}
		w := honest
		if c.w != nil {
			if w, err = c.w(); err != nil {
				t.Errorf("ERROR     %s: its witness: %v", c.name, err)
				bad++
				continue
			}
		}
		opts := slices.Clone(lenient)
		if c.pick != nil {
			opts = append(opts, c.pick.option(base)) // the later override stands
		}
		start := time.Now()
		err := ccs.IsSolved(w, as(opts...)...)
		took := secs(time.Since(start))
		var u *cs.UnsatisfiedConstraintError
		switch {
		case c.pick != nil && c.pick.changed.Load() == 0:
			t.Errorf("NOT RUN   %s  %s: the solver never ran the chosen call", took, c.name)
			bad++
		case errors.As(err, &u):
			t.Logf("refused   %s  constraint %d  %s", took, u.CID, c.name)
			refused++
		case err == nil:
			t.Errorf("ACCEPTED  %s  %s", took, c.name)
			bad++
		default:
			t.Errorf("ERROR     %s  %s: no constraint refused it: %v", took, c.name, err)
			bad++
		}
	}
	t.Logf("%d constraints; %s", ccs.GetNbConstraints(), memoryLine())
	if bad == 0 {
		t.Logf("WITNESS CHECK: %d cases, all refused (%d skipped)", refused, skipped)
	} else {
		t.Errorf("WITNESS CHECK: %d cases, %d refused, %d NOT refused (%d skipped)", refused+bad, refused, bad,
			skipped)
	}
}

// loadWitnessFiles reads the files: the circuit as prove loads it, refusing one without the wrap step's one
// commitment (its lookups', to private wires alone), the list, the data tape and the record.
func loadWitnessFiles(t *testing.T, f witnessFiles) (*cs.R1CS, []op, []uint64, []uint64) {
	t.Helper()
	start := time.Now()
	ccs := new(cs.R1CS)
	if err := load(f.circuit, ccs); err != nil {
		t.Fatalf("the circuit %s: %v", f.circuit, err)
	}
	if err := oneCommitment(ccs, true); err != nil {
		t.Fatalf("the circuit %s: %v", f.circuit, err)
	}
	loaded := time.Since(start)
	h, err := fileHash(f.circuit)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("circuit   %s  %s: SHA-256 %s, %d constraints, %d wires", secs(loaded), f.circuit, h,
		ccs.GetNbConstraints(), ccs.GetNbInternalVariables()+ccs.GetNbPublicVariables()+ccs.GetNbSecretVariables())
	start = time.Now()
	b, err := os.ReadFile(f.ops)
	if err != nil {
		t.Fatal(err)
	}
	list, err := decode(b)
	if err != nil {
		t.Fatalf("the list %s: %v", f.ops, err)
	}
	var data, rec []uint64
	for p, path := range map[*[]uint64]string{&data: f.data, &rec: f.record} {
		b, err := os.ReadFile(path)
		if err == nil {
			*p, err = lanes(b)
		}
		if err != nil {
			t.Fatalf("%s: %v", path, err)
		}
	}
	t.Logf("list      %s  %s: %d ops, reading %d data lanes; %s: %d lanes; %s: %d lanes", secs(time.Since(start)),
		f.ops, len(list), inputs(list), f.data, len(data), f.record, len(rec))
	return ccs, list, data, rec
}

// circuitHints is the solver option that puts each of this package's hints, as the options before it leave it, under
// the ID the circuit's file names it by, where that is not this binary's. A hint's ID is a hash of its function's
// name, package path and all, and the file names each hint the circuit calls: the wrap CLI is package main, so a
// circuit it compiled calls main.divHint, which a test binary names github.com/darth-cy/apogee-vm/wrap.divHint, and
// without the option the solver finds none of the circuit's hints. The note it returns says how they were found.
func circuitHints(ccs *cs.R1CS) (solver.Option, string, error) {
	cfg, err := solver.NewConfig()
	if err != nil {
		return nil, "", err
	}
	pkg := strings.TrimSuffix(solver.GetHintName(divHint), "divHint") // this package's path and a dot
	ours := map[string]solver.HintID{}                                // this package's hints by name, its path cut
	for _, f := range solver.GetRegisteredHints() {
		if name, ok := strings.CutPrefix(solver.GetHintName(f), pkg); ok {
			ours[name] = solver.GetHintID(f)
		}
	}
	ids := map[solver.HintID]solver.HintID{} // this binary's ID of a hint → the file's
	var same int
	var renamed []string
	for id, name := range ccs.MHintsDependencies {
		if _, ok := cfg.HintFunctions[id]; ok {
			same++
			continue
		}
		fn, ok := strings.CutPrefix(name, "main.")
		if mine, known := ours[fn]; ok && known {
			ids[mine] = id
			renamed = append(renamed, fn)
			continue
		}
		return nil, "", fmt.Errorf("the circuit calls the hint %s (ID %d), which this binary does not have", name, id)
	}
	slices.Sort(renamed)
	note := fmt.Sprintf("the circuit calls %d hints, %d by this binary's names", same+len(renamed), same)
	if len(renamed) > 0 {
		note += fmt.Sprintf(", %d by package main's (the CLI's), each found by its name: %s", len(renamed),
			strings.Join(renamed, ", "))
	}
	return func(c *solver.Config) error {
		for mine, theirs := range ids {
			c.HintFunctions[theirs] = c.HintFunctions[mine]
		}
		return nil
	}, note, nil
}

// laneKind is how the list holds and reads a data lane: the narrowest RANGE it holds the lane to (RANGE holds a value
// below 2^k), 255 for none; whether it holds it below p too, the lane plus 2^64 − p held below 2^64 (Ops::canonical);
// and the ops that read it besides those checks, a bit an op code, bit mulByConst a MUL by a constant. The list's ops
// (ops.go) are arithmetic (ADD, SUB, MUL, LIN a linear combination), hints the ops after them hold (DIV a quotient by
// a constant, INV an inverse mod p, HALVES a value's two 127-bit halves), PERM the Poseidon2 permutation, and checks
// (RANGE, EQUAL).
type laneKind struct {
	width   int
	belowP  bool
	readers uint16
}

const mulByConst byte = 13

func (k laneKind) String() string {
	var s string
	switch {
	case k.width == 1:
		s = "a bit"
	case k.width < 64:
		s = fmt.Sprintf("held below 2^%d", k.width)
	case k.width == 64:
		s = "held below 2^64"
	default:
		s = "no range check of its own"
	}
	if k.belowP {
		s += " and below p"
	}
	names := map[byte]string{opAdd: "ADD", opSub: "SUB", opMul: "MUL", opDiv: "DIV", opInv: "INV", opEqual: "EQUAL",
		opPerm: "PERM", opHalves: "HALVES", opLin: "LIN", mulByConst: "MUL by a constant"}
	var read []string
	for _, code := range slices.Sorted(maps.Keys(names)) {
		if k.readers>>code&1 == 1 {
			read = append(read, names[code])
		}
	}
	if len(read) == 0 {
		return s + ", read by no other op"
	}
	return s + ", read by " + strings.Join(read, ", ")
}

// laneKinds is each of the first n data lanes' kind in the list.
func laneKinds(list []op, n int) []laneKind {
	kinds := make([]laneKind, n)
	for j := range kinds {
		kinds[j].width = 255
	}
	lane := make([]int32, wiresOf(list)) // the data lane a wire is, or −1
	for i := range lane {
		lane[i] = -1
	}
	konst := make([]bool, len(lane))
	gap, gaps := new(big.Int).Sub(pow2(64), p64), map[uint32]bool{}
	read := func(x uint32, code byte) {
		if l := lane[x]; l >= 0 {
			kinds[l].readers |= 1 << code
		}
	}
	var w uint32
	for _, o := range list {
		switch o.code {
		case opConst:
			konst[w] = true
			if o.k.Cmp(gap) == 0 {
				gaps[w] = true
			}
		case opInput:
			lane[w] = int32(o.a[0])
		case opRecord:
		case opRange:
			if l := lane[o.a[0]]; l >= 0 {
				kinds[l].width = min(kinds[l].width, int(o.a[1]))
			}
		case opAdd:
			for j, x := range o.a[:2] {
				if l := lane[x]; l >= 0 && gaps[o.a[1-j]] {
					kinds[l].belowP = true
				} else {
					read(x, opAdd)
				}
			}
		case opMul:
			for j, x := range o.a[:2] {
				if konst[o.a[1-j]] {
					read(x, mulByConst)
				} else {
					read(x, opMul)
				}
			}
		case opLin:
			for _, t := range o.terms {
				read(t.w, opLin)
			}
		default:
			for _, x := range o.a[:nOperands[o.code]] {
				read(x, o.code)
			}
		}
		w += nWires[o.code]
	}
	return kinds
}

// nudged is v as a prover moves it within the lane's own checks: a bit flipped; else one more, or one less where one
// more passes the lane's bound, 2^width and, where the list holds the lane below p, p.
func nudged(v uint64, k laneKind) uint64 {
	if k.width == 1 {
		return v ^ 1
	}
	top := uint64(1<<64 - 1)
	if k.width < 64 {
		top = 1<<k.width - 1
	}
	if k.belowP {
		top = min(top, p64.Uint64()-1)
	}
	if v < top {
		return v + 1
	}
	return v - 1
}

// laneCases are the data tape's: the first, middle and last lanes moved, and a lane of each kind the list tells apart,
// the most numerous first, at most eight but every way of holding a lane among them; then lanes past their bounds:
// a lane held below p at its value + p, the same value mod p, at or above 2^64, and below 2^64, where one is below 59;
// the narrowest lane held below 2^w, w from 2 to 63, at its value + 2^w; and a bit at 2.
func laneCases(t *testing.T, ccs *cs.R1CS, list []op, data, rec []uint64, d *big.Int) []wcase {
	t.Helper()
	n := inputs(list)
	if n == 0 {
		return []wcase{{name: "a data lane", skip: "the list reads no data lane"}}
	}
	kinds := laneKinds(list, n)
	groups := map[laneKind][]int{}
	for j, k := range kinds {
		groups[k] = append(groups[k], j)
	}
	order := slices.SortedFunc(maps.Keys(groups), func(a, b laneKind) int {
		return cmp.Or(cmp.Compare(len(groups[b]), len(groups[a])), cmp.Compare(groups[a][0], groups[b][0]))
	})
	t.Logf("lanes     %d data lanes of %d kinds, by how the list holds and reads them:", n, len(order))
	for i, k := range order[:min(len(order), 16)] {
		t.Logf("          kind %d: %d lanes, the first %d: %v", i+1, len(groups[k]), groups[k][0], k)
	}
	chosen := map[int]string{0: "the first", n / 2: "the middle", n - 1: "the last"}
	type holding struct {
		width  int
		belowP bool
	}
	held := map[holding]bool{} // the ways of holding a lane among the chosen kinds
	take := func(k laneKind) {
		g := groups[k]
		if _, ok := chosen[g[len(g)/2]]; !ok {
			chosen[g[len(g)/2]] = fmt.Sprintf("kind %d", slices.Index(order, k)+1)
		}
		held[holding{k.width, k.belowP}] = true
	}
	for _, k := range order[:min(len(order), 8)] {
		take(k)
	}
	for _, k := range order {
		if !held[holding{k.width, k.belowP}] {
			take(k)
		}
	}
	lane := func(j int, v any) func() (witness.Witness, error) {
		return func() (witness.Witness, error) {
			return witnessFor(ccs, list, data, rec, d, func(c *Circuit) { c.Data[j] = v })
		}
	}
	var out []wcase
	for _, j := range slices.Sorted(maps.Keys(chosen)) {
		v := nudged(data[j], kinds[j])
		out = append(out, wcase{name: fmt.Sprintf("data lane %d, %s (%v), moved: %d to %d", j, chosen[j], kinds[j],
			data[j], v), w: lane(j, v)})
	}

	// Lanes past their bounds, from the middle of the tape on.
	find := func(ok func(j int) bool) int {
		for i := range n {
			if j := (n/2 + i) % n; ok(j) {
				return j
			}
		}
		return -1
	}
	past := func(name string, ok func(j int) bool, value func(v uint64) *big.Int) wcase {
		j := find(ok)
		if j < 0 {
			return wcase{name: name, skip: "no such lane"}
		}
		v := value(data[j])
		return wcase{name: fmt.Sprintf("data lane %d, %s (%v): %d to %v", j, name, kinds[j], data[j], v),
			w: lane(j, v)}
	}
	plus := func(k *big.Int) func(v uint64) *big.Int {
		return func(v uint64) *big.Int { return new(big.Int).Add(new(big.Int).SetUint64(v), k) }
	}
	fp := func(j int) bool { return kinds[j].belowP && kinds[j].width == 64 }
	narrowest := 64
	for _, k := range kinds {
		if k.width > 1 && k.width < narrowest {
			narrowest = k.width
		}
	}
	out = append(out,
		past("a lane held below p at its value + p, the same value mod p, at or above 2^64",
			func(j int) bool { return fp(j) && data[j] >= 59 }, plus(p64)),
		past("a lane held below p at its value + p, the same value mod p, below 2^64 but not below p",
			func(j int) bool { return fp(j) && data[j] < 59 }, plus(p64)))
	if narrowest < 64 {
		out = append(out, past(fmt.Sprintf("a lane held below 2^%d at its value + 2^%d", narrowest, narrowest),
			func(j int) bool { return kinds[j].width == narrowest }, plus(pow2(narrowest))))
	} else {
		out = append(out, wcase{name: "a lane held below 2^w, w from 2 to 63, past its bound", skip: "no such lane"})
	}
	out = append(out, past("a bit at 2", func(j int) bool { return kinds[j].width == 1 },
		func(uint64) *big.Int { return big.NewInt(2) }))
	return out
}

// recordCases are d's and the record's: d + 1; a journal byte flipped with d kept, and another with d recomputed for
// the changed record, as a prover claiming that journal would give it; an input, an identity and a fam byte flipped,
// d recomputed; two bytes d does not cover, the setup claim's first flipped and the first past the journal set; the
// journal one byte longer, d recomputed; and a journal lane past its bound, 2^56.
func recordCases(ccs *cs.R1CS, list []op, data, rec []uint64, d *big.Int) []wcase {
	b := make([]byte, 0, 7*len(rec)) // the record's bytes, seven a lane
	for _, x := range rec {
		b = append(b, binary.LittleEndian.AppendUint64(nil, x)[:7]...)
	}
	n, most := int(binary.LittleEndian.Uint32(b[500:])), len(b)-journalAt
	edited := func(edit func(b []byte)) []uint64 {
		c := slices.Clone(b)
		edit(c)
		out := make([]uint64, len(rec))
		for i := range out {
			out[i] = binary.LittleEndian.Uint64(append(slices.Clone(c[7*i:7*i+7]), 0))
		}
		return out
	}
	with := func(edit func(b []byte), own bool) func() (witness.Witness, error) {
		return func() (witness.Witness, error) {
			r, dd := edited(edit), d
			if own {
				var err error
				if dd, err = dOf(r); err != nil {
					return nil, err
				}
			}
			return witnessFor(ccs, list, data, r, dd, nil)
		}
	}
	flip := func(at int) func(b []byte) { return func(b []byte) { b[at] ^= 1 } }
	cases := []wcase{
		{name: "d + 1", w: func() (witness.Witness, error) {
			return witnessFor(ccs, list, data, rec, new(big.Int).Add(d, big.NewInt(1)), nil)
		}},
		{name: "the journal's first byte flipped, d kept", w: with(flip(journalAt), false)},
		{name: fmt.Sprintf("the journal's last byte (byte %d) flipped, d recomputed for it", n-1),
			w: with(flip(journalAt+n-1), true)},
		{name: "the input's first byte flipped, d recomputed for it", w: with(flip(7*fixedLanes), true)},
		{name: "the program identity's first byte flipped, d recomputed for it", w: with(flip(64), true)},
		{name: "fam's first byte flipped, d recomputed for it", w: with(flip(0), true)},
		{name: "the setup claim's first byte (record byte 128) flipped, a byte d does not cover, d kept",
			w: with(flip(128), false)},
		{name: "the first byte past the journal set to 1, a byte d does not cover, d kept",
			w: with(func(b []byte) { b[journalAt+n] = 1 }, false)},
		{name: fmt.Sprintf("the journal one byte longer (%d bytes, the new byte 0), d recomputed for it", n+1),
			w: with(func(b []byte) { binary.LittleEndian.PutUint32(b[500:], uint32(n+1)) }, true)},
		{name: "the journal's first lane at its value + 2^56, past its bound", w: func() (witness.Witness, error) {
			return witnessFor(ccs, list, data, rec, d, func(c *Circuit) {
				c.Record[fixedLanes+inputLanes] = rec[fixedLanes+inputLanes] + 1<<56
			})
		}},
	}
	if n == 0 {
		cases[1].skip, cases[2].skip = "an empty journal", "an empty journal"
	}
	if n >= most {
		cases[7].skip, cases[8].skip = "a journal filling its lanes", "a journal filling its lanes"
	}
	return cases
}

// pick is the call of a hint a case changes: the call, among those of one class, whose inputs have the least
// fingerprint as the honest witness solves, the same in every run of the same circuit and witness; and the change.
type pick struct {
	name   string
	hint   solver.Hint
	of     func(in []*big.Int, outs int) bool // the class's calls; nil: all
	change func(in, out []*big.Int)

	mu      sync.Mutex
	least   atomic.Uint64
	first   []*big.Int // the chosen call's first inputs, fingerprint's
	inputs  int
	same    int // the calls with its inputs
	calls   atomic.Int64
	changed atomic.Int64
}

// fingerprint is FNV-1a of a call's input and output counts and its first eight inputs, 32 bytes each.
func fingerprint(in []*big.Int, outs int) uint64 {
	h := uint64(14695981039346656037)
	eat := func(b []byte) {
		for _, c := range b {
			h = (h ^ uint64(c)) * 1099511628211
		}
	}
	var b [32]byte
	binary.LittleEndian.PutUint32(b[:], uint32(len(in)))
	binary.LittleEndian.PutUint32(b[4:], uint32(outs))
	eat(b[:8])
	for _, x := range in[:min(len(in), 8)] {
		if x.Sign() >= 0 && x.BitLen() <= 256 {
			eat(x.FillBytes(b[:]))
		} else {
			eat([]byte(x.String()))
		}
	}
	return h
}

// matches is whether a call's inputs are the chosen call's.
func (p *pick) matches(in []*big.Int) bool {
	return len(in) == p.inputs && slices.EqualFunc(in[:len(p.first)], p.first, func(x, y *big.Int) bool {
		return x.Cmp(y) == 0
	})
}

// offer weighs a call of the class as the honest witness solves.
func (p *pick) offer(in []*big.Int, outs int) {
	p.calls.Add(1)
	f := fingerprint(in, outs)
	if f > p.least.Load() {
		return
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	switch least := p.least.Load(); {
	case f < least || p.first == nil:
		p.least.Store(f)
		p.first, p.inputs, p.same = nil, len(in), 1
		for _, x := range in[:min(len(in), 8)] {
			p.first = append(p.first, new(big.Int).Set(x))
		}
	case f == least && p.matches(in):
		p.same++
	}
}

// recording is the options that run each hint as base does, offering its calls to the picks of it.
func recording(base map[solver.HintID]solver.Hint, picks []*pick) (opts []solver.Option) {
	of := map[solver.HintID][]*pick{}
	for _, p := range picks {
		p.least.Store(1<<64 - 1)
		of[solver.GetHintID(p.hint)] = append(of[solver.GetHintID(p.hint)], p)
	}
	for id, ps := range of {
		f := base[id]
		opts = append(opts, solver.OverrideHint(id, func(m *big.Int, in, out []*big.Int) error {
			err := f(m, in, out)
			for _, p := range ps {
				if p.of == nil || p.of(in, len(out)) {
					p.offer(in, len(out))
				}
			}
			return err
		}))
	}
	return opts
}

// option is the hint as base runs it, the chosen call changed.
func (p *pick) option(base map[solver.HintID]solver.Hint) solver.Option {
	id := solver.GetHintID(p.hint)
	f := base[id]
	return solver.OverrideHint(id, func(m *big.Int, in, out []*big.Int) error {
		err := f(m, in, out)
		if (p.of == nil || p.of(in, len(out))) && fingerprint(in, len(out)) == p.least.Load() && p.matches(in) {
			p.change(in, out)
			p.changed.Add(1)
		}
		return err
	})
}

// hintPicks are the hint calls the cases change, a hint of each kind the circuit runs: the op list's DIV (by p, a
// reduction's or a zero check's quotient; by a power of 2, the high part of a value cut at a bit; by another
// constant), INV and HALVES; the range checker's limbs and its tables' counts; and d's SHA-256's: a record lane's
// bytes, a word's chunks, the halves of a sum of spreads (a spread is a value's bits at the even places), its tables'
// counts, the journal's length bits and the block the message ends in. Each moved by one, or, where the circuit holds
// a sum of outputs, moved with that sum kept. A reduction's remainder is no wire of the circuit's but a − q·p, q its
// quotient: it moves with q.
func hintPicks() []*pick {
	one := big.NewInt(1)
	add := func(x *big.Int, k *big.Int) { x.Add(x, k).Mod(x, r) }
	plusOne := func(_, out []*big.Int) { add(out[0], one) }
	pow2Of := func(x *big.Int) bool { return x.Sign() > 0 && x.BitLen()-1 == int(x.TrailingZeroBits()) }
	minusOne := new(big.Int).Sub(r, one)
	return []*pick{
		{name: "a DIV by p (a reduction's or a zero check's quotient) + 1", hint: divHint, change: plusOne,
			of: func(in []*big.Int, _ int) bool { return in[1].Cmp(p64) == 0 }},
		{name: "a DIV by a power of 2 (a value cut at a bit, its high part) + 1", hint: divHint, change: plusOne,
			of: func(in []*big.Int, _ int) bool { return pow2Of(in[1]) }},
		{name: "a DIV by another constant + 1", hint: divHint, change: plusOne,
			of: func(in []*big.Int, _ int) bool { return in[1].Cmp(p64) != 0 && !pow2Of(in[1]) }},
		{name: "an INV (an inverse mod p) + 1", hint: invHint, change: plusOne},
		{name: "a HALVES's halves moved, their sum kept: lo + 2^127, hi − 1", hint: halvesHint,
			change: func(_, out []*big.Int) { add(out[0], two127); add(out[1], minusOne) }},
		{name: "a range check's limbs moved, their sum kept: limb 0 + 2^b, limb 1 (or the top) − 1", hint: limbsHint,
			change: func(in, out []*big.Int) {
				add(out[0], pow2(int(in[0].Int64())))
				if len(out) > 1 {
					add(out[1], minusOne)
				}
			}},
		{name: "a range checker's table, its count of its first entry + 1", hint: countsHint, change: plusOne},
		{name: "d's SHA-256: a record lane's bytes moved, their sum kept: byte 0 + 256, byte 1 − 1", hint: bytesHint,
			of:     func(_ []*big.Int, outs int) bool { return outs == 6 },
			change: func(_, out []*big.Int) { add(out[0], big.NewInt(256)); add(out[1], minusOne) }},
		{name: "d's SHA-256: a word's chunks moved, their sum kept: chunk 0 + 2^width, chunk 1 − 1", hint: chunksHint,
			of: func(in []*big.Int, _ int) bool { // two chunk values or more
				return len(in) >= 4 && (in[1].Sign() != 0 || len(in) >= 5)
			},
			change: func(in, out []*big.Int) {
				add(out[0], pow2(int(in[3].Int64()-in[2].Int64())))
				add(out[1], minusOne)
			}},
		{name: "d's SHA-256: a sum of spreads, its halves swapped", hint: splitHint, change: func(in, out []*big.Int) {
			s := in[0].Uint64()
			n, o := compact(s>>1), compact(s)
			if in[1].Sign() != 0 {
				n, o = o, n
			}
			for i, x := range []uint64{n & 0xffff, n >> 16, spread(n & 0xffff), spread(n >> 16), spread(o & 0xffff)} {
				out[i].SetUint64(x)
			}
		}},
		{name: "d's SHA-256: a table, its count of its first row + 1", hint: countHint, change: plusOne},
		{name: "d's SHA-256: the journal's length bits, the first flipped", hint: prefixHint,
			change: func(_, out []*big.Int) { out[0].Sub(one, out[0]) }},
		{name: "d's SHA-256: the block the message ends in, moved by one", hint: lastHint,
			of: func(_ []*big.Int, outs int) bool { return outs > 1 },
			change: func(_, out []*big.Int) {
				first := new(big.Int).Set(out[0])
				for j := range len(out) - 1 {
					out[j].Set(out[j+1])
				}
				out[len(out)-1].Set(first)
			}},
	}
}

// lenientSplit is splitHint over a spread sum at or above 2^64, which it refuses, taken mod 2^64: a forging prover's,
// so that a constraint refuses what follows, not the hint.
func lenientSplit(m *big.Int, in, out []*big.Int) error {
	if in[0].IsUint64() {
		return splitHint(m, in, out)
	}
	low := new(big.Int).Mod(in[0], pow2(64))
	return splitHint(m, []*big.Int{low, in[1]}, out)
}

// secs is a duration in seconds, as the lines print it.
func secs(d time.Duration) string { return fmt.Sprintf("%7.2f s", d.Seconds()) }

// memoryLine is Go's memory from the system so far and, on Linux, the process's peak resident set.
func memoryLine() string {
	var m runtime.MemStats
	runtime.ReadMemStats(&m)
	s := fmt.Sprintf("Go's memory from the system %.2f GiB", float64(m.Sys)/(1<<30))
	if b, err := os.ReadFile("/proc/self/status"); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if v, ok := strings.CutPrefix(l, "VmHWM:"); ok {
				s += ", peak resident " + strings.TrimSpace(v)
			}
		}
	}
	return s
}
