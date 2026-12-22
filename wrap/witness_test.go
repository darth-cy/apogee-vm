package main

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"errors"
	"fmt"
	"maps"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark/backend/witness"
	"github.com/consensys/gnark/constraint"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
)

// The witness check: whether the wrap step's compiled circuit refuses a cheating prover's witness. The wrap step is
// the Groth16 circuit that checks the top proof: an op list (ops.go) compiled to constraints (circuit.go). A witness
// is a value for every wire of the circuit. The prover gives the data tape's lanes (the top proof's values), the
// record's lanes (the statement: fam, the digest of the program identities the verifier admits; the program's
// identity; the setup claim the opening proves; the input and the journal), d (the circuit's one public input, the
// SHA-256 digest of the statement, which the verifier contract recomputes) and every hint's outputs. A hint is a value
// the prover computes outside the constraints (a quotient, an inverse, a value's limbs or bytes): it may be anything,
// and only the constraints hold it. p is 2^64 − 59, the prime of the proof's field; r is BN254's scalar field's
// order, the field of the wires.
//
// The check loads the circuit from its file as prove loads it, and solves it with the witness prove makes from the
// op list, a batch's data tape and its record. Then each case changes that witness, or the outputs of one call of a
// hint, and the circuit must refuse it by a constraint that does not hold (gnark's UnsatisfiedConstraintError), not
// by any other error. The cases run with forging hints (forge, lenientCount, lenientSplit): each lookup table's
// counts taken over the queries in the table only, and a value past its bound put in the limb that leaves its table,
// so that no hint stops the solver with an error of its own and only a constraint can refuse.
//
// A lookup is how the circuit holds a value to a bound: the range checker (circuit.go) looks each value's limbs up
// in tables of the integers below 2^w, and d's SHA-256 (digest.go) looks its chunks up in tables of values and their
// spreads. Each table has one closing constraint, which sums the table's side against the queries' side; a query
// outside its table makes that sum fail. The check finds each table's closing constraint by adding one to one of the
// table's counts, and names it wherever a case is refused there. There are two kinds of case:
//
//   - A bound case changes a value to another that every constraint but a bound accepts: the same value mod p in
//     another form (an alias), or a hint's outputs moved with their sum kept. Only a lookup can refuse it, so it must
//     be refused at a closing constraint; refused anywhere else, it did not test its bound, and the check fails.
//     Aliases are taken where the list's ops carry the change as a value mod p to range checks alone: aliases.
//   - A tampering case changes a value to one of another meaning. Any constraint may refuse it; its line names the
//     constraint and whether it is a lookup's.
//
// Hint calls are sampled, not swept: each class (a DIV by p, an INV, a range check's limbs, ...) runs on up to K of
// its calls, spread over the circuit, each call one whose inputs no other call of its hint shares. A pass says the
// calls run were refused, not that every call would be.
//
// Beside the cases, the check holds the list to the spec's bounds (docs/spec/recursion.md §6.7: a data lane is held
// below 2^64, then below p; a record lane below 2^56): every data lane the list reads is held below 2^64, and one held
// at 2^64 is held below p too, unless only LIN reads it (the 64-bit limbs of a wider integer, as a quotient the tape
// gives in two lanes, which Fr's own arithmetic takes); every record lane is read and held below 2^56. It checks that
// no wire can move alone, every constraint it is in still holding, but the commitment's mask (singleWires). And it ties
// the files together: the circuit's SHA-256 to the one expected; the op list's to its expected SHA-256, or by compiling
// the list again with the wrap CLI that made the circuit; and the circuit's DIV, INV and HALVES calls to the list's
// DIV, INV and HALVES ops, one by one, the k-th DIV call's divisor the k-th DIV op's.
//
// The full-size check is skipped unless APOGEE_WRAP_FULL names the folder of w.circuit and, unless
// APOGEE_WRAP_FULL_LIST names another, of the op list it was compiled from with a batch's data tape and record (w.ops,
// w.data and w.record, as the Rust test a_final_proof_wraps writes them, crates/recursion/tests/wrap.rs). It then
// needs APOGEE_WRAP_FULL_CIRCUIT_SHA256, the circuit's expected SHA-256, and APOGEE_WRAP_FULL_RECOMPILE, the wrap CLI
// to compile the list again with, or APOGEE_WRAP_FULL_OPS_SHA256, the list's expected SHA-256. APOGEE_WRAP_FULL_K
// sets K (16 by default), and APOGEE_WRAP_FULL_ALLOW names, by comma, the spec rules a list may fail and the cases it
// may skip, for want of such a call or lane ("x.*" names every key of x.); no name allows a case that runs to be
// accepted, or a bound case to be refused but by a lookup, or a tie to break. Run it with -v and -timeout 0: a line a
// case, then "WITNESS CHECK: ...". The package's test files must be those of the commit whose wrap CLI compiled the
// circuit, as the witness is built by this package's code.
const (
	fullEnv          = "APOGEE_WRAP_FULL"
	fullListEnv      = "APOGEE_WRAP_FULL_LIST"
	fullCircuitEnv   = "APOGEE_WRAP_FULL_CIRCUIT_SHA256"
	fullOpsEnv       = "APOGEE_WRAP_FULL_OPS_SHA256"
	fullRecompileEnv = "APOGEE_WRAP_FULL_RECOMPILE"
	fullKEnv         = "APOGEE_WRAP_FULL_K"
	fullAllowEnv     = "APOGEE_WRAP_FULL_ALLOW"
)

// witnessFiles are the check's files, each as the CLI reads it: the compiled circuit (compile's output), the op list
// it was compiled from, and a batch's data tape and record (prove's inputs).
type witnessFiles struct{ circuit, ops, data, record string }

// The small lists lack some classes of the wrap step's list: what each skip means.
var smallAllow = map[string]string{
	"lane.bit-2": "the fixtures hold no lane to a bit",
}

// A harness test: the check on a small list of the wrap step's make (smallWrap, 20 journal lanes, the fixtures'
// pins kept), compiled here, its files written and read back as the full-size check reads the wrap step's. It tests
// the check's machinery, not the wrap step's circuit: the fixtures' pins refuse most tampering before any check of
// the wrap step's own would, and the record is held to a copy of it on the data tape. Its bound cases are real ones
// all the same: the sentinel lanes' aliases reach only their range checks.
func TestWitness(t *testing.T) {
	list, data, rec := smallWrap(t, 20, true, false)
	f := writeWitnessFiles(t, list, data, rec)
	if err := save(f.circuit, compiled(t, list, len(rec), true)); err != nil {
		t.Fatal(err)
	}
	checkWitness(t, f, checkOptions{k: 4, allow: with(smallAllow, map[string]string{
		"div.other+1": "the fixtures divide by p and by powers of 2 only",
	})}).fail(t)
}

// A harness test of the full-size check's path: the check on a small list of the wrap step's make over the wrap
// step's whole record (smallWrap, 2340 journal lanes, with the record fixture's checks of the record, Ops::record's),
// compiled as the wrap step's was, by the wrap CLI, built here from this package with go build; the files tied as the
// full-size check ties them, the list compiled again by the same CLI. The CLI names this package's hints otherwise
// than a test binary does (see circuitHints).
func TestWitnessCLI(t *testing.T) {
	gobin, err := exec.LookPath("go")
	if err != nil {
		t.Skip("no go command to build the wrap CLI with")
	}
	list, data, rec := smallWrap(t, journalLanes, true, true)
	f := writeWitnessFiles(t, list, data, rec)
	bin := filepath.Join(filepath.Dir(f.circuit), "wrap")
	start := time.Now()
	if out, err := exec.Command(gobin, "build", "-buildvcs=false", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("go build: %v\n%s", err, out)
	}
	built := time.Since(start)
	start = time.Now()
	h, err := cliCompile(bin, f.ops, f.circuit)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("the CLI built in %s, its compile run in %s", secs(built), secs(time.Since(start)))
	ops, err := fileHash(f.ops)
	if err != nil {
		t.Fatal(err)
	}
	checkWitness(t, f, checkOptions{circuitSHA: h, opsSHA: ops, recompile: bin, k: 2, allow: smallAllow}).fail(t)
}

// The check's own test, at a small size: the small list without the fixtures' pins, so that no pin refuses a case
// before the check it tests, passes the spec's bounds and its bound cases, and each mutant fails it with the problem
// named: the list without its below-p checks (the spec's below-p rule, and the alias 5 + p of the sentinel lane y0,
// below 2^64, accepted); without its lanes' range checks (the spec's range rules); without its remainders' range
// checks (the sentinel's remainder r1 + p accepted). And the ties: the check handed a list other than the circuit's
// (the list's SHA-256), and a list of more DIV ops than the circuit's (the DIV calls).
func TestWitnessMutants(t *testing.T) {
	list, data, rec := smallWrap(t, 20, false, false)
	gap := new(big.Int).Sub(pow2(64), p64)
	isConst := func(o op, k *big.Int) bool { return o.code == opConst && o.k.Cmp(k) == 0 }
	bounds := []string{"bound."}
	for _, m := range []struct {
		name string
		drop func(o op, def func(uint32) op) bool
		want []string
	}{
		{"none dropped", nil, nil},
		{"the below-p checks dropped", func(o op, def func(uint32) op) bool {
			s := def(o.a[0])
			return o.a[1] == 64 && s.code == opAdd && (isConst(def(s.a[0]), gap) || isConst(def(s.a[1]), gap))
		}, []string{"spec.lane-below-p", "bound.lane-below-59"}},
		{"the lanes' range checks dropped", func(o op, def func(uint32) op) bool {
			c := def(o.a[0]).code
			return c == opInput || c == opRecord
		}, []string{"spec.lane-range", "spec.record-range"}},
		{"the remainders' range checks dropped", func(o op, def func(uint32) op) bool {
			rem := def(o.a[0])
			if rem.code != opSub {
				return false
			}
			qp := def(rem.a[1])
			if qp.code != opMul || !isConst(def(qp.a[1]), p64) {
				return false
			}
			q := def(qp.a[0])
			return q.code == opDiv && q.a[0] == rem.a[0]
		}, []string{"bound.remainder"}},
	} {
		t.Run(m.name, func(t *testing.T) {
			mut, n := withoutRanges(list, m.drop)
			t.Logf("%d RANGE ops dropped of %d ops", n, len(list))
			f := writeWitnessFiles(t, mut, data, rec)
			if err := save(f.circuit, compiled(t, mut, len(rec), true)); err != nil {
				t.Fatal(err)
			}
			res := checkWitness(t, f, checkOptions{k: 2, only: bounds})
			if m.want == nil {
				res.fail(t)
			}
			for i, key := range m.want {
				if !res.has(key) {
					t.Errorf("%s: the check found no %s problem", m.name, key)
				}
				if strings.HasPrefix(key, "bound.") && !res.hasText(key, "ACCEPTED") {
					t.Errorf("%s: the check did not run the %s case to its acceptance", m.name, m.want[i])
				}
			}
		})
	}

	// The ties: the circuit of list, the check handed another.
	ccs := compiled(t, list, len(rec), true)
	ranged := append(slices.Clone(list), op{code: opRange, a: [3]uint32{wiresOf(list) - 1, 254}})
	l := lister{list: slices.Clone(list), wires: wiresOf(list)}
	last := l.wires - 1
	l.op(opDiv, last, l.konst(p64))
	for _, m := range []struct {
		name  string
		other []op
		want  string
	}{
		{"a RANGE more", ranged, "tie.ops-sha256"},
		{"a DIV more", l.list, "tie.hints"},
	} {
		t.Run(m.name, func(t *testing.T) {
			f := writeWitnessFiles(t, m.other, data, rec)
			if err := save(f.circuit, ccs); err != nil {
				t.Fatal(err)
			}
			theirs := writeWitnessFiles(t, list, data, rec)
			h, err := fileHash(theirs.ops)
			if err != nil {
				t.Fatal(err)
			}
			if res := checkWitness(t, f, checkOptions{opsSHA: h, only: []string{}}); !res.has(m.want) {
				t.Errorf("%s: the check found no %s problem", m.name, m.want)
			}
		})
	}
}

// with is a's entries and b's.
func with(a, b map[string]string) map[string]string {
	out := maps.Clone(a)
	maps.Copy(out, b)
	return out
}

// withoutRanges is list without the RANGE ops drop picks, given the op that defines each wire; drop nil picks none.
func withoutRanges(list []op, drop func(o op, def func(uint32) op) bool) ([]op, int) {
	if drop == nil {
		return list, 0
	}
	var defs []int
	for i, o := range list {
		for range nWires[o.code] {
			defs = append(defs, i)
		}
	}
	def := func(w uint32) op { return list[defs[w]] }
	var out []op
	for _, o := range list {
		if o.code == opRange && drop(o, def) {
			continue
		}
		out = append(out, o)
	}
	return out, len(list) - len(out)
}

// The witness check on the wrap step's circuit, from the folders APOGEE_WRAP_FULL and APOGEE_WRAP_FULL_LIST name, tied
// by the SHA-256s and the CLI the other variables name.
func TestWitnessFull(t *testing.T) {
	dir := os.Getenv(fullEnv)
	if dir == "" {
		t.Skipf("%s names no folder of w.circuit, w.ops, w.data and w.record", fullEnv)
	}
	o := checkOptions{circuitSHA: os.Getenv(fullCircuitEnv), opsSHA: os.Getenv(fullOpsEnv),
		recompile: os.Getenv(fullRecompileEnv), allow: map[string]string{}}
	if o.circuitSHA == "" {
		t.Fatalf("%s must give the circuit's expected SHA-256", fullCircuitEnv)
	}
	if o.opsSHA == "" && o.recompile == "" {
		t.Fatalf("%s (a wrap CLI to compile the list again with) or %s (the list's expected SHA-256) must tie the "+
			"list to the circuit", fullRecompileEnv, fullOpsEnv)
	}
	if k := os.Getenv(fullKEnv); k != "" {
		var err error
		if o.k, err = strconv.Atoi(k); err != nil || o.k < 1 {
			t.Fatalf("%s: %q is no count of calls", fullKEnv, k)
		}
	}
	for _, key := range strings.Split(os.Getenv(fullAllowEnv), ",") {
		if key = strings.TrimSpace(key); key != "" {
			o.allow[key] = "named in " + fullAllowEnv
		}
	}
	lists := cmp.Or(os.Getenv(fullListEnv), dir)
	checkWitness(t, witnessFiles{filepath.Join(dir, "w.circuit"), filepath.Join(lists, "w.ops"),
		filepath.Join(lists, "w.data"), filepath.Join(lists, "w.record")}, o).fail(t)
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

// cliCompile runs the wrap CLI's compile of ops to circuit, the circuit's SHA-256 it prints last, after gnark's log.
func cliCompile(cli, ops, circuit string) (string, error) {
	var out, msg bytes.Buffer
	cmd := exec.Command(cli, "compile", ops, circuit)
	cmd.Stdout, cmd.Stderr = &out, &msg
	if err := cmd.Run(); err != nil {
		return "", fmt.Errorf("%s compile: %v\n%s%s", cli, err, out.String(), msg.String())
	}
	lines := strings.Fields(out.String())
	if len(lines) == 0 || !strings.HasPrefix(lines[len(lines)-1], "0x") || len(lines[len(lines)-1]) != 66 {
		return "", fmt.Errorf("%s compile printed no SHA-256 last:\n%s", cli, out.String())
	}
	return lines[len(lines)-1], nil
}

// smallWrap is an op list of the wrap step's make at a small size, its data tape and its record: the lists of the
// arithmetic and GKR fixtures (the Rust builder's, in testdata), one after the other (join), with their pins if pins
// (fixture's checks: a CONST and an EQUAL a wire, holding it to the value it takes); with recordChecks, the record
// fixture's list, Ops::record's checks of the wrap step's 2,456 record lanes, without its pins; then each record lane
// read, held below 2^56 and held equal to a data lane held below p, standing in for the wrap step's statement check,
// which binds the record to the proof it checks; and two sentinel lanes, each held below 2^64 and below p, whose
// aliases only their range checks can refuse: y0 = 5 and y1 = 2^63 + 12345, their product reduced to r1, r1·y1
// reduced and held below p and equal to its value. y0 + p is below 2^64, so only y0's below-p check refuses it; r1's
// quotient one less makes r1 + p, at or above 2^64, which only r1's range check refuses. Last, a sponge state saved
// as its base-p digits and restored, as the wrap step saves and restores its sponges, which the digits case changes
// (divCases). Its data tape is the fixtures' honest ones, the record's lanes and the sentinel lanes; its record
// random, with the vault's 308-byte input and a 100-byte journal.
func smallWrap(t *testing.T, journal int, pins, recordChecks bool) (list []op, data, rec []uint64) {
	var parts [][]op
	for _, name := range []string{"arith", "gkr"} {
		l, wits, checks := fixture(t, name)
		if len(wits[0][0]) != inputs(l) {
			t.Fatalf("%s: %d data lanes, the list reads %d", name, len(wits[0][0]), inputs(l))
		}
		if pins {
			l = append(l, checks...)
		}
		parts = append(parts, l)
		data = append(data, wits[0][0]...)
	}
	if recordChecks {
		l, _, _ := fixture(t, "record")
		parts = append(parts, l)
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
	data = append(data, rec...)

	ys := []uint64{5, 1<<63 + 12345}
	var y [2]uint32
	for i := range y {
		y[i] = l.op(opInput, uint32(len(data)))
		data = append(data, ys[i])
		l.op(opRange, y[i], 64)
		l.op(opRange, l.op(opAdd, y[i], gap), 64)
	}
	p := l.konst(p64)
	reduce := func(a uint32) uint32 { // a below 2^128
		q := l.op(opDiv, a, p)
		l.op(opRange, q, 65)
		rem := l.op(opSub, a, l.op(opMul, q, p))
		l.op(opRange, rem, 64)
		return rem
	}
	r2 := reduce(l.op(opMul, reduce(l.op(opMul, y[0], y[1])), y[1]))
	l.op(opRange, l.op(opAdd, r2, gap), 64)
	v := new(big.Int).SetUint64(ys[0])
	for range 2 {
		v.Mul(v, new(big.Int).SetUint64(ys[1])).Mod(v, p64)
	}
	l.op(opEqual, r2, l.konst(v))

	// A sponge state saved and restored, as Ops::save and Ops::restore make them: x, the first output of a PERM of r2
	// (held equal to its value, so that no lane moves it unrefused), as its four base-p digits, each held below 2^64
	// and below p; read back as Σ d_k·p^k and permuted again, the result's halves a challenge's.
	zero := l.konst(new(big.Int))
	s := l.op(opPerm, r2, zero, zero)
	var d [4]uint32
	x := s
	for i := range 3 {
		next := l.op(opDiv, x, p)
		d[i] = l.op(opSub, x, l.op(opMul, next, p))
		l.op(opRange, d[i], 64)
		l.op(opRange, l.op(opAdd, d[i], gap), 64)
		x = next
	}
	d[3] = x
	l.op(opRange, d[3], 64)
	l.op(opRange, l.op(opAdd, d[3], gap), 64)
	acc, pk := d[0], new(big.Int).Set(p64)
	for _, di := range d[1:] {
		acc = l.op(opAdd, acc, l.op(opMul, di, l.konst(new(big.Int).Set(pk))))
		pk.Mul(pk, p64)
	}
	l.op(opHalves, l.op(opPerm, acc, s+1, s+2))
	return l.list, data, rec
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

// witnessFor is the witness prove makes (main.go's assignment) of the list's circuit ccs: d, the data tape's first
// lanes and the record, the record's lanes the last of ccs's secret inputs and the list's data lanes the rest, as
// newCircuit made them. edit, if any, then changes the assignment, as a prover may give any value of the field for
// any lane.
func witnessFor(ccs *cs.R1CS, list []op, data, rec []uint64, d *big.Int, edit func(*Circuit)) (witness.Witness, error) {
	c, err := assignment(ccs.GetNbSecretVariables(), data, rec, d)
	if err != nil {
		return nil, err
	}
	if len(c.Data) != inputs(list) {
		return nil, fmt.Errorf("%d data lanes, the list's %d", len(c.Data), inputs(list))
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

// checkOptions are what a run of the check expects and runs.
type checkOptions struct {
	circuitSHA, opsSHA string            // the files' expected SHA-256, 0x-hex; "" for no expectation
	recompile          string            // a wrap CLI to compile the list with again, its circuit's hash compared
	k                  int               // the calls each class of hint call runs on; 16 for 0
	allow              map[string]string // the spec rules a list may fail, the cases it may skip; why; "x.*": all x.
	only               []string          // the key prefixes of the cases to run; nil for every case
}

// problem is a way the check fails: the key of its rule or case, and what was found.
type problem struct{ key, text string }

// checkResult is a run's problems, and those its options allow.
type checkResult struct {
	t                 *testing.T
	allow             map[string]string
	problems, allowed []problem
}

// bad records a problem a list may have and the options may allow: a spec rule's, or a case's skip.
func (r *checkResult) bad(key, format string, args ...any) {
	p := problem{key, fmt.Sprintf(format, args...)}
	why, ok := r.allow[key]
	for k, w := range r.allow {
		if prefix, wild := strings.CutSuffix(k, "*"); wild && strings.HasPrefix(key, prefix) && !ok {
			why, ok = w, true
		}
	}
	if ok {
		r.allowed = append(r.allowed, p)
		r.t.Logf("allowed   [%s] %s (%s)", key, p.text, why)
		return
	}
	r.hard(key, "%s", p.text)
}

// hard records a problem no option allows: a tie broken, a wire that moves alone, a case run and not refused as its
// kind must be.
func (r *checkResult) hard(key, format string, args ...any) {
	p := problem{key, fmt.Sprintf(format, args...)}
	r.problems = append(r.problems, p)
	r.t.Logf("PROBLEM   [%s] %s", key, p.text)
}

// has is whether the run found a problem of key, not allowed.
func (r *checkResult) has(key string) bool {
	return slices.ContainsFunc(r.problems, func(p problem) bool { return p.key == key })
}

// hasText is whether the run found a problem of key, not allowed, that says text.
func (r *checkResult) hasText(key, text string) bool {
	return slices.ContainsFunc(r.problems, func(p problem) bool {
		return p.key == key && strings.Contains(p.text, text)
	})
}

// fail fails t with each problem.
func (r *checkResult) fail(t *testing.T) {
	t.Helper()
	for _, p := range r.problems {
		t.Errorf("[%s] %s", p.key, p.text)
	}
}

// sameSHA is whether two SHA-256s in hex are one, 0x or not, of either case.
func sameSHA(a, b string) bool {
	norm := func(s string) string { return strings.TrimPrefix(strings.ToLower(strings.TrimSpace(s)), "0x") }
	return norm(a) == norm(b)
}

// wcase is a witness the circuit must refuse: the honest one with a lane, d or a record byte changed, or with the
// outputs of one call of a hint changed.
type wcase struct {
	key, name string
	bound     bool                            // a bound case: a lookup's closing constraint must refuse it
	table     string                          // a table's count moved: the table, its closing constraint found
	harmless  func(halves []*big.Int) string  // set: it may be accepted where it returns "", given HALVES's inputs
	w         func() (witness.Witness, error) // nil: the honest witness
	target    *target                         // the hint call it changes, if any
	skip      string                          // why it cannot run on this circuit, if it cannot
}

// target is the call of a hint a case changes, by its inputs, and the change.
type target struct {
	hint      solver.Hint
	in        []*big.Int // its first inputs, up to callInputs
	nIn, nOut int
	change    func(in, out []*big.Int)
	hits      atomic.Int64
}

func (g *target) matches(in []*big.Int, nOut int) bool {
	if len(in) != g.nIn || nOut != g.nOut {
		return false
	}
	for j, x := range g.in {
		if in[j].Cmp(x) != 0 {
			return false
		}
	}
	return true
}

// option is the hint as base runs it, the chosen call changed.
func (g *target) option(base map[solver.HintID]solver.Hint) solver.Option {
	id := solver.GetHintID(g.hint)
	f := base[id]
	return solver.OverrideHint(id, func(m *big.Int, in, out []*big.Int) error {
		err := f(m, in, out)
		if g.matches(in, len(out)) {
			g.change(in, out)
			g.hits.Add(1)
		}
		return err
	})
}

// hcall is a call of a hint in the circuit, as the honest witness solves: its instruction's place among the
// circuit's, its input and output counts, and its first inputs' values.
type hcall struct {
	at        int32
	nIn, nOut int32
	in        []fr.Element
}

// callInputs is how many of a call's inputs identify it: a chunks call's are nine.
const callInputs = 9

func (c hcall) big(j int) *big.Int { return c.in[j].BigInt(new(big.Int)) }

// target is a case's target: this call of h, changed by change.
func (c hcall) target(h solver.Hint, change func(in, out []*big.Int)) *target {
	g := &target{hint: h, nIn: int(c.nIn), nOut: int(c.nOut), change: change}
	for j := range c.in {
		g.in = append(g.in, c.big(j))
	}
	return g
}

// callKey is FNV-1a of a call's hint, its counts and its first inputs.
func callKey(id solver.HintID, c hcall) uint64 {
	h := uint64(14695981039346656037)
	eat := func(v uint64) {
		for range 8 {
			h = (h ^ v&0xff) * 1099511628211
			v >>= 8
		}
	}
	eat(uint64(id))
	eat(uint64(c.nIn))
	eat(uint64(c.nOut))
	for _, e := range c.in {
		for _, limb := range e {
			eat(limb)
		}
	}
	return h
}

// hintCalls is each hint's calls in the circuit's order, their inputs' values at the solved wire values W; byFile
// names each hint the circuit's file names otherwise by this binary's ID.
func hintCalls(ccs *cs.R1CS, W fr.Vector, byFile map[solver.HintID]solver.HintID) map[solver.HintID][]hcall {
	out := map[solver.HintID][]hcall{}
	var hm constraint.HintMapping
	for i, pi := range ccs.Instructions {
		bp, ok := ccs.Blueprints[pi.BlueprintID].(constraint.BlueprintHint)
		if !ok {
			continue
		}
		bp.DecompressHint(&hm, pi.Unpack(&ccs.System))
		id := hm.HintID
		if mine, ok := byFile[id]; ok {
			id = mine
		}
		c := hcall{at: int32(i), nIn: int32(len(hm.Inputs)), nOut: int32(hm.OutputRange.End - hm.OutputRange.Start)}
		for _, le := range hm.Inputs[:min(len(hm.Inputs), callInputs)] {
			var s fr.Element
			for _, t := range le {
				if t.IsConstant() {
					s.Add(&s, &ccs.Coefficients[t.CID])
					continue
				}
				var x fr.Element
				x.Mul(&ccs.Coefficients[t.CID], &W[t.VID])
				s.Add(&s, &x)
			}
			c.in = append(c.in, s)
		}
		out[id] = append(out[id], c)
	}
	return out
}

// singleWires is the wires that can move alone at the solution sol, every constraint they are in still holding, but
// wire 0 (the constant 1) and each commitment's mask (the random wire gnark's Commit adds to the committed ones to
// hide them, free by design); and how many constraints it read. A wire v of coefficients α, β and γ in a constraint's
// L, R and O, which evaluate to a, b and c = ab, moved by one, leaves (a + α)(b + β) − (c + γ) = αb + βa + αβ − γ:
// v is held where that is not zero. One pass over the constraints: pinned's check, in linear time.
func singleWires(ccs *cs.R1CS, sol *cs.R1CSSolution) (free []int, constraints int) {
	held := make([]bool, len(sol.W))
	type side struct {
		v    uint32
		s    uint8
		coef uint32
	}
	var r1c constraint.R1C
	var ts []side
	for _, pi := range ccs.Instructions {
		bp, ok := ccs.Blueprints[pi.BlueprintID].(constraint.BlueprintR1C)
		if !ok {
			continue
		}
		bp.DecompressR1C(&r1c, pi.Unpack(&ccs.System))
		constraints++
		a, b := &sol.A[pi.ConstraintOffset], &sol.B[pi.ConstraintOffset]
		ts = ts[:0]
		for s, le := range [3]constraint.LinearExpression{r1c.L, r1c.R, r1c.O} {
			for _, t := range le {
				if !t.IsConstant() {
					ts = append(ts, side{t.VID, uint8(s), t.CID})
				}
			}
		}
		slices.SortFunc(ts, func(x, y side) int { return cmp.Compare(x.v, y.v) })
		for i := 0; i < len(ts); {
			var co [3]fr.Element
			j := i
			for ; j < len(ts) && ts[j].v == ts[i].v; j++ {
				co[ts[j].s].Add(&co[ts[j].s], &ccs.Coefficients[ts[j].coef])
			}
			var d, x fr.Element
			d.Mul(&co[0], b)
			x.Mul(&co[1], a)
			d.Add(&d, &x)
			x.Mul(&co[0], &co[1])
			d.Add(&d, &x).Sub(&d, &co[2])
			if !d.IsZero() {
				held[ts[i].v] = true
			}
			i = j
		}
	}
	mask := map[int]bool{0: true}
	for _, c := range ccs.CommitmentInfo.(constraint.Groth16Commitments) {
		mask[slices.Max(c.PrivateCommitted)] = true // Commit makes it last, before the commitment's wire
	}
	for v := range held {
		if !held[v] && !mask[v] {
			free = append(free, v)
		}
	}
	return free, constraints
}

// laneKind is how the list holds and reads a data lane: the narrowest RANGE it holds the lane to (RANGE holds a value
// below 2^k), 255 for none; whether it holds it below p too, the lane plus 2^64 − p held below 2^64 by a RANGE on that
// sum (Ops::canonical); and the ops that read it besides those checks, a bit an op code, bit mulByConst a MUL by a
// constant. The list's ops (ops.go) are arithmetic (ADD, SUB, MUL, LIN a linear combination), hints the ops after
// them hold (DIV a quotient by a constant, INV an inverse mod p, HALVES a value's two 127-bit halves), PERM the
// Poseidon2 permutation, and checks (RANGE, EQUAL).
type laneKind struct {
	width   int
	belowP  bool
	readers uint16
}

const mulByConst byte = 13

// opNames are the op codes' names, and mulByConst's.
var opNames = map[byte]string{opConst: "CONST", opInput: "INPUT", opRecord: "RECORD", opAdd: "ADD", opSub: "SUB",
	opMul: "MUL", opDiv: "DIV", opInv: "INV", opRange: "RANGE", opEqual: "EQUAL", opPerm: "PERM", opHalves: "HALVES",
	opLin: "LIN", mulByConst: "MUL by a constant"}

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
	var read []string
	for code := range byte(16) {
		if name, ok := opNames[code]; ok && k.readers>>code&1 == 1 {
			read = append(read, name)
		}
	}
	if len(read) == 0 {
		return s + ", read by no other op"
	}
	return s + ", read by " + strings.Join(read, ", ")
}

// listFacts are what the check reads off the list: its constants, the lanes' kinds and the record lanes' bounds, its
// DIV ops, the reductions' shape, and the scratch of aliases.
type listFacts struct {
	list           []op
	isConst, isP   []bool              // the wires CONST defines, and those of them that are p
	konst          map[uint32]*big.Int // CONST's values
	divs           []int               // the DIV ops, in order
	divOut         []uint32            // their quotients' wires
	divIn          map[uint32]uint32   // a DIV by p's quotient → its dividend
	mulP           map[uint32]uint32   // a quotient's product by p → the quotient
	invs, halves   int
	records        int        // RECORD ops
	kinds          []laneKind // each data lane's below inputs(list)
	laneRead       []bool     // whether an INPUT reads it
	recRead        []bool     // each record lane's: whether a RECORD reads it
	recWidth       []int      // and the narrowest RANGE on one, 255 for none
	chgM, chgQ     []uint64   // aliases' scratch, a word a wire
	digitHeads     []int      // the DIVs by p that start a sponge state's base-p digits, by place among the DIVs
	divisorsByCall []*big.Int // each DIV op's divisor
}

// newListFacts reads the list over a record of so many lanes.
func newListFacts(list []op, records int) *listFacts {
	n, lanes := wiresOf(list), inputs(list)
	lf := &listFacts{list: list, isConst: make([]bool, n), isP: make([]bool, n), konst: map[uint32]*big.Int{},
		divIn: map[uint32]uint32{}, mulP: map[uint32]uint32{}, kinds: make([]laneKind, lanes),
		laneRead: make([]bool, lanes), recRead: make([]bool, records), recWidth: make([]int, records)}
	for j := range lf.kinds {
		lf.kinds[j].width = 255
	}
	for j := range lf.recWidth {
		lf.recWidth[j] = 255
	}
	lane := make([]int32, n) // the data lane a wire is, or −1
	for i := range lane {
		lane[i] = -1
	}
	recOf, canonOf, gaps := map[uint32]int{}, map[uint32]int32{}, map[uint32]bool{}
	gap := new(big.Int).Sub(pow2(64), p64)
	read := func(x uint32, code byte) {
		if l := lane[x]; l >= 0 {
			lf.kinds[l].readers |= 1 << code
		}
	}
	var w uint32
	for i, o := range list {
		switch o.code {
		case opConst:
			lf.isConst[w], lf.isP[w], lf.konst[w] = true, o.k.Cmp(p64) == 0, o.k
			if o.k.Cmp(gap) == 0 {
				gaps[w] = true
			}
		case opInput:
			lane[w] = int32(o.a[0])
			lf.laneRead[o.a[0]] = true
		case opRecord:
			lf.records++
			if j := int(o.a[0]); j < records {
				recOf[w], lf.recRead[j] = j, true
			}
		case opRange:
			x, k := o.a[0], int(o.a[1])
			if l := lane[x]; l >= 0 {
				lf.kinds[l].width = min(lf.kinds[l].width, k)
			}
			if l, ok := canonOf[x]; ok && k <= 64 {
				lf.kinds[l].belowP = true
			}
			if j, ok := recOf[x]; ok {
				lf.recWidth[j] = min(lf.recWidth[j], k)
			}
		case opAdd:
			for j, x := range o.a[:2] {
				if l := lane[x]; l >= 0 && gaps[o.a[1-j]] {
					canonOf[w] = l
				} else {
					read(x, opAdd)
				}
			}
		case opMul:
			for j, x := range o.a[:2] {
				if lf.isConst[o.a[1-j]] {
					read(x, mulByConst)
				} else {
					read(x, opMul)
				}
				if _, ok := lf.divIn[x]; ok && lf.isP[o.a[1-j]] {
					lf.mulP[w] = x
				}
			}
		case opDiv:
			lf.divs, lf.divOut = append(lf.divs, i), append(lf.divOut, w)
			lf.divisorsByCall = append(lf.divisorsByCall, lf.konst[o.a[1]])
			read(o.a[0], opDiv)
			if lf.isP[o.a[1]] {
				lf.divIn[w] = o.a[0]
			}
		case opLin:
			for _, t := range o.terms {
				read(t.w, opLin)
			}
		default: // SUB, INV, EQUAL, PERM, HALVES
			lf.invs += b2i(o.code == opInv)
			lf.halves += b2i(o.code == opHalves)
			for _, x := range o.a[:nOperands[o.code]] {
				read(x, o.code)
			}
		}
		w += nWires[o.code]
	}
	// A sponge state's digits (Ops::digits): a DIV by p of a value no DIV by p made, whose quotient a DIV by p divides.
	dividend := map[uint32]bool{}
	for _, x := range lf.divIn {
		dividend[x] = true
	}
	for k, i := range lf.divs {
		_, quotient := lf.divIn[list[i].a[0]]
		if lf.isP[list[i].a[1]] && dividend[lf.divOut[k]] && !quotient {
			lf.digitHeads = append(lf.digitHeads, k)
		}
	}
	lf.chgM, lf.chgQ = make([]uint64, n), make([]uint64, n)
	return lf
}

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

// isQP is whether y is x's quotient by p times p: x = q·p + (x − y) a reduction (Ops::red), or x = y a zero's hold.
func (lf *listFacts) isQP(y, x uint32) bool {
	q, ok := lf.mulP[y]
	if !ok {
		return false
	}
	d, ok := lf.divIn[q]
	return ok && d == x
}

// aliases follows each seed's alias through the list, a bit a seed: a DIV by p's quotient one less, at its place
// among the DIV ops (its remainder then p more), or a data lane p more. Both are the same value mod p in another
// form. A changed value is one that moved by a multiple of p, or a quotient that moved by some integer. ADD, SUB,
// MUL by a constant and LIN carry a multiple of p on; a DIV by p, its quotient moving, makes the next reduction's
// remainder the same; INV reads its value mod p; a range check is a lookup. A seed's alias that reaches a PERM, a
// HALVES, an EQUAL (but a zero's hold whose sides both move), a DIV by another constant, a product of two moved
// values (whose bound a SUB after it may not cover), or reads a moved quotient elsewhere than in its product by p, is
// not one only a lookup refuses. The result is the bits of the seeds whose alias is, and for each other seed, the op
// of the list its alias first reaches that is not a range check's.
func (lf *listFacts) aliases(divs map[int]uint64, lanes map[uint32]uint64) (ok uint64, at [64]int) {
	m, q := lf.chgM, lf.chgQ
	clear(m)
	clear(q)
	var all, bad, seen uint64
	for _, b := range divs {
		all |= b
	}
	for _, b := range lanes {
		all |= b
	}
	var w uint32
	divAt := 0
	for i, o := range lf.list {
		if nb := bad &^ seen; nb != 0 { // the op before i made them bad
			for seen |= nb; nb != 0; nb &= nb - 1 {
				at[bits.TrailingZeros64(nb)] = i - 1
			}
		}
		a := o.a
		switch o.code {
		case opInput:
			m[w] = lanes[a[0]]
		case opAdd:
			m[w] = m[a[0]] | m[a[1]]
			bad |= q[a[0]] | q[a[1]]
		case opSub:
			if lf.isQP(a[1], a[0]) { // a reduction's remainder
				m[w] = m[a[1]] &^ m[a[0]]
				bad |= q[a[0]]
			} else {
				m[w] = m[a[0]] | m[a[1]]
				bad |= q[a[0]] | q[a[1]]
			}
		case opMul:
			x, y := a[0], a[1]
			if lf.isConst[x] {
				x, y = y, x
			}
			switch {
			case lf.isP[y]:
				m[w] = m[x] | q[x]
			case lf.isConst[y]:
				m[w] = m[x]
				bad |= q[x]
			default:
				m[w] = m[x] | m[y]
				bad |= q[x] | q[y] | m[x]&m[y]
			}
		case opDiv:
			if lf.isP[a[1]] {
				q[w] = m[a[0]] | divs[divAt]
				bad |= q[a[0]]
			} else {
				bad |= m[a[0]] | q[a[0]]
			}
			divAt++
		case opInv:
			bad |= q[a[0]]
		case opEqual:
			x, y := a[0], a[1]
			if lf.isQP(y, x) || lf.isQP(x, y) {
				bad |= m[x] ^ m[y] | q[x] | q[y]
			} else {
				bad |= m[x] | m[y] | q[x] | q[y]
			}
		case opPerm:
			bad |= m[a[0]] | m[a[1]] | m[a[2]] | q[a[0]] | q[a[1]] | q[a[2]]
		case opHalves:
			bad |= m[a[0]] | q[a[0]]
		case opLin:
			var mm, qq uint64
			for _, t := range o.terms {
				mm, qq = mm|m[t.w], qq|q[t.w]
			}
			m[w] = mm
			bad |= qq
		}
		w += nWires[o.code]
	}
	for nb := bad &^ seen; nb != 0; nb &= nb - 1 {
		at[bits.TrailingZeros64(nb)] = len(lf.list) - 1
	}
	return all &^ bad, at
}

// spec holds the list to the spec's bounds on the data tape's and the record's lanes.
func (lf *listFacts) spec(t *testing.T, res *checkResult) {
	first := func(xs []int) []int { return xs[:min(len(xs), 8)] }
	var unread, wide, open []int
	for j, k := range lf.kinds {
		switch {
		case !lf.laneRead[j]:
			unread = append(unread, j)
		case k.width > 64:
			wide = append(wide, j)
		case k.width == 64 && !k.belowP && k.readers&^(1<<opLin) != 0:
			open = append(open, j)
		}
	}
	var recUnread, recWide []int
	for j := range lf.recRead {
		switch {
		case !lf.recRead[j]:
			recUnread = append(recUnread, j)
		case lf.recWidth[j] > 56:
			recWide = append(recWide, j)
		}
	}
	for _, r := range []struct {
		key, what string
		lanes     []int
	}{
		{"spec.lane-read", "data lanes below the last the list reads are never read", unread},
		{"spec.lane-range", "data lanes the list reads are held below no 2^k for k ≤ 64", wide},
		{"spec.lane-below-p", "data lanes held below 2^64 are not held below p, and an op but LIN reads them", open},
		{"spec.record-read", fmt.Sprintf("of the record's %d lanes are never read", len(lf.recRead)), recUnread},
		{"spec.record-range", "record lanes the list reads are held below no 2^k for k ≤ 56", recWide},
	} {
		if len(r.lanes) > 0 {
			res.bad(r.key, "%d %s, the first %v", len(r.lanes), r.what, first(r.lanes))
		}
	}
	t.Logf("spec      %d data lanes, %d record lanes: %d data lanes unread, %d past 2^64, %d held at 2^64 but not "+
		"below p and read past LIN; %d record lanes unread, %d past 2^56", len(lf.kinds), len(lf.recRead), len(unread),
		len(wide), len(open), len(recUnread), len(recWide))
}

// witnessRun is a run of the check: the circuit and its witness, the list's facts, and the honest hint calls.
type witnessRun struct {
	t         *testing.T
	o         checkOptions
	res       *checkResult
	ccs       *cs.R1CS
	list      []op
	data, rec []uint64
	d         *big.Int
	honest    witness.Witness
	lf        *listFacts
	as        func(opts ...solver.Option) []solver.Option // with the circuit's hint IDs
	lenient   []solver.Option                             // the forging hints
	base      map[solver.HintID]solver.Hint               // and as a table
	calls     map[solver.HintID][]hcall
	keys      map[uint64]int32 // the calls of each key
	divsTied  bool             // the circuit's DIV calls are the list's DIV ops, one by one
	halves    []*big.Int       // the HALVES calls' inputs, sorted
	closers   map[int]string   // a lookup table's closing constraint → the table
}

func id(h solver.Hint) solver.HintID { return solver.GetHintID(h) }

// wants is whether the options run cases of key.
func (e *witnessRun) wants(key string) bool {
	return e.o.only == nil || slices.ContainsFunc(e.o.only, func(p string) bool { return strings.HasPrefix(key, p) })
}

// checkWitness is the witness check over the files, the problems it finds returned, each logged as found, then the
// line "WITNESS CHECK: ...".
func checkWitness(t *testing.T, f witnessFiles, o checkOptions) *checkResult {
	t.Helper()
	res := &checkResult{t: t, allow: o.allow}
	o.k = cmp.Or(o.k, 16)
	var again string
	if o.recompile != "" { // first, so that the check's peak memory is not added to the compile's
		start := time.Now()
		dir, err := os.MkdirTemp("", "witness-recompile")
		if err == nil {
			again, err = cliCompile(o.recompile, f.ops, filepath.Join(dir, "w.circuit"))
			os.RemoveAll(dir)
		}
		if err != nil {
			res.hard("tie.recompile", "the list compiled again: %v", err)
		} else {
			t.Logf("compiled  %s  %s compile %s, again: SHA-256 %s", secs(time.Since(start)), o.recompile, f.ops, again)
		}
	}
	ccs, list, data, rec, circuitSHA, opsSHA := loadWitnessFiles(t, f)
	for _, tie := range []struct{ key, what, want, got string }{
		{"tie.circuit-sha256", "the circuit's SHA-256", o.circuitSHA, circuitSHA},
		{"tie.ops-sha256", "the op list's SHA-256", o.opsSHA, opsSHA},
		{"tie.recompile", "the SHA-256 of the circuit the list compiles to again", circuitSHA, again},
	} {
		switch {
		case tie.want == "" || tie.got == "":
		case sameSHA(tie.want, tie.got):
			t.Logf("tied      %s: %s, as expected", tie.what, tie.got)
		default:
			res.hard(tie.key, "%s is %s, not %s", tie.what, tie.got, tie.want)
		}
	}
	lf := newListFacts(list, len(rec))
	lf.spec(t, res)

	rekey, note, byFile, err := circuitHints(ccs)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("hints     %s", note)
	e := &witnessRun{t: t, o: o, res: res, ccs: ccs, list: list, data: data, rec: rec, lf: lf,
		as: func(opts ...solver.Option) []solver.Option { return append(slices.Clone(opts), rekey) }}
	if e.d, err = dOf(rec); err != nil {
		t.Fatalf("the record: %v", err)
	}
	if e.honest, err = witnessFor(ccs, list, data, rec, e.d, nil); err != nil {
		t.Fatalf("the honest witness: %v", err)
	}
	pub, err := e.honest.Public()
	if err != nil {
		t.Fatal(err)
	}
	if v, ok := pub.Vector().(fr.Vector); !ok || len(v) != 1 || v[0].BigInt(new(big.Int)).Cmp(e.d) != 0 {
		t.Fatal("the honest witness's public input is not d")
	}
	start := time.Now()
	if err := ccs.IsSolved(e.honest, e.as()...); err != nil {
		t.Fatalf("the honest witness, the honest hints: %v", err)
	}
	t.Logf("solved    %s  the honest witness, the honest hints; d = 0x%064x", secs(time.Since(start)), e.d)

	// The forging hints, each case's base; the honest solution under them, its hint calls, and its wires.
	e.lenient = append(forge(t), solver.OverrideHint(id(countHint), lenientCount),
		solver.OverrideHint(id(splitHint), lenientSplit))
	cfg, err := solver.NewConfig(e.lenient...)
	if err != nil {
		t.Fatal(err)
	}
	e.base = cfg.HintFunctions
	start = time.Now()
	s, err := ccs.Solve(e.honest, e.as(e.lenient...)...)
	if err != nil {
		t.Fatalf("the honest witness, the forging hints: %v", err)
	}
	sol := s.(*cs.R1CSSolution)
	t.Logf("solved    %s  the honest witness, the forging hints", secs(time.Since(start)))
	start = time.Now()
	e.calls = hintCalls(ccs, sol.W, byFile)
	free, rows := singleWires(ccs, sol)
	sol = nil
	if len(free) > 0 {
		res.hard("scan.free-wires", "%d of the circuit's wires can move alone, every constraint holding, the first %v",
			len(free), free[:min(len(free), 8)])
	}
	t.Logf("scanned   %s  %d constraints, %d wires: %d move alone, but the commitment's mask", secs(time.Since(start)),
		rows, ccs.GetNbInternalVariables()+ccs.GetNbPublicVariables()+ccs.GetNbSecretVariables(), len(free))
	e.keys = map[uint64]int32{}
	var counts []string
	for _, h := range []solver.Hint{divHint, invHint, halvesHint, limbsHint, countsHint, bytesHint, chunksHint,
		splitHint, countHint, prefixHint, lastHint} {
		for _, c := range e.calls[id(h)] {
			e.keys[callKey(id(h), c)]++
		}
		counts = append(counts, fmt.Sprintf("%s %d", strings.TrimSuffix(nameOf(h), "Hint"), len(e.calls[id(h)])))
	}
	t.Logf("calls     %s", strings.Join(counts, ", "))
	e.tie()
	for _, c := range e.calls[id(halvesHint)] {
		e.halves = append(e.halves, c.big(0))
	}
	slices.SortFunc(e.halves, (*big.Int).Cmp)

	// The closing constraints, then every other case.
	e.closers = map[int]string{}
	var tables, cases []wcase
	if e.wants("bound.") {
		tables = e.tableCases()
	}
	for _, c := range slices.Concat(e.laneCases(), e.aliasCases(), e.divCases(), e.hintCases(), e.recordCases()) {
		if e.wants(c.key) {
			cases = append(cases, c)
		}
	}
	var refused, bound, harmless int
	var skipped []string
	for i, c := range slices.Concat(tables, cases) {
		if i == len(tables) && len(tables) > 0 {
			e.logClosers()
		}
		if c.skip != "" {
			skipped = append(skipped, c.key)
			res.bad(c.key, "skipped: %s: %s", c.name, c.skip)
			continue
		}
		r, ok := e.solve(c)
		if !ok {
			continue
		}
		where := e.closers[r.cid]
		switch {
		case r.refused:
			refused++
			at := "not a lookup's"
			if where != "" {
				at = "the closing constraint of " + where
			}
			t.Logf("refused   %s  constraint %d, %s: %s", secs(r.took), r.cid, at, c.name)
			switch {
			case c.table != "":
				bound++
			case c.bound && where == "":
				res.hard(c.key, "%s: refused at constraint %d, which is no lookup's, so it did not test its bound",
					c.name, r.cid)
			case c.bound:
				bound++
			}
		case c.harmless != nil:
			if why := c.harmless(r.halves); why != "" {
				res.hard(c.key, "ACCEPTED %s: %s", c.name, why)
			} else {
				harmless++
				t.Logf("accepted  %s  %s: harmless, every HALVES call's input (every challenge) the same", secs(r.took),
					c.name)
			}
		default:
			res.hard(c.key, "ACCEPTED %s", c.name)
		}
	}
	if len(cases) == 0 && len(tables) > 0 {
		e.logClosers()
	}
	slices.Sort(skipped)
	t.Logf("%d constraints; %s", ccs.GetNbConstraints(), memoryLine())
	t.Logf("WITNESS CHECK: %d cases run: %d refused (%d bound cases, each by a lookup), %d accepted as harmless; "+
		"%d skipped %v; %d problems, %d allowed", len(tables)+len(cases)-len(skipped), refused, bound, harmless,
		len(skipped), slices.Compact(skipped), len(res.problems), len(res.allowed))
	return res
}

// logClosers logs the closing constraints the tables' cases found.
func (e *witnessRun) logClosers() {
	var names []string
	for _, cid := range slices.Sorted(maps.Keys(e.closers)) {
		names = append(names, fmt.Sprintf("%d (%s)", cid, e.closers[cid]))
	}
	e.t.Logf("closers   %d tables' closing constraints: %s", len(e.closers), strings.Join(names, "; "))
}

// caseRun is how a case solved.
type caseRun struct {
	refused bool
	cid     int
	took    time.Duration
	halves  []*big.Int
}

// solve runs a case; false where its run is a problem of its own, recorded: an error but a constraint's, or a
// change that reached no call or more than one. A table's case names its table's closing constraint.
func (e *witnessRun) solve(c wcase) (caseRun, bool) {
	w := e.honest
	if c.w != nil {
		var err error
		if w, err = c.w(); err != nil {
			e.res.hard(c.key, "ERROR %s: its witness: %v", c.name, err)
			return caseRun{}, false
		}
	}
	opts := slices.Clone(e.lenient)
	if c.target != nil {
		opts = append(opts, c.target.option(e.base)) // the later override stands
	}
	var r caseRun
	var mu sync.Mutex
	if c.harmless != nil {
		f := e.base[id(halvesHint)]
		opts = append(opts, solver.OverrideHint(id(halvesHint), func(m *big.Int, in, out []*big.Int) error {
			mu.Lock()
			r.halves = append(r.halves, new(big.Int).Set(in[0]))
			mu.Unlock()
			return f(m, in, out)
		}))
	}
	start := time.Now()
	err := e.ccs.IsSolved(w, e.as(opts...)...)
	r.took = time.Since(start)
	var u *cs.UnsatisfiedConstraintError
	switch {
	case c.target != nil && c.target.hits.Load() != 1:
		e.res.hard(c.key, "NOT RUN %s: the change reached %d calls, not one", c.name, c.target.hits.Load())
		return r, false
	case errors.As(err, &u):
		r.refused, r.cid = true, u.CID
		if c.table != "" {
			e.closers[u.CID] = c.table
		}
	case err != nil:
		e.res.hard(c.key, "ERROR %s: no constraint refused it: %v", c.name, err)
		return r, false
	}
	return r, true
}

// tie holds the circuit's DIV, INV and HALVES calls to the list's ops: as many, and each DIV call's divisor the
// divisor of the DIV op at its place. Define makes a call an op, in the list's order.
func (e *witnessRun) tie() {
	divs := e.calls[id(divHint)]
	var bad []string
	if len(divs) != len(e.lf.divs) {
		bad = append(bad, fmt.Sprintf("%d DIV calls, the list %d DIV ops", len(divs), len(e.lf.divs)))
	} else {
		for k, c := range divs {
			if c.nIn != 2 || c.big(1).Cmp(e.lf.divisorsByCall[k]) != 0 {
				bad = append(bad, fmt.Sprintf("DIV call %d divides by %v, DIV op %d (op %d of the list) by %v", k,
					c.big(1), k, e.lf.divs[k], e.lf.divisorsByCall[k]))
				break
			}
		}
	}
	if n := len(e.calls[id(invHint)]); n != e.lf.invs {
		bad = append(bad, fmt.Sprintf("%d INV calls, the list %d INV ops", n, e.lf.invs))
	}
	if n := len(e.calls[id(halvesHint)]); n != e.lf.halves {
		bad = append(bad, fmt.Sprintf("%d HALVES calls, the list %d HALVES ops", n, e.lf.halves))
	}
	e.divsTied = len(divs) == len(e.lf.divs) && len(bad) == 0
	if len(bad) > 0 {
		e.res.hard("tie.hints", "the circuit's hint calls are not the list's ops: %s", strings.Join(bad, "; "))
		return
	}
	e.t.Logf("tied      the circuit's %d DIV, %d INV and %d HALVES calls are the list's ops, each DIV's divisor its "+
		"op's", len(divs), e.lf.invs, e.lf.halves)
}

// pool is the calls of h ok picks whose inputs no other call of h shares, by place among h's calls.
func (e *witnessRun) pool(h solver.Hint, ok func(i int, c hcall) bool) []int {
	var out []int
	for i, c := range e.calls[id(h)] {
		if (ok == nil || ok(i, c)) && e.keys[callKey(id(h), c)] == 1 {
			out = append(out, i)
		}
	}
	return out
}

// aliasTries is how many candidates of each kind of alias the check follows through the list, at most.
const aliasTries = 1024

// spreadOrder is up to most of 0 to n − 1, in the order of their bit-reversed counts: each prefix spread over the
// range.
func spreadOrder(n, most int) []int {
	switch {
	case n <= 0 || most <= 0:
		return nil
	case n == 1:
		return []int{0}
	}
	m := bits.Len(uint(n - 1))
	var out []int
	for i := uint64(0); i < 1<<m && len(out) < most; i++ {
		if j := int(bits.Reverse64(i) >> (64 - m)); j < n {
			out = append(out, j)
		}
	}
	return out
}

// spreadOver is up to k of the pool, spread over it, in order.
func spreadOver(pool []int, k int) []int {
	var out []int
	for _, j := range spreadOrder(len(pool), k) {
		out = append(out, pool[j])
	}
	slices.Sort(out)
	return out
}

// sample is up to k cases of h's calls ok picks, spread over the circuit, each changing its call by change.
func (e *witnessRun) sample(key, name string, bound bool, h solver.Hint, k int, ok func(i int, c hcall) bool,
	change func(in, out []*big.Int)) []wcase {
	calls := e.calls[id(h)]
	picked := spreadOver(e.pool(h, ok), k)
	if len(picked) == 0 {
		return []wcase{{key: key, name: name, bound: bound, skip: "no such call, its inputs its own, in this circuit"}}
	}
	var out []wcase
	for _, i := range picked {
		out = append(out, wcase{key: key, bound: bound, target: calls[i].target(h, change),
			name: fmt.Sprintf("%s (call %d of its %d)", name, i, len(calls))})
	}
	return out
}

// add moves x by k mod r.
func add(x, k *big.Int) { x.Add(x, k).Mod(x, r) }

var minusOne = new(big.Int).Sub(r, big.NewInt(1))

// tableCases are each lookup table's count of its first entry one more: the range checker's tables, and d's
// SHA-256's; where each is refused is its table's closing constraint.
func (e *witnessRun) tableCases() []wcase {
	var out []wcase
	for _, h := range []solver.Hint{countsHint, countHint} {
		for i, c := range e.calls[id(h)] {
			w := c.big(0).Int64()
			name := fmt.Sprintf("the range checker's table of the integers below 2^%d", w)
			switch sha := id(h) == id(countHint); {
			case sha && w == spreadTable:
				name = "d's SHA-256's table of 16-bit spreads"
			case sha:
				name = fmt.Sprintf("d's SHA-256's table of the %d-bit values and their spreads", w)
			}
			out = append(out, wcase{key: "bound.table", table: name, bound: true,
				name: fmt.Sprintf("%s, its count of its first entry + 1 (call %d of its %d)", name, i,
					len(e.calls[id(h)])),
				target: c.target(h, func(_, out []*big.Int) { add(out[0], big.NewInt(1)) })})
		}
	}
	if len(out) == 0 {
		return []wcase{{key: "bound.table", name: "a lookup table's count + 1", skip: "the circuit has no lookup"}}
	}
	return out
}

// lane is a witness with data lane j at v.
func (e *witnessRun) lane(j int, v any) func() (witness.Witness, error) {
	return func() (witness.Witness, error) {
		return witnessFor(e.ccs, e.list, e.data, e.rec, e.d, func(c *Circuit) { c.Data[j] = v })
	}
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

// laneCases are the data tape's tampering cases: the first, middle and last lanes moved, and a lane of each kind the
// list tells apart, the most numerous first, at most eight but every way of holding a lane among them; the narrowest
// lane held below 2^w, w from 2 to 63, at its value + 2^w; and a bit at 2.
func (e *witnessRun) laneCases() []wcase {
	n := inputs(e.list)
	if n == 0 {
		return []wcase{{key: "lane.moved", name: "a data lane moved", skip: "the list reads no data lane"}}
	}
	kinds := e.lf.kinds
	groups := map[laneKind][]int{}
	for j, k := range kinds {
		if e.lf.laneRead[j] {
			groups[k] = append(groups[k], j)
		}
	}
	order := slices.SortedFunc(maps.Keys(groups), func(a, b laneKind) int {
		return cmp.Or(cmp.Compare(len(groups[b]), len(groups[a])), cmp.Compare(groups[a][0], groups[b][0]))
	})
	e.t.Logf("lanes     %d data lanes of %d kinds, by how the list holds and reads them:", n, len(order))
	for i, k := range order[:min(len(order), 24)] {
		e.t.Logf("          kind %d: %d lanes, the first %d: %v", i+1, len(groups[k]), groups[k][0], k)
	}
	chosen := map[int]string{}
	for j, what := range map[int]string{0: "the first", n / 2: "the middle", n - 1: "the last"} {
		if e.lf.laneRead[j] {
			chosen[j] = what
		}
	}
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
	var out []wcase
	for _, j := range slices.Sorted(maps.Keys(chosen)) {
		v := nudged(e.data[j], kinds[j])
		out = append(out, wcase{key: "lane.moved", w: e.lane(j, v),
			name: fmt.Sprintf("data lane %d, %s (%v), moved: %d to %d", j, chosen[j], kinds[j], e.data[j], v)})
	}
	narrowest := 64
	for j, k := range kinds {
		if e.lf.laneRead[j] && k.width > 1 && k.width < narrowest {
			narrowest = k.width
		}
	}
	past := func(key, name string, ok func(j int) bool, v func(x uint64) *big.Int) wcase {
		for i := range n {
			if j := (n/2 + i) % n; e.lf.laneRead[j] && ok(j) {
				return wcase{key: key, w: e.lane(j, v(e.data[j])),
					name: fmt.Sprintf("data lane %d, %s (%v): %d to %v", j, name, kinds[j], e.data[j], v(e.data[j]))}
			}
		}
		return wcase{key: key, name: name, skip: "no such lane"}
	}
	out = append(out,
		past("lane.plus-2^w", fmt.Sprintf("the narrowest lane, held below 2^%d, at its value + 2^%d, another value",
			narrowest, narrowest), func(j int) bool { return narrowest < 64 && kinds[j].width == narrowest },
			func(x uint64) *big.Int { return new(big.Int).Add(new(big.Int).SetUint64(x), pow2(narrowest)) }),
		past("lane.bit-2", "a bit at 2", func(j int) bool { return kinds[j].width == 1 },
			func(uint64) *big.Int { return big.NewInt(2) }))
	return out
}

// followed is a sample of candidates' aliases: those kept whose alias reaches only range checks, those whose alias
// reaches more, how many were followed, and the others by the op their alias first reaches that is not a range check.
type followed struct {
	good, other []int
	tried       int
	reach       map[string]int
}

// reached is " (theirs first reach, past range checks: PERM 40, ...)", or "" where no alias reaches more.
func (f followed) reached() string {
	if len(f.reach) == 0 {
		return ""
	}
	var by []string
	for _, name := range slices.Sorted(maps.Keys(f.reach)) {
		by = append(by, fmt.Sprintf("%s %d", name, f.reach[name]))
	}
	return " (theirs first reach, past range checks: " + strings.Join(by, ", ") + ")"
}

// aliasCases are the bound cases of aliases, the same value mod p in another form, that only a lookup can refuse: a
// reduction's quotient one less, its remainder r at r + p, at or above 2^64 as r is at least 59 (r's range check
// alone refuses it); a data lane the spec holds below p (one held below 2^64 that an op but LIN reads) at its value
// + p, below 2^64 where the value is below 59 (its below-p check alone refuses it), at or above 2^64 else. Each kind
// follows up to aliasTries candidates spread over the list through it (aliases, 64 a pass), until it has k whose alias
// reaches only range checks, its bound cases, and k whose alias reaches more, its tampering cases: up to k DIVs by p's
// quotients one less (a reduction's, or a zero's hold's, any remainder), and a lane of each kind of lane. A lane the
// transcript absorbs (a PERM reads what it reaches) moves every challenge after it at its alias, so that its alias is
// a tampering case; where every candidate is such a lane, the bound case is skipped, and the spec rule
// spec.lane-below-p alone holds the lanes' below-p checks.
func (e *witnessRun) aliasCases() []wcase {
	k := e.o.k
	var out []wcase
	follow := func(what string, pool []int, bound func(x int) bool, seed func(batch []int) (uint64, [64]int)) (
		f followed) {
		f.reach = map[string]int{}
		order := spreadOrder(len(pool), aliasTries)
		for at := 0; at < len(order) && (len(f.good) < k || len(f.other) < k); at += 64 {
			var batch []int
			for _, j := range order[at:min(at+64, len(order))] {
				batch = append(batch, pool[j])
			}
			ok, where := seed(batch)
			f.tried += len(batch)
			for i, x := range batch {
				switch {
				case ok>>i&1 == 0:
					f.other = append(f.other, x)
					f.reach[opNames[e.list[where[i]].code]]++
				case len(f.good) < k && (bound == nil || bound(x)):
					f.good = append(f.good, x)
				}
			}
		}
		slices.Sort(f.good)
		slices.Sort(f.other)
		e.t.Logf("aliases   %s: %d of %d candidates followed, %d kept as bound cases, their alias reaching only range "+
			"checks; %d whose alias reaches more%s", what, f.tried, len(pool), len(f.good), len(f.other), f.reached())
		return f
	}

	// DIVs by p of a quotient at least 1; the bound cases' remainders at least 59.
	divs := e.calls[id(divHint)]
	if !e.divsTied {
		why := "the circuit's DIV calls are not the list's DIV ops"
		out = append(out, wcase{key: "bound.remainder", name: "a reduction's quotient one less", skip: why},
			wcase{key: "div.p-1", name: "a DIV by p's quotient one less", skip: why})
	} else {
		pool := e.pool(divHint, func(_ int, c hcall) bool { return c.big(1).Cmp(p64) == 0 && c.big(0).Cmp(p64) >= 0 })
		wide := func(i int) bool { return new(big.Int).Mod(divs[i].big(0), p64).Cmp(big.NewInt(59)) >= 0 }
		f := follow("DIVs by p", pool, wide, func(batch []int) (uint64, [64]int) {
			seeds := map[int]uint64{}
			for i, kk := range batch {
				seeds[kk] = 1 << i
			}
			return e.lf.aliases(seeds, nil)
		})
		less := func(_, out []*big.Int) { add(out[0], minusOne) }
		for _, set := range []struct {
			key, name, none string
			bound           bool
			calls           []int
		}{
			{"bound.remainder", "a reduction's quotient one less, its remainder r at r + p (the same value mod p, at " +
				"or above 2^64), which reaches only range checks",
				"reaches only range checks from a remainder at least 59", true, f.good},
			{"div.p-1", "a DIV by p's quotient one less, its remainder r at r + p, which reaches more than range " +
				"checks", "reaches more than range checks", false, spreadOver(f.other, k)},
		} {
			if len(set.calls) == 0 {
				out = append(out, wcase{key: set.key, name: set.name, bound: set.bound, skip: fmt.Sprintf(
					"no alias of the %d candidates followed, of %d, %s%s", f.tried, len(pool), set.none, f.reached())})
			}
			for _, i := range set.calls {
				out = append(out, wcase{key: set.key, bound: set.bound, target: divs[i].target(divHint, less),
					name: fmt.Sprintf("%s (DIV call %d of its %d, op %d of the list)", set.name, i, len(divs),
						e.lf.divs[i])})
			}
		}
	}

	// Data lanes held below p, at their value + p.
	for _, set := range []struct {
		key, name, what string
		ok              func(v uint64) bool
	}{
		{"lane-below-59", "below 59 at its value + p, below 2^64: only its below-p check holds it", "below 59",
			func(v uint64) bool { return v < 59 }},
		{"lane", "at or above 59 at its value + p, at or above 2^64", "at or above 59",
			func(v uint64) bool { return v >= 59 }},
	} {
		var pool, read []int // the lanes, those an op reads that no alias passes (aliases)
		for j, kd := range e.lf.kinds {
			if e.lf.laneRead[j] && kd.width == 64 && (kd.belowP || kd.readers&^(1<<opLin) != 0) && set.ok(e.data[j]) {
				if kd.readers&(1<<opEqual|1<<opPerm|1<<opHalves) != 0 {
					read = append(read, j)
				} else {
					pool = append(pool, j)
				}
			}
		}
		f := follow("data lanes "+set.what, pool, nil, func(batch []int) (uint64, [64]int) {
			seeds := map[uint32]uint64{}
			for i, j := range batch {
				seeds[uint32(j)] = 1 << i
			}
			return e.lf.aliases(nil, seeds)
		})
		name := "a data lane held below p, " + set.name
		if len(f.good) == 0 {
			out = append(out, wcase{key: "bound." + set.key, name: name + ", which reaches only range checks",
				bound: true, skip: fmt.Sprintf("no alias of the %d candidates followed, of %d, reaches only range "+
					"checks%s; nor of the %d lanes an EQUAL, a PERM or a HALVES reads", f.tried, len(pool),
					f.reached(), len(read))})
		}
		for _, j := range f.good {
			v := new(big.Int).Add(new(big.Int).SetUint64(e.data[j]), p64)
			out = append(out, wcase{key: "bound." + set.key, bound: true, w: e.lane(j, v),
				name: fmt.Sprintf("data lane %d, %s, which reaches only range checks: %d to %v", j, name, e.data[j],
					v)})
		}
		if other := slices.Concat(f.other, read); len(other) > 0 {
			slices.Sort(other)
			j := other[len(other)/2]
			v := new(big.Int).Add(new(big.Int).SetUint64(e.data[j]), p64)
			out = append(out, wcase{key: "lane.plus-p", w: e.lane(j, v),
				name: fmt.Sprintf("data lane %d, %s, which reaches more than range checks: %d to %v", j, name,
					e.data[j], v)})
		}
	}
	return out
}

// divCases are the tampering cases of DIV calls: up to k of each class spread over the list, its quotient one more
// (a DIV by p: a reduction's or a zero's hold's, its remainder then r − p, another value mod p; by a power of 2: a
// value cut at a bit, its high part; by another constant); and the base-p digits of a sponge state x (Ops::digits),
// made those of x + r, which the digits allow: the same x in Fr, read back as Σ d_k·p^k mod r. Those it may accept,
// where no challenge moves: every HALVES call's input (each a squeezed element, a challenge's) the honest one.
func (e *witnessRun) divCases() []wcase {
	k := e.o.k
	isPow2 := func(x *big.Int) bool { return x.Sign() > 0 && x.BitLen()-1 == int(x.TrailingZeroBits()) }
	plusOne := func(_, out []*big.Int) { add(out[0], big.NewInt(1)) }
	out := slices.Concat(
		e.sample("div.p+1", "a DIV by p's quotient + 1, its remainder r at r − p, another value mod p", false, divHint,
			k, func(_ int, c hcall) bool { return c.big(1).Cmp(p64) == 0 }, plusOne),
		e.sample("div.pow2+1", "a DIV by a power of 2's quotient + 1 (a value cut at a bit, its high part)", false,
			divHint, k, func(_ int, c hcall) bool { return isPow2(c.big(1)) }, plusOne),
		e.sample("div.other+1", "a DIV by another constant's quotient + 1", false, divHint, k,
			func(_ int, c hcall) bool { return c.big(1).Cmp(p64) != 0 && !isPow2(c.big(1)) }, plusOne))
	name := "a sponge state x's base-p digits made those of x + r, the same x in Fr"
	if !e.divsTied {
		return append(out, wcase{key: "digits", name: name, skip: "the circuit's DIV calls are not the list's DIV ops"})
	}
	if len(e.lf.digitHeads) == 0 {
		return append(out, wcase{key: "digits", name: name, skip: "the list makes no sponge state's base-p digits " +
			"(it saves no sponge: no DIV by p of a value no DIV by p made whose quotient a DIV by p divides)"})
	}
	heads := map[int]bool{}
	for _, kk := range e.lf.digitHeads {
		heads[kk] = true
	}
	digits := e.sample("digits", name, false, divHint, k, func(i int, _ hcall) bool { return heads[i] },
		func(in, out []*big.Int) { out[0].Quo(new(big.Int).Add(in[0], r), p64) })
	for i := range digits {
		digits[i].harmless = e.sameHalves
	}
	return append(out, digits...)
}

// sameHalves is "" where the HALVES calls' inputs are the honest ones, else what moved.
func (e *witnessRun) sameHalves(seen []*big.Int) string {
	if len(seen) != len(e.halves) {
		return fmt.Sprintf("%d HALVES calls, not %d", len(seen), len(e.halves))
	}
	slices.SortFunc(seen, (*big.Int).Cmp)
	for i := range seen {
		if seen[i].Cmp(e.halves[i]) != 0 {
			return "a HALVES call's input moved: a challenge changed, and the prover may choose between transcripts"
		}
	}
	return ""
}

// hintCases are the other hints' cases, up to k a class but where a class has fewer calls: bound cases, a hint's
// outputs moved with the sum the circuit holds kept, so that only a lookup can refuse them (a range check's limbs; a
// record lane's bytes, on the lanes of the setup claim, which d does not hash, and a SHA-256 word's bytes; a word's
// chunks of more than a bit, whose values only their sum reads); and tampering cases (an INV + 1; a HALVES's halves
// moved, their sum kept, which the challenge they are read as refuses first; a hashed record lane's bytes moved; a
// sum of spreads's halves swapped; the journal's length bits; the block the message ends in).
func (e *witnessRun) hintCases() []wcase {
	k := e.o.k
	moved := func(at int64) func(_, out []*big.Int) {
		return func(_, out []*big.Int) {
			add(out[0], big.NewInt(at))
			if len(out) > 1 {
				add(out[1], minusOne)
			}
		}
	}
	lanesAt := func(from, to int) map[string]bool { // record lanes' values
		out := map[string]bool{}
		for j := from; j <= to && j < len(e.rec); j++ {
			out[new(big.Int).SetUint64(e.rec[j]).String()] = true
		}
		return out
	}
	unhashed, hashed := lanesAt(19, 69), lanesAt(0, 18) // bytes 133–489, the setup claim's; bytes 0–132
	widths := func(c hcall) (int64, int64) {
		at := func(j int) int64 {
			if j+2 < int(c.nIn) && j+2 < len(c.in) {
				return c.big(j + 2).Int64()
			}
			return 32
		}
		return at(1) - at(0), at(2) - at(1)
	}
	return slices.Concat(
		e.sample("bound.limbs", "a range check's limbs moved, their sum kept: limb 0 + 2^b, limb 1 (or the top) − 1",
			true, limbsHint, k, nil, func(in, out []*big.Int) {
				add(out[0], pow2(int(in[0].Int64())))
				if len(out) > 1 {
					add(out[1], minusOne)
				}
			}),
		e.sample("bound.record-bytes", "a record lane of the setup claim, which d does not hash: its bytes moved, "+
			"their sum kept, byte 0 + 256, byte 1 − 1", true, bytesHint, k,
			func(_ int, c hcall) bool { return c.nOut == 6 && unhashed[c.big(0).String()] }, moved(256)),
		e.sample("bound.word-bytes", "d's SHA-256: a word's bytes moved, their sum kept: byte 0 + 256, byte 1 − 1",
			true, bytesHint, k, func(_ int, c hcall) bool { return c.nOut == 3 || c.nOut == 4 }, moved(256)),
		e.sample("bound.chunks", "d's SHA-256: a word's chunks moved, their sum kept: chunk 0 + 2^width, chunk 1 − 1",
			true, chunksHint, k, func(_ int, c hcall) bool {
				w0, w1 := widths(c)
				values := c.nIn - 2 - int32(b2i(c.big(1).Sign() == 0))
				return values >= 2 && w0 > 1 && w1 > 1
			}, func(in, out []*big.Int) {
				add(out[0], pow2(int(in[3].Int64()-in[2].Int64())))
				add(out[1], minusOne)
			}),
		e.sample("inv+1", "an INV (an inverse mod p) + 1", false, invHint, k, nil,
			func(_, out []*big.Int) { add(out[0], big.NewInt(1)) }),
		e.sample("halves", "a HALVES's halves moved, their sum kept: lo + 2^127, hi − 1", false, halvesHint, k, nil,
			func(_, out []*big.Int) { add(out[0], two127); add(out[1], minusOne) }),
		e.sample("sha.hashed-bytes", "a record lane d hashes (fam's, the identity's): its bytes moved, their sum "+
			"kept, byte 0 + 256, byte 1 − 1", false, bytesHint, min(k, 2),
			func(_ int, c hcall) bool { return c.nOut == 6 && hashed[c.big(0).String()] }, moved(256)),
		e.sample("sha.split", "d's SHA-256: a sum of spreads, its halves swapped", false, splitHint, min(k, 4), nil,
			func(in, out []*big.Int) {
				s := in[0].Uint64()
				n, o := compact(s>>1), compact(s)
				if in[1].Sign() != 0 {
					n, o = o, n
				}
				for i, x := range []uint64{n & 0xffff, n >> 16, spread(n & 0xffff), spread(n >> 16),
					spread(o & 0xffff)} {
					out[i].SetUint64(x)
				}
			}),
		e.sample("sha.prefix", "d's SHA-256: the journal's length bits, the first flipped", false, prefixHint, 1, nil,
			func(_, out []*big.Int) { out[0].Sub(big.NewInt(1), out[0]) }),
		e.sample("sha.last", "d's SHA-256: the block the message ends in, moved by one", false, lastHint, 1,
			func(_ int, c hcall) bool { return c.nOut > 1 }, func(_, out []*big.Int) {
				first := new(big.Int).Set(out[0])
				for j := range len(out) - 1 {
					out[j].Set(out[j+1])
				}
				out[len(out)-1].Set(first)
			}))
}

// recordCases are d's and the record's tampering cases: d + 1; a journal byte flipped with d kept, and another with
// d recomputed for the changed record, as a prover claiming that journal would give it; an input, an identity and a
// fam byte flipped, d recomputed; two bytes d does not cover, the setup claim's first flipped and the first past the
// journal set; the journal one byte longer, d recomputed; and a journal lane past its bound, 2^56. Those with d
// recomputed, or of bytes d does not cover, only the list can refuse: on a list that reads no record lane they are
// skipped.
func (e *witnessRun) recordCases() []wcase {
	rec := e.rec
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
			r, dd := edited(edit), e.d
			if own {
				var err error
				if dd, err = dOf(r); err != nil {
					return nil, err
				}
			}
			return witnessFor(e.ccs, e.list, e.data, r, dd, nil)
		}
	}
	flip := func(at int) func(b []byte) { return func(b []byte) { b[at] ^= 1 } }
	type rc struct {
		wcase
		list bool // only the list can refuse it
	}
	cases := []rc{
		{wcase{key: "record.d+1", name: "d + 1", w: func() (witness.Witness, error) {
			return witnessFor(e.ccs, e.list, e.data, rec, new(big.Int).Add(e.d, big.NewInt(1)), nil)
		}}, false},
		{wcase{key: "record.journal", name: "the journal's first byte flipped, d kept",
			w: with(flip(journalAt), false)}, false},
		{wcase{key: "record.journal-d", name: fmt.Sprintf("the journal's last byte (byte %d) flipped, d recomputed "+
			"for it", n-1), w: with(flip(journalAt+n-1), true)}, true},
		{wcase{key: "record.input-d", name: "the input's first byte flipped, d recomputed for it",
			w: with(flip(7*fixedLanes), true)}, true},
		{wcase{key: "record.identity-d", name: "the program identity's first byte flipped, d recomputed for it",
			w: with(flip(64), true)}, true},
		{wcase{key: "record.fam-d", name: "fam's first byte flipped, d recomputed for it", w: with(flip(0), true)},
			true},
		{wcase{key: "record.setup", name: "the setup claim's first byte (record byte 128) flipped, a byte d does " +
			"not cover, d kept", w: with(flip(128), false)}, true},
		{wcase{key: "record.past-journal", name: "the first byte past the journal set to 1, a byte d does not " +
			"cover, d kept", w: with(func(b []byte) { b[journalAt+n] = 1 }, false)}, true},
		{wcase{key: "record.longer-d", name: fmt.Sprintf("the journal one byte longer (%d bytes, the new byte 0), "+
			"d recomputed for it", n+1), w: with(func(b []byte) { binary.LittleEndian.PutUint32(b[500:], uint32(n+1)) },
			true)}, true},
		{wcase{key: "record.lane-2^56", name: "the journal's first lane at its value + 2^56, past its bound",
			w: func() (witness.Witness, error) {
				return witnessFor(e.ccs, e.list, e.data, rec, e.d, func(c *Circuit) {
					c.Record[fixedLanes+inputLanes] = rec[fixedLanes+inputLanes] + 1<<56
				})
			}}, false},
	}
	var out []wcase
	for i, c := range cases {
		switch {
		case n == 0 && (i == 1 || i == 2):
			c.skip = "an empty journal"
		case n >= most && (i == 7 || i == 8):
			c.skip = "a journal filling its lanes"
		case c.list && e.lf.records == 0:
			c.skip = "the list reads no record lane, and only the list binds the record to the proof"
		}
		out = append(out, c.wcase)
	}
	return out
}

// loadWitnessFiles reads the files: the circuit as prove loads it, refusing one without the wrap step's one
// commitment (its lookups', to private wires alone), the list, the data tape and the record; and the circuit's and
// the list's SHA-256.
func loadWitnessFiles(t *testing.T, f witnessFiles) (*cs.R1CS, []op, []uint64, []uint64, string, string) {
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
	ops, err := fileHash(f.ops)
	if err != nil {
		t.Fatal(err)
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
	t.Logf("list      %s  %s: SHA-256 %s, %d ops, reading %d data lanes; %s: %d lanes; %s: %d lanes",
		secs(time.Since(start)), f.ops, ops, len(list), inputs(list), f.data, len(data), f.record, len(rec))
	return ccs, list, data, rec, h, ops
}

// nameOf is a hint's name, its package path cut.
func nameOf(h solver.Hint) string {
	name := solver.GetHintName(h)
	return name[strings.LastIndex(name, ".")+1:]
}

// circuitHints is the solver option that puts each of this package's hints, as the options before it leave it, under
// the ID the circuit's file names it by, where that is not this binary's; and the IDs so found, the file's to this
// binary's. A hint's ID is a hash of its function's name, package path and all, and the file names each hint the
// circuit calls: the wrap CLI is package main, so a circuit it compiled calls main.divHint, which a test binary names
// github.com/darth-cy/apogee-vm/wrap.divHint, and without the option the solver finds none of the circuit's hints.
// The note it returns says how they were found.
func circuitHints(ccs *cs.R1CS) (solver.Option, string, map[solver.HintID]solver.HintID, error) {
	cfg, err := solver.NewConfig()
	if err != nil {
		return nil, "", nil, err
	}
	pkg := strings.TrimSuffix(solver.GetHintName(divHint), "divHint") // this package's path and a dot
	ours := map[string]solver.HintID{}                                // this package's hints by name, its path cut
	for _, f := range solver.GetRegisteredHints() {
		if name, ok := strings.CutPrefix(solver.GetHintName(f), pkg); ok {
			ours[name] = solver.GetHintID(f)
		}
	}
	ids := map[solver.HintID]solver.HintID{} // this binary's ID of a hint → the file's
	byFile := map[solver.HintID]solver.HintID{}
	var same int
	var renamed []string
	for id, name := range ccs.MHintsDependencies {
		if _, ok := cfg.HintFunctions[id]; ok {
			same++
			continue
		}
		fn, ok := strings.CutPrefix(name, "main.")
		if mine, known := ours[fn]; ok && known {
			ids[mine], byFile[id] = id, mine
			renamed = append(renamed, fn)
			continue
		}
		return nil, "", nil, fmt.Errorf("the circuit calls the hint %s (ID %d), which this binary does not have",
			name, id)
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
	}, note, byFile, nil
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
