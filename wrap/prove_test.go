package main

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"io"
	"math/big"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark/frontend"
)

// unordered is a list in TestOps's style that reads its data lanes out of order and lane 4 never, and the record's
// first and last lanes: INPUT, RECORD, RANGE, EQUAL, ADD, MUL, PERM, HALVES and LIN. Lanes 0 and 2 are held equal.
func unordered(records int) []op {
	var l lister
	l.konst(new(big.Int))
	x6, x0, x2 := l.op(opInput, 6), l.op(opInput, 0), l.op(opInput, 2)
	l.op(opEqual, x0, x2)
	first, last := l.op(opRecord, 0), l.op(opRecord, uint32(records-1))
	l.op(opRange, first, 56)
	l.op(opRange, last, 56)
	sum := l.op(opAdd, l.op(opMul, x6, first), last)
	l.op(opHalves, sum)
	s := l.op(opPerm, l.op(opInput, 1), l.op(opInput, 3), l.op(opInput, 5))
	l.op(opHalves, s+2)
	l.op(opLin, 3)
	l.list[len(l.list)-1].terms = []term{{x6, 3}, {s, 1<<64 - 1}, {sum, 5}}
	return l.list
}

// The witness prove makes without the list is the witness it made with it: assignment's, d, the data lanes and the
// record's, its record lanes the circuit's last secret inputs, as many as the record has, is newCircuit's over the
// list, its record lanes the secret inputs past those the list reads, byte for byte; with d's hash and without it, and
// from a data tape longer than the list reads, as a batch's whole tape is. The circuit's secret inputs are the
// list's data lanes and the record's, lane 4 too, which no op reads. assignment refuses a record of more lanes than
// the circuit has secret inputs, and a data tape shorter than the data lanes.
func TestAssignment(t *testing.T) {
	rng := rand.New(rand.NewPCG(7, 8))
	random := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Uint32())
		}
		return b
	}
	data := make([]uint64, 9) // lanes 7 and 8 past those the list reads
	for i := range data {
		data[i] = rng.Uint64()
	}
	data[2] = data[0]
	fixed, input, journal := random(504), random(inputLen), random(20)
	binary.LittleEndian.PutUint32(fixed[496:], inputLen)
	binary.LittleEndian.PutUint32(fixed[500:], uint32(len(journal)))
	for _, hash := range []bool{false, true} {
		rec, d := []uint64{1<<56 - 1, 7, 1 << 55}, new(big.Int)
		if hash {
			rec = record(fixed, input, journal, 3)
			m, err := message(rec)
			if err != nil {
				t.Fatal(err)
			}
			d = statement(m)
		}
		list := unordered(len(rec))
		if _, err := decode(encode(list)); err != nil {
			t.Fatal(err)
		}
		ccs := compiled(t, list, len(rec), hash)
		secret := ccs.GetNbSecretVariables()
		if secret != inputs(list)+len(rec) || inputs(list) != 7 {
			t.Fatalf("hash %v: %d secret inputs, the list reads %d data lanes, the record has %d", hash, secret,
				inputs(list), len(rec))
		}
		with, err := newCircuit(list, secret-inputs(list), hash)
		if err == nil {
			err = with.assign(data, rec, d)
		}
		if err != nil {
			t.Fatal(err)
		}
		without, err := assignment(secret, data, rec, d)
		if err != nil || without.list != nil || len(without.Data) != inputs(list) || len(without.Record) != len(rec) {
			t.Fatal("hash", hash, err)
		}
		var b [2][]byte
		for i, c := range []*Circuit{with, without} {
			w, err := frontend.NewWitness(c, ecc.BN254.ScalarField())
			if err == nil {
				b[i], err = w.MarshalBinary()
			}
			if err == nil && i == 1 {
				err = ccs.IsSolved(w)
			}
			if err != nil {
				t.Fatal("hash", hash, i, err)
			}
		}
		if !bytes.Equal(b[0], b[1]) {
			t.Errorf("hash %v: the witness without the list differs from the witness with it", hash)
		}
	}
	if _, err := assignment(2, data, []uint64{1, 2, 3}, new(big.Int)); err == nil {
		t.Error("a record of more lanes than the circuit's secret inputs")
	}
	if _, err := assignment(10, data[:6], []uint64{1, 2, 3}, new(big.Int)); err == nil {
		t.Error("a data tape shorter than the circuit's data lanes")
	}
}

// gate is wait's stdin: its first Read closes waiting, then gives line once open is closed; then its end.
type gate struct {
	waiting, open chan struct{}
	line          string
	read          bool
}

func (g *gate) Read(p []byte) (int, error) {
	if g.read {
		return 0, io.EOF
	}
	close(g.waiting)
	<-g.open
	g.read = true
	return copy(p, g.line), nil
}

// wait proves what prove proves, its lanes read only once its line comes (docs/tools.md §11): the arithmetic
// fixture's circuit over a record of 3 journal lanes, under a dev setup, run in this process. It reads stdin once the
// circuit and the key are loaded, the lanes' files written only then, and its proof is the contract's to accept for
// the d it prints. Stdin's end before the line, or a line of anything but a newline alone, is refused, and no proof
// written. Run as the CLI, built here with go build, it waits while its stdin is open, and once stdin ends with no
// line it exits 1, no proof written, saying why on stderr. The CLI proves nothing here: a circuit this test compiled
// names its hints as a test binary does (circuitHints), and the CLI's solver finds none of them.
func TestWait(t *testing.T) {
	dir := t.TempDir()
	at := func(name string) string { return filepath.Join(dir, name) }
	list, wits, _ := fixture(t, "arith")
	rng := rand.New(rand.NewPCG(10, 10))
	random := func(n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Uint32())
		}
		return b
	}
	fixed, input, journal := random(504), random(inputLen), random(20)
	binary.LittleEndian.PutUint32(fixed[496:], inputLen)
	binary.LittleEndian.PutUint32(fixed[500:], uint32(len(journal)))
	rec := record(fixed, input, journal, 3)
	m, err := message(rec)
	if err != nil {
		t.Fatal(err)
	}
	want := statement(m)
	if err := save(at("circuit"), compiled(t, list, len(rec), true)); err != nil {
		t.Fatal(err)
	}
	cli(t, "setup", at("circuit"), at("pk"), at("vk"))
	var e struct {
		VK []string `json:"vk"`
	}
	if err := json.Unmarshal([]byte(cli(t, "export", at("vk"), at("circuit"), at("pk"))), &e); err != nil || len(e.VK) != 28 {
		t.Fatal(err, len(e.VK))
	}
	var words []byte
	for _, w := range e.VK {
		b, _ := hex.DecodeString(w[2:])
		words = append(words, b...)
	}
	u64s := func(xs []uint64) (b []byte) {
		for _, x := range xs {
			b = binary.LittleEndian.AppendUint64(b, x)
		}
		return b
	}
	writeLanes := func() {
		t.Helper()
		err := errors.Join(os.WriteFile(at("data"), u64s(wits[0][0]), 0o644), os.WriteFile(at("record"), u64s(rec), 0o644))
		if err != nil {
			t.Fatal(err)
		}
	}
	fresh := func() {
		t.Helper()
		for _, name := range []string{"data", "record", "proof"} {
			if err := os.Remove(at(name)); err != nil && !errors.Is(err, os.ErrNotExist) {
				t.Fatal(err)
			}
		}
	}
	args := []string{"wait", at("circuit"), at("pk"), at("data"), at("record"), at("proof")}
	proved := func(out string) {
		t.Helper()
		d, ok := new(big.Int).SetString(strings.TrimPrefix(strings.TrimSpace(out), "0x"), 16)
		proof, err := os.ReadFile(at("proof"))
		if !ok || err != nil || d.Cmp(want) != 0 || !ethAccepts(words, proof, d) {
			t.Fatalf("d %q, the proof %d bytes (%v), the contract's check %v", out, len(proof), err,
				ok && err == nil && ethAccepts(words, proof, d))
		}
	}
	noProof := func() {
		t.Helper()
		if _, err := os.Stat(at("proof")); !errors.Is(err, os.ErrNotExist) {
			t.Fatal("a proof written", err)
		}
	}

	g := &gate{waiting: make(chan struct{}), open: make(chan struct{}), line: "\n"}
	done := make(chan error, 1)
	var out bytes.Buffer
	go func() { done <- runWith(args, g, &out) }()
	select {
	case <-g.waiting:
	case err := <-done:
		t.Fatal("wait returned before it read stdin:", err)
	}
	writeLanes()
	close(g.open)
	if err := <-done; err != nil {
		t.Fatal(err)
	}
	proved(out.String())

	for in, why := range map[string]string{"": "stdin ended before its line", "go\n": "not a newline alone",
		"\r\n": "not a newline alone"} {
		fresh()
		writeLanes()
		if err := runWith(args, strings.NewReader(in), io.Discard); err == nil || !strings.Contains(err.Error(), why) {
			t.Errorf("stdin %q: %v", in, err)
		}
		noProof()
	}

	t.Run("CLI", func(t *testing.T) {
		gobin, err := exec.LookPath("go")
		if err != nil {
			t.Skip("no go command to build the wrap CLI with")
		}
		bin := at("wrap")
		if out, err := exec.Command(gobin, "build", "-buildvcs=false", "-o", bin, ".").CombinedOutput(); err != nil {
			t.Fatalf("go build: %v\n%s", err, out)
		}
		fresh()
		writeLanes()
		var msg bytes.Buffer
		cmd := exec.Command(bin, args...)
		cmd.Stderr = &msg
		stdin, err := cmd.StdinPipe()
		if err == nil {
			err = cmd.Start()
		}
		if err != nil {
			t.Fatal(err)
		}
		exited := make(chan error, 1)
		go func() { exited <- cmd.Wait() }()
		select {
		case err := <-exited:
			t.Fatal("exited with its stdin open:", err, msg.String())
		case <-time.After(2 * time.Second):
		}
		if err := stdin.Close(); err != nil {
			t.Fatal(err)
		}
		var exit *exec.ExitError
		select {
		case err := <-exited:
			if !errors.As(err, &exit) || exit.ExitCode() != 1 || !strings.Contains(msg.String(), "wrap: no batch") {
				t.Fatal(err, msg.String())
			}
		case <-time.After(time.Minute):
			_ = cmd.Process.Kill()
			t.Fatal("running a minute after its stdin ended")
		}
		noProof()
	})
}

// waitLine is the line of the usage that names wait, and an interface: a Prover Host given a wrap runs it with no
// command, its stdin the null device, as it starts, and starts only if it exits 1 with this line on its stderr
// (apogee-host's start check; apogee-coordination's row on a release's Ethereum files), since host::eth::prove starts
// the Go prover as wrap wait and an earlier release's wrap has no wait. A usage that words the line otherwise, its
// spacing or an argument's name, starts no Prover Host of its release, and a tag cannot move.
const waitLine = "\n  wait <circuit> <pk> <data> <record> <proof>\n"

// The usage holds waitLine: in this process, and from the CLI, built here with go build and run as a Prover Host runs
// it, which exits 1 with the usage on stderr.
func TestUsageNamesWait(t *testing.T) {
	if err := runWith(nil, strings.NewReader(""), io.Discard); err == nil || !strings.Contains(err.Error(), waitLine) {
		t.Fatalf("no command: %v", err)
	}
	gobin, err := exec.LookPath("go")
	if err != nil {
		t.Skip("no go command to build the wrap CLI with")
	}
	bin := filepath.Join(t.TempDir(), "wrap")
	if out, err := exec.Command(gobin, "build", "-buildvcs=false", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("go build: %v\n%s", err, out)
	}
	var stderr bytes.Buffer
	cmd := exec.Command(bin) // stdin the null device
	cmd.Stderr = &stderr
	var exit *exec.ExitError
	if err := cmd.Run(); !errors.As(err, &exit) || exit.ExitCode() != 1 || !strings.Contains(stderr.String(), waitLine) {
		t.Fatalf("wrap with no command: %v, its stderr %q", err, stderr.String())
	}
}
