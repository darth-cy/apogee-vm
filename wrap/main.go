// Command wrap turns W's op list (docs/spec/recursion.md §6.7) into a Groth16 circuit on BN254 with gnark, and makes
// its keys and proofs: the circuit's one public input is d, the statement digest the app's verifier contract
// recomputes from calldata; its range checks' lookups add one BSB22 commitment, D, to the proof, whose hash h the
// verifier computes itself (docs/spec/proof.md §10.5).
package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"os"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark/backend"
	"github.com/consensys/gnark/backend/groth16"
	bn254 "github.com/consensys/gnark/backend/groth16/bn254"
	"github.com/consensys/gnark/backend/groth16/bn254/mpcsetup"
	cs "github.com/consensys/gnark/constraint/bn254"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
)

const usage = `usage: wrap <command> <file>…
  compile <ops> <circuit>               the list's circuit over W's record; prints the circuit file's SHA-256
  setup <circuit> <pk> <vk>             the one-machine setup: dev keys and the Beta key (docs/tools.md §11 step 3)
  p2-init <circuit> <ptau> <out>        phase 2's start from a Perpetual Powers of Tau file (snarkjs's ptau)
  p2-contribute <in> <out>              a contribution; prints its file's SHA-256
  p2-verify <circuit> <ptau> <c>…       checks each contribution c against the one before
  p2-final <circuit> <ptau> <beacon> <pk> <vk> <c>…
                                        verifies, seals with the beacon (hex) and writes the keys
  prove <circuit> <pk> <data> <record> <proof>
                                        the 384-byte proof from the data tape's and the record's u64 lanes,
                                        little-endian; prints d
  wait <circuit> <pk> <data> <record> <proof>
                                        prove's, the circuit and the key loaded first: it reads the lanes once
                                        a line, a newline alone, comes on stdin, and stdin's end before it
                                        is an exit 1 with no proof
  export <vk> <circuit> <pk>            Key.vk's 28 words and the circuit's and the proving key's SHA-256, as JSON`

func main() {
	if err := runWith(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, "wrap:", err)
		os.Exit(1)
	}
}

// writeFunc and readFunc give gnark's raw writers and unchecked readers the io interfaces.
type (
	writeFunc func(io.Writer) (int64, error)
	readFunc  func(io.Reader) (int64, error)
)

func (f writeFunc) WriteTo(w io.Writer) (int64, error) { return f(w) }
func (f readFunc) ReadFrom(r io.Reader) (int64, error) { return f(r) }

func save(path string, x io.WriterTo) error {
	f, err := os.Create(path)
	if err != nil {
		return err
	}
	w := bufio.NewWriterSize(f, 1<<20)
	if _, err := x.WriteTo(w); err != nil {
		f.Close()
		return err
	}
	if err := w.Flush(); err != nil {
		f.Close()
		return err
	}
	return f.Close()
}

func load(path string, x io.ReaderFrom) error {
	f, err := os.Open(path)
	if err != nil {
		return err
	}
	defer f.Close()
	_, err = x.ReadFrom(bufio.NewReaderSize(f, 1<<20))
	return err
}

// fileHash is a file's SHA-256 as 0x-hex.
func fileHash(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return "0x" + hex.EncodeToString(h.Sum(nil)), nil
}

// compile is list's circuit over a record of so many lanes, refusing one of more than its lookups' one commitment or
// one that commits a public wire.
func compile(list []op, records int, hash bool) (*cs.R1CS, error) {
	c, err := newCircuit(list, records, hash)
	if err != nil {
		return nil, err
	}
	ccs, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, c, frontend.IgnoreUnconstrainedInputs())
	if err != nil {
		return nil, err
	}
	return ccs.(*cs.R1CS), oneCommitment(ccs, false)
}

// prove is the proof of a circuit ccs that compile made, over data and record, and d. It reads no op list: the
// witness is the circuit's inputs alone (assignment).
func prove(ccs *cs.R1CS, pk groth16.ProvingKey, data, record []uint64) (*bn254.Proof, *big.Int, error) {
	m, err := message(record)
	if err != nil {
		return nil, nil, err
	}
	d := statement(m)
	c, err := assignment(ccs.GetNbSecretVariables(), data, record, d)
	if err != nil {
		return nil, nil, err
	}
	w, err := frontend.NewWitness(c, ecc.BN254.ScalarField())
	if err != nil {
		return nil, nil, err
	}
	proof, err := groth16.Prove(ccs, pk, w, backend.WithProverHashToFieldFunction(hashToField()))
	if err != nil {
		return nil, nil, err
	}
	return proof.(*bn254.Proof), d, nil
}

// assignment is the witness's Circuit of a circuit of so many secret inputs that compile made: d, then the data
// lanes, then the record's, assigned (Circuit.assign). The record's lanes are its last secret inputs, as many as
// record has: the wrap step's 2,456 (recordLanes), as every record host::eth writes has. The data lanes are the
// rest, the lanes its list reads (inputs), as newCircuit makes them. It has no op list, so gnark's NewWitness, which
// walks every field of a Circuit but those tagged gnark:"-", walks no op: the inputs and their order are the same as
// newCircuit's over the list, and so are the witness's bytes. Never compile it: without its list, Define would check
// d alone.
func assignment(secret int, data, record []uint64, d *big.Int) (*Circuit, error) {
	if secret < len(record) {
		return nil, fmt.Errorf("a circuit of %d secret inputs, fewer than the record's %d lanes", secret, len(record))
	}
	c := &Circuit{hash: true, Data: make([]frontend.Variable, secret-len(record)),
		Record: make([]frontend.Variable, len(record))}
	return c, c.assign(data, record, d)
}

// ready waits for the line that hands wait's batch over: a newline alone on in, read once the circuit and the key
// are loaded (docs/tools.md §11). in's end before it is no batch: whoever started the prover gave up on it, or died.
func ready(in io.Reader) error {
	line, err := bufio.NewReader(in).ReadString('\n')
	switch {
	case err != nil:
		return fmt.Errorf("no batch: stdin ended before its line (%v)", err)
	case line != "\n":
		return fmt.Errorf("no batch: stdin's line is %q, not a newline alone", line)
	}
	return nil
}

// run is runWith over the process's stdin, which only wait reads.
func run(args []string, out io.Writer) error {
	return runWith(args, os.Stdin, out)
}

// runWith runs the command args names, its output to out; wait reads its line from in.
func runWith(args []string, in io.Reader, out io.Writer) (err error) {
	defer func() { // gnark's phase 2 panics on what it refuses
		if p := recover(); p != nil {
			err = fmt.Errorf("%v", p)
		}
	}()
	arity := map[string]int{"compile": 2, "setup": 3, "p2-init": 3, "p2-contribute": 2, "p2-verify": 3,
		"p2-final": 6, "prove": 5, "wait": 5, "export": 3}
	n, known := 0, false
	if len(args) > 0 {
		n, known = arity[args[0]]
	}
	variadic := known && (args[0] == "p2-verify" || args[0] == "p2-final")
	if !known || len(args)-1 < n || (!variadic && len(args)-1 > n) {
		return errors.New(usage)
	}
	a := args[1:]
	circuit := func() (*cs.R1CS, error) {
		ccs := new(cs.R1CS)
		return ccs, load(a[0], ccs)
	}
	phase1 := func() (*cs.R1CS, *mpcsetup.SrsCommons, error) {
		ccs, err := circuit()
		if err != nil {
			return nil, nil, err
		}
		srs, err := readPtau(a[1], int(ecc.NextPowerOfTwo(uint64(ccs.GetNbConstraints()))))
		return ccs, srs, err
	}
	contributions := func(paths []string) ([]*mpcsetup.Phase2, error) {
		var out []*mpcsetup.Phase2
		for _, p := range paths {
			c := new(mpcsetup.Phase2)
			if err := load(p, c); err != nil {
				return nil, fmt.Errorf("%s: %w", p, err)
			}
			out = append(out, c)
		}
		return out, nil
	}
	ops := func(path string) ([]op, error) {
		b, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		return decode(b)
	}
	switch args[0] {
	case "compile":
		list, err := ops(a[0])
		if err != nil {
			return err
		}
		ccs, err := compile(list, recordLanes, true)
		if err == nil {
			err = oneCommitment(ccs, true)
		}
		if err != nil {
			return err
		}
		if err := save(a[1], ccs); err != nil {
			return err
		}
		fmt.Fprintf(os.Stderr, "%d constraints, %d wires\n", ccs.GetNbConstraints(), ccs.GetNbInternalVariables()+ccs.GetNbPublicVariables()+ccs.GetNbSecretVariables())
		h, err := fileHash(a[1])
		fmt.Fprintln(out, h)
		return err
	case "setup":
		ccs, err := circuit()
		if err != nil {
			return err
		}
		pk, vk, err := groth16.Setup(ccs)
		if err != nil {
			return err
		}
		if err := save(a[1], writeFunc(pk.WriteRawTo)); err != nil {
			return err
		}
		return save(a[2], writeFunc(vk.WriteRawTo))
	case "p2-init":
		ccs, srs, err := phase1()
		if err != nil {
			return err
		}
		var p mpcsetup.Phase2
		p.Initialize(ccs, srs)
		return save(a[2], &p)
	case "p2-contribute":
		var p mpcsetup.Phase2
		if err := load(a[0], &p); err != nil {
			return err
		}
		p.Contribute()
		if err := save(a[1], &p); err != nil {
			return err
		}
		h, err := fileHash(a[1])
		fmt.Fprintln(out, h)
		return err
	case "p2-verify":
		ccs, srs, err := phase1()
		if err != nil {
			return err
		}
		cc, err := contributions(a[2:])
		if err != nil {
			return err
		}
		prev := new(mpcsetup.Phase2)
		prev.Initialize(ccs, srs)
		for i, next := range cc {
			if err := prev.Verify(next); err != nil {
				return fmt.Errorf("%s: %w", a[2+i], err)
			}
			prev = next
		}
		return nil
	case "p2-final":
		ccs, srs, err := phase1()
		if err != nil {
			return err
		}
		beacon, err := hex.DecodeString(a[2])
		if err != nil {
			return fmt.Errorf("the beacon: %w", err)
		}
		cc, err := contributions(a[5:])
		if err != nil {
			return err
		}
		pk, vk, err := mpcsetup.VerifyPhase2(ccs, srs, beacon, cc...)
		if err != nil {
			return err
		}
		if err := save(a[3], writeFunc(pk.WriteRawTo)); err != nil {
			return err
		}
		return save(a[4], writeFunc(vk.WriteRawTo))
	case "prove", "wait":
		ccs, err := circuit()
		if err == nil {
			err = oneCommitment(ccs, true)
		}
		if err != nil {
			return err
		}
		pk := groth16.NewProvingKey(ecc.BN254)
		if err := load(a[1], readFunc(pk.UnsafeReadFrom)); err != nil {
			return err
		}
		if args[0] == "wait" {
			if err := ready(in); err != nil {
				return err
			}
		}
		var data, record []uint64
		for i, p := range []*[]uint64{&data, &record} {
			b, err := os.ReadFile(a[2+i])
			if err == nil {
				*p, err = lanes(b)
			}
			if err != nil {
				return err
			}
		}
		proof, d, err := prove(ccs, pk, data, record)
		if err != nil {
			return err
		}
		b, err := proofBytes(proof)
		if err != nil {
			return err
		}
		fmt.Fprintf(out, "0x%064x\n", d)
		return os.WriteFile(a[4], b, 0o644)
	case "export":
		vk := new(bn254.VerifyingKey)
		if err := load(a[0], vk); err != nil {
			return err
		}
		words, err := vkWords(vk)
		if err != nil {
			return err
		}
		// One JSON object, each value 0x and lowercase hex (docs/tools.md §11): vk, Key.vk's 28 words, 32 bytes
		// each, in vkWords's order; circuit and proving_key, the SHA-256 of the circuit's file and of the proving
		// key's.
		var e struct {
			VK         []string `json:"vk"`
			Circuit    string   `json:"circuit"`
			ProvingKey string   `json:"proving_key"`
		}
		for i := 0; i < len(words); i += 32 {
			e.VK = append(e.VK, "0x"+hex.EncodeToString(words[i:i+32]))
		}
		if e.Circuit, err = fileHash(a[1]); err != nil {
			return err
		}
		if e.ProvingKey, err = fileHash(a[2]); err != nil {
			return err
		}
		j, err := json.MarshalIndent(e, "", "  ")
		fmt.Fprintln(out, string(j))
		return err
	}
	return nil
}
