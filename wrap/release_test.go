package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime/debug"
	"testing"
	"time"
)

// The release check of the wrap step's circuit: the circuit wrap/verifier.json names, beside the key set up over it,
// is the one its op list compiles to (docs/tools.md §11). The Rust test a_final_proof_wraps holds the op list the code
// makes, the w.ops it writes, to the SHA-256 it names (crates/recursion/tests/wrap.rs), releaseOps; this test reads
// such a list as compile reads it, holds it to releaseOps, compiles it with the wrap CLI built here as the release
// builds it, and holds the circuit file's SHA-256 to verifier.json's circuit. So the code, its op list and the circuit
// the key names are tied by tests. The CLI compiles it, not this test binary: a circuit's file names each hint it
// calls by its function's package path, main in the CLI and this package's path in a test binary (circuitHints), so
// the test binary's file is another.
//
// Skipped unless APOGEE_WRAP_RELEASE_OPS names the op list's file. Heavy: the compile is the release's, measured in
// docs/tools.md §11's table, so it runs on the dev server, with go test -timeout 0.
const releaseOpsEnv = "APOGEE_WRAP_RELEASE_OPS"

// releaseOps is the SHA-256 of the release's op list, the one a_final_proof_wraps names.
const releaseOps = "0xdd99b739ea9943326800f3edc33456415f2148a546d29c824f68e880a8832e04"

func TestReleaseCircuit(t *testing.T) {
	path := os.Getenv(releaseOpsEnv)
	if path == "" {
		t.Skipf("%s names no op list's file", releaseOpsEnv)
	}
	b, err := os.ReadFile("verifier.json")
	if err != nil {
		t.Fatal(err)
	}
	var key struct {
		Circuit string `json:"circuit"`
	}
	if err := json.Unmarshal(b, &key); err != nil || len(key.Circuit) != 66 {
		t.Fatalf("verifier.json names no circuit's SHA-256: %q, %v", key.Circuit, err)
	}
	if h := cliCircuit(t, path, releaseOps); !sameSHA(h, key.Circuit) {
		t.Fatalf("%s compiles to a circuit of SHA-256 %s, not verifier.json's %s", path, h, key.Circuit)
	}
}

// cliCircuit is the SHA-256 of the circuit the op list at path compiles to: the list read as compile reads it, its op
// count and SHA-256 logged, the SHA-256 held to list's, and the list let go, then compiled by the wrap CLI built here
// as docs/tools.md §11's first step builds it, static and without its paths, the circuit's file hashed again beside
// the hash the CLI prints.
func cliCircuit(t *testing.T, path, list string) string {
	t.Helper()
	start := time.Now()
	n, sum := listOf(t, path)
	debug.FreeOSMemory()
	t.Logf("list      %s  %s: SHA-256 %s, %d ops", secs(time.Since(start)), path, sum, n)
	if !sameSHA(sum, list) {
		t.Fatalf("%s has SHA-256 %s, not the release's op list's, %s", path, sum, list)
	}
	gobin, err := exec.LookPath("go")
	if err != nil {
		t.Fatal("no go command to build the wrap CLI with")
	}
	dir := t.TempDir()
	bin, circuit := filepath.Join(dir, "wrap"), filepath.Join(dir, "w.circuit")
	build := exec.Command(gobin, "build", "-trimpath", "-buildvcs=false", "-o", bin, ".")
	build.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("go build: %v\n%s", err, out)
	}
	start = time.Now()
	printed, err := cliCompile(bin, path, circuit)
	if err != nil {
		t.Fatal(err)
	}
	h, err := fileHash(circuit)
	if err != nil {
		t.Fatal(err)
	}
	if !sameSHA(h, printed) {
		t.Fatalf("the circuit's file hashes to %s, the CLI printed %s", h, printed)
	}
	t.Logf("compiled  %s  wrap compile %s: SHA-256 %s", secs(time.Since(start)), path, h)
	return h
}

// listOf is the op count of the list at path, decoded as compile decodes it, and the file's SHA-256.
func listOf(t *testing.T, path string) (int, string) {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	list, err := decode(b)
	if err != nil {
		t.Fatalf("%s: %v", path, err)
	}
	sum := sha256.Sum256(b)
	return len(list), "0x" + hex.EncodeToString(sum[:])
}
