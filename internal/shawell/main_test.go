package shawell

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

// TestMain runs the tests from the repository root, where shawell itself runs from: the tests and the code they
// call use paths relative to it, such as resources/, bin/dlv, bin/oxigraph and bin/clingo-venv. The root is the
// nearest directory upwards that holds go.mod, rather than a fixed "../..", because some tests re-run the test
// binary as a subprocess, which starts in the root already.
func TestMain(m *testing.M) {
	root, err := repositoryRoot()
	if err == nil {
		err = os.Chdir(root)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "cannot change to the repository root:", err)
		os.Exit(1)
	}
	os.Exit(m.Run())
}

func repositoryRoot() (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", fmt.Errorf("no go.mod above the working directory")
		}
		dir = parent
	}
}
