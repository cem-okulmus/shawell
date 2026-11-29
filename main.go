// Command shawell validates RDF data against SHACL shapes, with recursive shapes evaluated under the well-founded,
// stable or supported model semantics. The implementation is in internal/shawell; see README.md for usage.
package main

import "github.com/cem-okulmus/shawell/internal/shawell"

func main() {
	shawell.Main()
}
