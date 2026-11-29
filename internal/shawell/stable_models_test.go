package shawell

import (
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"testing"

	rdf "github.com/cem-okulmus/rdf2go-1"
)

// Appendix B of docs/stable_semantics_plan.md as a table test, together with edge cases of the cautious rework and of
// phase 4, and the positive-loop cases of section 5 of docs/supported_semantics_plan.md. Each case gives the expected
// status and validation report under well-founded semantics and in the four 2-valued modes. Under well-founded an
// undefined target counts as a violation, so a case whose target is undefined is invalid. Every document here is
// recursive, so the 2-valued modes go through the clingo calls of answerShacl, and the stable verdicts are those of
// the "Stable models", "Brave" and "Cautious" columns of Appendix B.
//
// Supported and stable models differ only through positive loops of the ground program. A case without one gives
// no supported expectations: they are then those of stable. The sx cases have positive loops and give their own.
//
// A report is written as the sorted results "Shape@node", one per result, separated by spaces; "" is the empty
// report. Where several models can decide the verdict, the report depends on which one clingo returns (phase 4,
// step 5), so the expectation lists the possible reports separated by "|".
//
// The data goes into its own named graph and the shapes are parsed separately (validateSeparateGraphs), so the
// domain of the stable modes is the data's nodes plus the constants of the shapes. This does not cover the removal
// of the shapes graph from the data under --dataIncluded, which happens in main.

const stableModelsPrefixes = `@prefix : <http://example.org/> .
@prefix sh: <http://www.w3.org/ns/shacl#> .
`

// stableModelsData is the data of every Appendix B case except cx7.
const stableModelsData = `:a :q :b .`

// stableModelsExpectation is the expected outcome of a case in one mode.
type stableModelsExpectation struct {
	status ValidationStatus
	report string
}

type stableModelsCase struct {
	name     string
	data     string
	shapes   string
	wf       stableModelsExpectation
	brave    stableModelsExpectation
	cautious stableModelsExpectation

	// nil if the ground program has no positive loop, so that supported equals stable
	supportedBrave, supportedCautious *stableModelsExpectation
}

// modes returns the semantics to run a case in, each with its expected outcome.
func (c stableModelsCase) modes() []stableModelsMode {
	supBrave, supCautious := c.brave, c.cautious
	if c.supportedBrave != nil {
		supBrave = *c.supportedBrave
	}
	if c.supportedCautious != nil {
		supCautious = *c.supportedCautious
	}
	return []stableModelsMode{
		{WellFounded{}, c.wf},
		{StableBrave{}, c.brave},
		{StableCautious{}, c.cautious},
		{SupportedBrave{}, supBrave},
		{SupportedCautious{}, supCautious},
	}
}

type stableModelsMode struct {
	semantics Semantics
	want      stableModelsExpectation
}

var stableModelsCases = []stableModelsCase{
	{
		// the no-model report lists the target of :S, though :S holds there: the odd loop is elsewhere
		name: "cx1 odd loop on an unrelated, untargeted shape",
		data: stableModelsData,
		shapes: `:S a sh:NodeShape ; sh:targetNode :a .
:U a sh:NodeShape ; sh:not :U .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{NoModel, "S@a"},
		cautious: stableModelsExpectation{NoModel, "S@a"},
	},
	{
		name:     "cx2 fine at the target, odd loop at an untargeted node",
		data:     stableModelsData,
		shapes:   `:U a sh:NodeShape ; sh:targetNode :a ; sh:or ( [ sh:hasValue :a ] [ sh:not :U ] ) .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{NoModel, "U@a"},
		cautious: stableModelsExpectation{NoModel, "U@a"},
	},
	{
		// every counter-model fails :A at :a; the models differ only at :b, which is no target
		name: "cx3 even loop, one target",
		data: stableModelsData,
		shapes: `:A a sh:NodeShape ; sh:targetNode :a ; sh:not :B .
:B a sh:NodeShape ; sh:not :A .`,
		wf:       stableModelsExpectation{Invalid, "A@a"},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Invalid, "A@a"},
	},
	{
		name: "cx4 true in every model by case split",
		data: stableModelsData,
		shapes: `:A a sh:NodeShape ; sh:not :B .
:B a sh:NodeShape ; sh:not :A .
:S a sh:NodeShape ; sh:targetNode :a ; sh:or ( :A :B ) .`,
		wf:       stableModelsExpectation{Invalid, "S@a"},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},
	{
		// every model fails exactly one of the two targets, so both reports list one of them
		name: "cx5 each target brave individually, not jointly",
		data: stableModelsData,
		shapes: `:A a sh:NodeShape ; sh:targetNode :a ; sh:not :B .
:B a sh:NodeShape ; sh:targetNode :a ; sh:not :A .`,
		wf:       stableModelsExpectation{Invalid, "A@a B@a"},
		brave:    stableModelsExpectation{Invalid, "A@a|B@a"},
		cautious: stableModelsExpectation{Invalid, "A@a|B@a"},
	},
	{
		name: "cx6 odd loop acting as a constraint",
		data: stableModelsData,
		shapes: `:A a sh:NodeShape ; sh:not :B .
:B a sh:NodeShape ; sh:targetNode :a ; sh:not :A .
:K a sh:NodeShape ; sh:or ( [ sh:not :K ] [ sh:not :A ] ) .`,
		wf:       stableModelsExpectation{Invalid, "B@a"},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},
	{
		name:     "cx7 odd loop only at nodes without :p",
		data:     `:a :p :a .`,
		shapes:   `:U a sh:NodeShape ; sh:targetNode :a ; sh:or ( [ sh:path :p ; sh:minCount 1 ] [ sh:not :U ] ) .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},
	{
		// :C has no targets of its own, so the no-model report lists only the target of :U
		name: "cx8 odd loop only at a constant in no data triple",
		data: stableModelsData,
		shapes: `:U a sh:NodeShape ; sh:targetNode :a ; sh:or ( [ sh:hasValue :a ] [ sh:hasValue :b ] [ sh:not :U ] ) .
:C a sh:NodeShape ; sh:hasValue :z .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{NoModel, "U@a"},
		cautious: stableModelsExpectation{NoModel, "U@a"},
	},

	// Edge cases of the cautious rework: without targets nothing can fail, so a document with a stable model
	// is valid in both stable modes. Brave call 1 is then the plain program, and cautious skips call 1.
	{
		name:     "no data, so the domain target is empty and no shape has targets",
		data:     ``,
		shapes:   `:S a sh:NodeShape ; sh:property [ sh:path :p ; sh:node :S ] .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},
	{
		name:     "deactivated node shape, its property shape stays active",
		data:     `:a :p :a .`,
		shapes:   `:S a sh:NodeShape ; sh:deactivated true ; sh:targetNode :a ; sh:property [ sh:path :p ; sh:node :S ] .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},
	{
		name:     "no active shape at all",
		data:     `:a :p :a .`,
		shapes:   `:S a sh:NodeShape ; sh:deactivated true ; sh:targetNode :a ; sh:not :S .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{Valid, ""},
		cautious: stableModelsExpectation{Valid, ""},
	},

	// Edge cases of the no-model report (phase 4, steps 3 and 4).
	{
		name: "no model, a shape with two targets",
		data: stableModelsData,
		shapes: `:S a sh:NodeShape ; sh:targetNode :a, :b .
:U a sh:NodeShape ; sh:not :U .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{NoModel, "S@a S@b"},
		cautious: stableModelsExpectation{NoModel, "S@a S@b"},
	},
	{
		// an empty report that does not conform; the mismatch guard must not fire
		name:     "no model and no targets",
		data:     `:x :y :x .`,
		shapes:   `:U a sh:NodeShape ; sh:not :U .`,
		wf:       stableModelsExpectation{Valid, ""},
		brave:    stableModelsExpectation{NoModel, ""},
		cautious: stableModelsExpectation{NoModel, ""},
	},

	// Positive loops (section 5 of docs/supported_semantics_plan.md). The data :a :p :a makes the domain {:a}. A
	// failing property shape is reported with itself, a blank node "_", as source shape.
	{
		// supported models {} and {S(a), P(a)}; the only stable model is {}
		name:              "sx1 positive self-loop at the target",
		data:              `:a :p :a .`,
		shapes:            `:S a sh:NodeShape ; sh:targetNode :a ; sh:property [ sh:path :p ; sh:node :S ] .`,
		wf:                stableModelsExpectation{Invalid, "_@a"},
		brave:             stableModelsExpectation{Invalid, "_@a"},
		cautious:          stableModelsExpectation{Invalid, "_@a"},
		supportedBrave:    &stableModelsExpectation{Valid, ""},
		supportedCautious: &stableModelsExpectation{Invalid, "_@a"},
	},
	{
		// no stable model: A(a) is unfounded, so K(a) is an odd loop; one supported model {A(a), P(a), K(a)}
		name: "sx2 a positive loop is the only way out of an odd loop",
		data: `:a :p :a .`,
		shapes: `:A a sh:NodeShape ; sh:targetNode :a ; sh:property [ sh:path :p ; sh:node :A ] .
:K a sh:NodeShape ; sh:or ( [ sh:not :K ] :A ) .`,
		wf:                stableModelsExpectation{Invalid, "_@a"},
		brave:             stableModelsExpectation{NoModel, "A@a"},
		cautious:          stableModelsExpectation{NoModel, "A@a"},
		supportedBrave:    &stableModelsExpectation{Valid, ""},
		supportedCautious: &stableModelsExpectation{Valid, ""},
	},
	{
		// stable model {S(a)}; supported models {S(a)} and {B(a), P(a)}
		name: "sx3 the unfounded model of an untargeted shape breaks cautious",
		data: `:a :p :a .`,
		shapes: `:S a sh:NodeShape ; sh:targetNode :a ; sh:not :B .
:B a sh:NodeShape ; sh:property [ sh:path :p ; sh:node :B ] .`,
		wf:                stableModelsExpectation{Valid, ""},
		brave:             stableModelsExpectation{Valid, ""},
		cautious:          stableModelsExpectation{Valid, ""},
		supportedBrave:    &stableModelsExpectation{Valid, ""},
		supportedCautious: &stableModelsExpectation{Invalid, "S@a"},
	},

	// Known bug AB: TableToLP gave a property shape the rule P(x) :- P(x) next to its value check. Here the value
	// check of P at :a needs S at :b, which fails sh:in, so P and S fail at :a in every semantics. The extra rule
	// let the supported modes guess P(a) true.
	{
		name:     "AB property shape whose value check fails",
		data:     `:a :p :b .`,
		shapes:   `:S a sh:NodeShape ; sh:targetNode :a ; sh:in ( :a ) ; sh:property [ sh:path :p ; sh:node :S ] .`,
		wf:       stableModelsExpectation{Invalid, "_@a"},
		brave:    stableModelsExpectation{Invalid, "_@a"},
		cautious: stableModelsExpectation{Invalid, "_@a"},
	},
}

// describeReport writes the results of a report as sorted "Shape@node" entries, with the example namespace
// removed, separated by spaces. A blank source shape, whose label depends on the parser, is written "_".
func describeReport(report *ValidationReport) string {
	var results []string
	for _, r := range report.results {
		shape := strings.TrimPrefix(r.sourceShape.RawValue(), "http://example.org/")
		switch r.sourceShape.(type) {
		case rdf.BlankNode, *rdf.BlankNode:
			shape = "_"
		}
		node := strings.TrimPrefix(r.focusNode.RawValue(), "http://example.org/")
		results = append(results, shape+"@"+node)
	}
	slices.Sort(results)
	return strings.Join(results, " ")
}

// checkStableModelsReport compares a report under the given semantics with the expected outcome. Besides status
// and results, it checks that the report conforms exactly when the status is valid, and that the results of a
// no-model or unknown report, and only those, carry shawell's own constraint components, with a message that
// names the semantics.
func checkStableModelsReport(t *testing.T, report *ValidationReport, semantics Semantics, want stableModelsExpectation) {
	t.Helper()
	if report.status != want.status {
		t.Errorf("got status %v, want %v", report.status, want.status)
	}
	if report.conforms != (want.status == Valid) {
		t.Errorf("conforms is %v with status %v", report.conforms, report.status)
	}
	if got := describeReport(report); !slices.Contains(strings.Split(want.report, "|"), got) {
		t.Errorf("got report %q, want %q", got, want.report)
	}

	var wantComponent string
	switch want.status {
	case NoModel:
		wantComponent = _shawell + "NoModelConstraintComponent"
	case Unknown:
		wantComponent = _shawell + "UnknownModelConstraintComponent"
	}
	for _, r := range report.results {
		component := r.sourceConstraintComponent.RawValue()
		if wantComponent != "" && component != wantComponent {
			t.Errorf("result %v has component %s, want %s", r.focusNode, component, wantComponent)
		}
		if wantComponent == "" && strings.HasPrefix(component, _shawell) {
			t.Errorf("result %v has component %s, which is only for reports without a model", r.focusNode, component)
		}
		// the message of a no-model or unknown result names the semantics, since the reason differs between them
		if message := r.message["en"]; wantComponent != "" && (message == nil || !strings.Contains(message.RawValue(), semantics.String())) {
			t.Errorf("result %v has message %v, which does not name %s", r.focusNode, message, semantics)
		}
	}
}

func TestStableModels(t *testing.T) {
	runStableModelsCases(t, startTestOxigraph(t))
}

// TestStableModelsGraphDB runs the cases of TestStableModels on GraphDB, so that the reports of the 2-valued modes
// are checked on an endpoint other than Oxigraph. It skips if GraphDB is not running (see startTestGraphDB).
func TestStableModelsGraphDB(t *testing.T) {
	runStableModelsCases(t, startTestGraphDB(t))
}

func runStableModelsCases(t *testing.T, ep *SparqlEndpoint) {
	cmd, err := findClingo("")
	if err != nil {
		t.Skip("clingo not available:", err)
	}
	clingoCmd = cmd

	for _, c := range stableModelsCases {
		for _, mode := range c.modes() {
			t.Run(c.name+"/"+mode.semantics.String(), func(t *testing.T) {
				// a panic, such as the mismatch guard, fails this case only instead of the whole test binary
				defer func() {
					if r := recover(); r != nil {
						t.Errorf("panic: %v", r)
					}
				}()
				report := validateSeparateGraphs(t, ep, "stablemodels", stableModelsPrefixes+c.data,
					stableModelsPrefixes+c.shapes, config{silent: true, semantics: mode.semantics})
				checkStableModelsReport(t, report, mode.semantics, mode.want)
			})
		}
	}
}

// clingoUnknownOutput is what clingo 5.8.0 prints when --time-limit interrupts it before it finds a model.
const clingoUnknownOutput = `clingo version 5.8.0
Reading from stdin
Solving...
*** Info : (clingo): INTERRUPTED by signal!
UNKNOWN

TIME LIMIT   : 1
Models       : 0+
Calls        : 1
Time         : 1.000s (Solving: 1.00s 1st Model: 0.00s Unsat: 0.00s)
CPU Time     : 0.999s
`

// TestStableModelsUnknownReport runs cx5 with a fake clingo that always answers UNKNOWN, as an interrupted run
// does. All four 2-valued modes then report unknown, with one result per target (phase 4, step 3).
func TestStableModelsUnknownReport(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the fake clingo is a shell script")
	}
	ep := startTestOxigraph(t)

	dir := t.TempDir()
	output := filepath.Join(dir, "unknown.out")
	if err := os.WriteFile(output, []byte(clingoUnknownOutput), 0o644); err != nil {
		t.Fatal(err)
	}
	fake := filepath.Join(dir, "clingo")
	script := "#!/bin/sh\ncat >/dev/null\ncat '" + output + "'\nexit 1\n" // clingo exits with 1 when interrupted
	if err := os.WriteFile(fake, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	oldCmd := clingoCmd
	defer func() { clingoCmd = oldCmd }()
	clingoCmd = []string{fake}

	cx5 := stableModelsCases[slices.IndexFunc(stableModelsCases, func(c stableModelsCase) bool {
		return strings.HasPrefix(c.name, "cx5 ")
	})]
	for _, semantics := range []Semantics{StableBrave{}, StableCautious{}, SupportedBrave{}, SupportedCautious{}} {
		t.Run(semantics.String(), func(t *testing.T) {
			report := validateSeparateGraphs(t, ep, "stablemodels", stableModelsPrefixes+cx5.data,
				stableModelsPrefixes+cx5.shapes, config{silent: true, semantics: semantics})
			checkStableModelsReport(t, report, semantics, stableModelsExpectation{Unknown, "A@a B@a"})
		})
	}
}

// stableModelsVerdictLine is a line of the "Expected verdicts" header of a file in resources/stable_models.
var stableModelsVerdictLine = regexp.MustCompile(`(?m)^#\s+([a-z-]+)\s+(valid|invalid|no model|unknown) \((\d)\)$`)

// TestStableModelsFiles checks that resources/stable_models/cxN.ttl and sxN.ttl, the Appendix B cases and the
// positive-loop cases as single documents for the command line (data and shapes together, for --dataIncluded),
// hold the same triples as the case of TestStableModels with that name, and that every such case has its file.
// It also checks the expected verdicts and exit codes in the file's header against the case.
func TestStableModelsFiles(t *testing.T) {
	verdicts := map[ValidationStatus]string{Valid: "valid", Invalid: "invalid", NoModel: "no model", Unknown: "unknown"}
	exitCodes := map[ValidationStatus]string{Valid: "0", Invalid: "3", NoModel: "4", Unknown: "5"}
	for _, c := range stableModelsCases {
		name, _, _ := strings.Cut(c.name, " ")
		if !strings.HasPrefix(name, "cx") && !strings.HasPrefix(name, "sx") {
			continue
		}
		t.Run(name, func(t *testing.T) {
			file, err := os.ReadFile(filepath.Join("resources", "stable_models", name+".ttl"))
			if err != nil {
				t.Fatal(err)
			}
			want := stableModelsPrefixes + c.data + "\n" + c.shapes
			if !rdfTurtleIsomorphic(string(file), want) {
				t.Errorf("the file differs from the test case; the test case is:\n%s", want)
			}

			header := map[string][]string{}
			for _, m := range stableModelsVerdictLine.FindAllStringSubmatch(string(file), -1) {
				header[m[1]] = m[2:]
			}
			modes := c.modes()
			if len(header) != len(modes) {
				t.Errorf("the header gives verdicts for %d semantics, want %d", len(header), len(modes))
			}
			for _, mode := range modes {
				wantLine := []string{verdicts[mode.want.status], exitCodes[mode.want.status]}
				if got := header[mode.semantics.String()]; !slices.Equal(got, wantLine) {
					t.Errorf("the header gives %s %v, want %v", mode.semantics, got, wantLine)
				}
			}
		})
	}
}
