package shawell

import (
	"io"
	"os"
	"strings"
	"testing"

	rdf "github.com/cem-okulmus/rdf2go-1"
)

// Tests R6.3 of docs/rules_integration_plan.md: the rule language of rulesyntax.go, and bindShapes.

const ruleNS = "http://example.com/"

var rulePrefixes = "PREFIX ex: <" + ruleNS + ">\nPREFIX rdf: <" + _rdf + ">\nPREFIX xsd: <" + _xsd + ">\n"

// parseRules parses rules under the prefixes ex:, rdf: and xsd:.
func parseRules(t *testing.T, rules string) Program {
	t.Helper()
	var p Program
	var err error
	if e := noPanic(func() { p, _, err = ParseRuleSet(rulePrefixes + rules) }); e != nil {
		t.Fatalf("parsing %q panics: %v", rules, e)
	}
	if err != nil {
		t.Fatalf("cannot parse %q: %v", rules, err)
	}
	return p
}

// parseOneRule parses a text that holds exactly one rule.
func parseOneRule(t *testing.T, rule string) Rule {
	t.Helper()
	p := parseRules(t, rule)
	if len(p.Rules) != 1 {
		t.Fatalf("expected 1 rule from %q, got %d", rule, len(p.Rules))
	}
	return p.Rules[0]
}

// parseError parses rules that must be refused with an error, and returns its message.
func parseError(t *testing.T, rules string) string {
	t.Helper()
	var err error
	if p := noPanic(func() { _, _, err = ParseRuleSet(rulePrefixes + rules) }); p != nil {
		t.Errorf("%q panics instead of returning an error: %v", rules, p)
		return ""
	}
	if err == nil {
		t.Errorf("%q was accepted, expected an error", rules)
		return ""
	}
	return err.Error()
}

func exTerm(name string) RuleTerm { return constTerm(rdf.Resource{URI: ruleNS + name}) }

// endpointTerm is the term that the result parser builds for a binding. A constant of a rule only matches the
// data if it is the same Go value, because renameMap is keyed by rdf.Term (A6).
func endpointTerm(t *testing.T, kind, value, lang, datatype string) RuleTerm {
	t.Helper()
	term, err := termFromBinding(kind, value, lang, datatype)
	if err != nil {
		t.Fatal(err)
	}
	return constTerm(term)
}

// captureOutput returns what f writes to stdout and stderr.
func captureOutput(t *testing.T, f func()) string {
	t.Helper()
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	stdout, stderr := os.Stdout, os.Stderr
	os.Stdout, os.Stderr = w, w
	func() {
		defer func() { os.Stdout, os.Stderr = stdout, stderr; w.Close() }()
		f()
	}()
	out, err := io.ReadAll(r)
	if err != nil {
		t.Fatal(err)
	}
	return string(out)
}

// TestParseTerms checks every kind of term in object position against the term the endpoint's result parser
// builds for the same RDF term. The comparison is ==, as in renameMap.
func TestParseTerms(t *testing.T) {
	for _, c := range []struct {
		text string
		want RuleTerm
	}{
		{`ex:a`, endpointTerm(t, "uri", ruleNS+"a", "", "")},
		{`<http://example.com/a>`, endpointTerm(t, "uri", ruleNS+"a", "", "")},
		{`"passed"`, endpointTerm(t, "literal", "passed", "", "")},
		{`"passed"^^xsd:string`, endpointTerm(t, "literal", "passed", "", _xsd+"string")},
		{`"42"^^xsd:integer`, endpointTerm(t, "literal", "42", "", _xsd+"integer")},
		{`"42"^^<` + _xsd + `integer>`, endpointTerm(t, "literal", "42", "", _xsd+"integer")},
		{`"hello"@en`, endpointTerm(t, "literal", "hello", "en", "")},
		{`"say \"hi\"\n"`, endpointTerm(t, "literal", "say \"hi\"\n", "", "")},
		{`"http://example.com/a"`, endpointTerm(t, "literal", ruleNS+"a", "", "")}, // not the IRI
		{`42`, endpointTerm(t, "literal", "42", "", _xsd+"integer")},
		{`-7`, endpointTerm(t, "literal", "-7", "", _xsd+"integer")},
		{`3.5`, endpointTerm(t, "literal", "3.5", "", _xsd+"decimal")},
		{`true`, endpointTerm(t, "literal", "true", "", _xsd+"boolean")},
	} {
		t.Run(c.text, func(t *testing.T) {
			r := parseOneRule(t, "(ex:s ex:p "+c.text+") .")
			if got := r.Head.Args[1]; got != c.want {
				t.Errorf("got  %#v\nwant %#v", got, c.want)
			}
		})
	}
}

// TestParseAtoms checks the shape of the atoms: a triple is stored as p with [s, o], a general atom as written.
func TestParseAtoms(t *testing.T) {
	r := parseOneRule(t, `(?x ex:p ?y) :- (?y ex:q ex:a), ex:check(?x, ?y, ex:b), ex:flag(), NOT { (?x ex:r ?y), ex:g(?x) }, ?x != ?y, ?x = ex:c .`)

	x, y := varTerm("V_x"), varTerm("V_y")
	want := Rule{
		Head: &RuleAtom{Kind: AtomTriple, Pred: exTerm("p"), Args: []RuleTerm{x, y}},
		Body: RuleBody{
			Atoms: []RuleAtom{
				{Kind: AtomTriple, Pred: exTerm("q"), Args: []RuleTerm{y, exTerm("a")}},
				{Kind: AtomGeneral, Pred: exTerm("check"), Args: []RuleTerm{x, y, exTerm("b")}},
				{Kind: AtomGeneral, Pred: exTerm("flag")},
			},
			NegatedAtoms: []RuleAtom{
				{Kind: AtomTriple, Pred: exTerm("r"), Args: []RuleTerm{x, y}},
				{Kind: AtomGeneral, Pred: exTerm("g"), Args: []RuleTerm{x}},
			},
			Comparisons: []RuleComparison{
				{Left: x, Op: CompNotEqual, Right: y},
				{Left: x, Op: CompEqual, Right: exTerm("c")},
			},
		},
	}

	sameAtom := func(where string, got, want RuleAtom) {
		same := got.Kind == want.Kind && got.Pred == want.Pred && len(got.Args) == len(want.Args)
		for i := 0; same && i < len(want.Args); i++ {
			same = got.Args[i] == want.Args[i]
		}
		if !same {
			t.Errorf("%s:\ngot  %#v\nwant %#v", where, got, want)
		}
	}
	sameAtoms := func(where string, got, want []RuleAtom) {
		if len(got) != len(want) {
			t.Errorf("%s: got %d atoms, want %d", where, len(got), len(want))
			return
		}
		for i := range want {
			sameAtom(where, got[i], want[i])
		}
	}
	sameAtom("head", *r.Head, *want.Head)
	sameAtoms("body", r.Body.Atoms, want.Body.Atoms)
	sameAtoms("negated", r.Body.NegatedAtoms, want.Body.NegatedAtoms)
	if len(r.Body.Comparisons) != 2 || r.Body.Comparisons[0] != want.Body.Comparisons[0] ||
		r.Body.Comparisons[1] != want.Body.Comparisons[1] {
		t.Errorf("comparisons:\ngot  %#v\nwant %#v", r.Body.Comparisons, want.Body.Comparisons)
	}
}

// TestParseTypeShorthand covers the exception to decision 8.3: as the predicate of a triple, a is rdf:type. It needs
// no rdf: prefix, and Notation prints the full IRI.
func TestParseTypeShorthand(t *testing.T) {
	const prefix = "PREFIX ex: <" + ruleNS + ">\n"
	short, _, err := ParseRuleSet(prefix + `(?x a ex:C) :- (?x a ex:D), NOT { (?x a ex:E) } . ex:a a ex:C .`)
	if err != nil {
		t.Fatal(err)
	}
	long, _, err := ParseRuleSet(prefix + strings.ReplaceAll(
		`(?x TYPE ex:C) :- (?x TYPE ex:D), NOT { (?x TYPE ex:E) } . ex:a TYPE ex:C .`, "TYPE", "<"+_rdf+"type>"))
	if err != nil {
		t.Fatal(err)
	}
	if got, want := short.Notation(), long.Notation(); got != want {
		t.Errorf("got\n%s\nwant\n%s", got, want)
	}
	if got, want := short.Rules[0].Head.Pred, constTerm(rdf.Resource{URI: _rdf + "type"}); got != want {
		t.Errorf("the predicate is %#v, want %#v", got, want)
	}
}

// ?passed and "passed" shared one code in shawellRules, so one of them turned into the other (plan 3.3).
func TestParseVariableAndLiteral(t *testing.T) {
	r := parseOneRule(t, `(?passed ex:p "passed") :- (?passed ex:grade "passed") .`)
	if s, o := r.Head.Args[0], r.Head.Args[1]; s.Kind != TermVariable || o.Kind != TermConstant {
		t.Errorf("expected a variable and a constant, got %#v and %#v", s, o)
	}
}

// TestParseRuleSets ports the ParseRuleSet tests of shawellRules: number of rules, prefixes, strata.
func TestParseRuleSets(t *testing.T) {
	for _, c := range []struct {
		name     string
		text     string
		prefixes map[string]string
		strata   []int // one per rule
	}{
		{"empty", ``, nil, nil},
		{"only comments", "# a\n// b\n% c\n", nil, nil},
		{"only prefixes", "PREFIX ex: <http://example.com/>\nprefix rdf: <" + _rdf + ">",
			map[string]string{"ex:": ruleNS, "rdf:": _rdf}, nil},
		{"default prefix", "PREFIX : <http://example.com/>\n(?x :p ?y) :- (?x :q ?y) .",
			map[string]string{":": ruleNS}, []int{0}},
		{"comments between rules",
			"# a\nPREFIX ex: <http://example.com/>\n// b\n(ex:a ex:p ex:b) .\n% c\n(?a ex:q ?b) :- (?a ex:r ?b) .",
			map[string]string{"ex:": ruleNS}, []int{0, 0}},
		{"strata", "PREFIX ex: <http://example.com/>\n[1] (?x ex:p ?y) :- (?x ex:q ?y) .\n(ex:a ex:p ex:b) .\n[12] ex:g(?x) :- ex:h(?x) .",
			map[string]string{"ex:": ruleNS}, []int{1, 0, 12}},
		{"no space before the final dot", "PREFIX ex: <http://example.com/>\n(?x ex:p ?y) :- (?x ex:q ?y), ?y != ex:b.\n(?x ex:p ?y) :- (?x ex:q ?y), ?y != 4.",
			map[string]string{"ex:": ruleNS}, []int{0, 0}},
	} {
		t.Run(c.name, func(t *testing.T) {
			p, prefixes, err := ParseRuleSet(c.text)
			if err != nil {
				t.Fatal(err)
			}
			if len(prefixes) != len(c.prefixes) {
				t.Errorf("got prefixes %v, want %v", prefixes, c.prefixes)
			}
			for k, v := range c.prefixes {
				if prefixes[k] != v {
					t.Errorf("prefix %s is %q, want %q", k, prefixes[k], v)
				}
			}
			if len(p.Rules) != len(c.strata) {
				t.Fatalf("got %d rules, want %d", len(p.Rules), len(c.strata))
			}
			for i, n := range c.strata {
				if p.Rules[i].Stratum != n {
					t.Errorf("rule %d has stratum %d, want %d", i+1, p.Rules[i].Stratum, n)
				}
			}
		})
	}
}

// TestParseErrors lists rule sets that the parser must refuse with an error, and not with a panic.
func TestParseErrors(t *testing.T) {
	for _, c := range []struct{ name, rules string }{
		{"missing object", `(ex:a ex:p) .`},
		{"missing dot", `(ex:a ex:p ex:b)`},
		{"empty body", `(ex:a ex:p ex:b) :- .`},
		{"missing head", `:- (ex:a ex:p ex:b) .`},
		{"undeclared prefix", `(ex:a foo:p ex:b) .`},
		{"undeclared prefix of a datatype", `(ex:a ex:p "1"^^foo:integer) .`},
		// decision 8.3
		{"bare identifier as a term", `(ex:a ex:p b) .`},
		{"bare identifier as a general predicate", `check(ex:a) .`},
		{"bare identifier as a triple predicate", `(ex:a b ex:b) .`},
		{"bare identifier as a datatype", `(ex:a ex:p "1"^^integer) .`},
		// a stands for rdf:type only as the predicate of a triple
		{"a as a subject", `(a ex:p ex:b) .`},
		{"a as an object", `(ex:a ex:p a) .`},
		{"a as an argument", `ex:g(a) .`},
		{"a as a general predicate", `a(ex:a, ex:C) .`},
		{"upper-case A", `(ex:a A ex:C) .`},
		// only an IRI can be a predicate; StringGeneral panics on anything else
		{"variable as a predicate", `(?x ?p ?y) :- (?x ex:p ?y), (?p ex:p ?y) .`},
		{"variable as a body predicate", `(?x ex:p ?y) :- (?x ?p ?y) .`},
		{"literal as a predicate", `(ex:a "p" ex:b) .`},
	} {
		t.Run(c.name, func(t *testing.T) { parseError(t, c.rules) })
	}
}

// TestRuleSafety covers decision 8.7: head, negated and comparison variables need a positive occurrence.
func TestRuleSafety(t *testing.T) {
	for _, c := range []struct{ name, rule string }{
		{"fact with a variable", `(ex:a ex:p ?y) .`},
		{"head variable", `(?x ex:p ?y) :- (?x ex:q ex:a) .`},
		{"head variable of a general atom", `ex:g(?x, ?y) :- (?x ex:q ex:a) .`},
		{"head variable only negated", `(?x ex:p ?y) :- (?x ex:q ex:a), NOT { (?x ex:r ?y) } .`},
		{"negated variable", `(?x ex:p ?x) :- (?x ex:q ex:a), NOT { (?x ex:r ?y) } .`},
		{"comparison variable", `(?x ex:p ?x) :- (?x ex:q ex:a), ?x != ?y .`},
	} {
		t.Run(c.name, func(t *testing.T) {
			// the user must recognise the rule, so the message has the rule language, not solver input
			if msg := parseError(t, c.rule); msg != "" && !strings.Contains(msg, "?y") {
				t.Errorf("the message does not show the rule as it was written: %s", msg)
			}
		})
	}

	for _, rule := range []string{
		`(ex:a ex:p ex:b) .`,
		`(?x ex:p ?y) :- ex:g(?x, ?y) .`,
		`(?x ex:p ?x) :- (?x ex:q ?y), (?z ex:q ?x), NOT { (?y ex:r ?z), ex:g(?x) }, ?y != ?z, ?x != ex:a .`,
	} {
		parseOneRule(t, rule)
	}
}

// TestNotationRoundTrip: what Notation prints parses again, without any prefix, to the same notation.
func TestNotationRoundTrip(t *testing.T) {
	p := parseRules(t, `
(ex:a ex:p "say \"hi\"") .
(?x ex:childOf ?y) :- (?y ex:fatherOf ?x) .
[2] (?a ex:ancestorOf ?b) :- (?a ex:ancestorOf ?c), (?c ex:ancestorOf ?b) .
ex:g(?x, "1"^^xsd:integer, "hi"@en, 42, 3.5, true) :- (?x rdf:type ex:T), NOT { ex:h(?x), (?x ex:p ex:b) }, ?x != ex:c .
`)
	var first, second string
	if e := noPanic(func() { first = p.Notation() }); e != nil {
		t.Fatalf("Notation panics: %v", e)
	}
	again, _, err := ParseRuleSet(first)
	if err != nil {
		t.Fatalf("Notation does not parse: %v\n%s", err, first)
	}
	second = again.Notation()
	if first != second || len(again.Rules) != 4 {
		t.Errorf("round trip changed the program from\n%s\nto\n%s", first, second)
	}
	for _, s := range []string{"?x", "<" + ruleNS + "childOf>", "NOT {", "[2] ", `"hi"@en`} {
		if !strings.Contains(first, s) {
			t.Errorf("Notation lacks %s:\n%s", s, first)
		}
	}
}

// TestRuleTermEqual compares terms as the parser and the endpoint build them, which are values, not pointers.
func TestRuleTermEqual(t *testing.T) {
	a := constTerm(rdf.Resource{URI: ruleNS + "a"})
	one := constTerm(rdf.Literal{Value: "1", Datatype: rdf.Resource{URI: _xsd + "integer"}})
	for _, c := range []struct {
		name string
		l, r RuleTerm
		want bool
	}{
		{"same IRI", a, exTerm("a"), true},
		{"different IRIs", a, exTerm("b"), false},
		{"same literal", one, endpointTerm(t, "literal", "1", "", _xsd+"integer"), true},
		{"different datatypes", one, endpointTerm(t, "literal", "1", "", ""), false},
		{"IRI and literal", a, endpointTerm(t, "literal", ruleNS+"a", "", ""), false},
	} {
		if got := c.l.Equal(c.r); got != c.want {
			t.Errorf("%s: Equal is %v, want %v", c.name, got, c.want)
		}
	}
}

// TestParsedRulesInDLV solves a parsed rule set, so that the spelling of variables and constants (4.2) is
// checked by the solver: a variable printed in lower case would silently be a constant.
func TestParsedRulesInDLV(t *testing.T) {
	resetLPState(t)
	p := parseRules(t, `
ex:grade(ex:ann, "passed") .
ex:grade(ex:bob, "failed") .
(?s ex:has "ok") :- ex:grade(?s, "passed") .
(?s ex:other ?t) :- ex:grade(?s, ?g), ex:grade(?t, ?h), NOT { (?s ex:has "ok") }, ?s != ?t .
`)
	var text string
	if e := noPanic(func() { text = p.String() }); e != nil {
		t.Fatalf("String panics: %v", e)
	}
	trueAtoms, _ := solveWithDLV(t, text)

	code := func(term RuleTerm) string { return rewrite(term.Value) }
	ok := endpointTerm(t, "literal", "ok", "", "")
	for atom, want := range map[string]bool{
		"triple_" + code(exTerm("has")) + "(" + code(exTerm("ann")) + "," + code(ok) + ")":              true,
		"triple_" + code(exTerm("has")) + "(" + code(exTerm("bob")) + "," + code(ok) + ")":              false,
		"triple_" + code(exTerm("other")) + "(" + code(exTerm("bob")) + "," + code(exTerm("ann")) + ")": true,
	} {
		if trueAtoms[atom] != want {
			t.Errorf("%s is %v, want %v\nprogram:\n%s", atom, trueAtoms[atom], want, text)
		}
	}
}

// bindDoc is a document with the shapes ex:S (shape3) and ex:T (shape5).
func bindDoc() ShaclDocument {
	return ShaclDocument{shapeNames: map[string]Shape{
		ruleNS + "S": &NodeShape{id: 3},
		ruleNS + "T": &NodeShape{id: 5},
	}}
}

// bind parses rules and binds them to bindDoc. A panic is returned as an error of its own kind.
func bind(t *testing.T, rules string) (p Program, output string, err error, panicked any) {
	t.Helper()
	p = parseRules(t, rules)
	output = captureOutput(t, func() {
		panicked = noPanic(func() { err = bindShapes(&p, bindDoc()) })
	})
	return p, output, err, panicked
}

// TestBindShapes covers A4: a shape atom in a body reads the shape, and in a head stands for an rdf:type triple.
func TestBindShapes(t *testing.T) {
	resetLPState(t)
	p, output, err, panicked := bind(t, `
ex:S(?y) :- ex:S(?x), (?x ex:knows ?y), NOT { ex:T(?y) } .
ex:T(ex:a) .
(?x ex:S ?y) :- (?x ex:T ?y) .
`)
	if err != nil || panicked != nil {
		t.Fatalf("binding fails: error %v, panic %v", err, panicked)
	}
	if strings.TrimSpace(output) != "" {
		t.Errorf("unexpected warning: %s", output)
	}

	same := func(where string, got, want RuleAtom) {
		if got.Kind != want.Kind || got.Pred != want.Pred || len(got.Args) != len(want.Args) {
			t.Errorf("%s:\ngot  %#v\nwant %#v", where, got, want)
			return
		}
		for i := range want.Args {
			if got.Args[i] != want.Args[i] {
				t.Errorf("%s, argument %d:\ngot  %#v\nwant %#v", where, i, got.Args[i], want.Args[i])
			}
		}
	}
	rdfType := constTerm(rdf.Resource{URI: _rdf + "type"})
	shapeTerm := func(logName, name string) RuleTerm {
		return RuleTerm{Kind: TermSymbol, Name: logName, Value: rdf.Resource{URI: ruleNS + name}}
	}
	x, y := varTerm("V_x"), varTerm("V_y")

	same("head shape atom", *p.Rules[0].Head,
		RuleAtom{Kind: AtomTriple, Pred: rdfType, Args: []RuleTerm{y, exTerm("S")}})
	same("body shape atom", p.Rules[0].Body.Atoms[0],
		RuleAtom{Kind: AtomShape, Pred: shapeTerm("shape3", "S"), Args: []RuleTerm{x}})
	same("negated shape atom", p.Rules[0].Body.NegatedAtoms[0],
		RuleAtom{Kind: AtomShape, Pred: shapeTerm("shape5", "T"), Args: []RuleTerm{y}})
	same("head shape atom of a fact", *p.Rules[1].Head,
		RuleAtom{Kind: AtomTriple, Pred: rdfType, Args: []RuleTerm{exTerm("a"), exTerm("T")}})

	// a triple atom is an edge of the graph (A5), even if its predicate is the IRI of a shape
	same("triple head with a shape IRI", *p.Rules[2].Head,
		RuleAtom{Kind: AtomTriple, Pred: exTerm("S"), Args: []RuleTerm{x, y}})
	same("triple body with a shape IRI", p.Rules[2].Body.Atoms[0],
		RuleAtom{Kind: AtomTriple, Pred: exTerm("T"), Args: []RuleTerm{x, y}})

	var solver, notation string
	if e := noPanic(func() {
		solver, notation = p.Rules[0].StringGeneral(false), p.Rules[0].StringGeneral(true)
	}); e != nil {
		t.Fatalf("printing the bound rule panics: %v", e)
	}
	if !strings.Contains(solver, "shape3(V_x)") || !strings.Contains(solver, "not shape5(V_y)") {
		t.Errorf("the solver input does not use the log names of the shapes: %s", solver)
	}
	if !strings.Contains(notation, "<"+ruleNS+"S>(?x)") {
		t.Errorf("Notation does not show the IRI of the shape: %s", notation)
	}
}

// TestBindShapesArity: a shape atom with an arity other than 1 is an error, wherever it occurs, and also when a
// correct rule follows.
func TestBindShapesArity(t *testing.T) {
	for _, c := range []struct{ name, rule string }{
		{"head, arity 0", `ex:S() :- (ex:a ex:p ex:b) .`},
		{"head, arity 2", `ex:S(?x, ?y) :- (?x ex:p ?y) .`},
		{"body, arity 0", `(?x ex:q ?y) :- (?x ex:p ?y), ex:S() .`},
		{"body, arity 2", `(?x ex:q ?y) :- ex:S(?x, ?y) .`},
		{"negated, arity 2", `(?x ex:q ?y) :- (?x ex:p ?y), NOT { ex:S(?x, ?y) } .`},
	} {
		t.Run(c.name, func(t *testing.T) {
			resetLPState(t)
			_, _, err, panicked := bind(t, c.rule+"\n(?x ex:q ?x) :- ex:T(?x) .")
			if panicked != nil {
				t.Fatalf("panics instead of returning an error: %v", panicked)
			}
			if err == nil {
				t.Fatal("accepted, expected an error")
			}
			if !strings.Contains(err.Error(), "<"+ruleNS+"S>") {
				t.Errorf("the message does not name the shape: %v", err)
			}
		})
	}
}

// TestBindShapesWarnings: a body general atom that no rule derives with the same predicate and arity gets one
// warning that names the predicate. Everything else is silent.
func TestBindShapesWarnings(t *testing.T) {
	for _, c := range []struct {
		name  string
		rules string
		warns bool
	}{
		{"derived", `ex:g(?x) :- (?x ex:p ex:a) . (?x ex:q ?x) :- ex:g(?x) .`, false},
		{"derived by a fact", `ex:g(ex:a) . (?x ex:q ?x) :- ex:g(?x) .`, false},
		{"never derived", `(?x ex:q ?x) :- ex:g(?x) .`, true},
		{"never derived, negated", `(?x ex:q ?x) :- (?x ex:p ex:a), NOT { ex:g(?x) } .`, true},
		{"never derived, twice", `(?x ex:q ?x) :- ex:g(?x) . (?x ex:r ?x) :- ex:g(?x) .`, true},
		{"another predicate derived", `ex:h(ex:a) . (?x ex:q ?x) :- ex:g(?x) .`, true},
		{"another arity derived", `ex:g(ex:a, ex:b) . (?x ex:q ?x) :- ex:g(?x) .`, true},
		{"two arities, both derived",
			`ex:g(ex:a, ex:b) . ex:g(ex:a) . (?x ex:q ?y) :- ex:g(?x), ex:g(?x, ?y) .`, false},
		{"only a triple derived", `(ex:a ex:g ex:b) . (?x ex:q ?y) :- ex:g(?x, ?y) .`, true},
		{"triple atom", `(?x ex:q ?y) :- (?x ex:g ?y) .`, false},
		{"shape atom", `(?x ex:q ?x) :- ex:S(?x) .`, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			resetLPState(t)
			_, output, err, panicked := bind(t, c.rules)
			if err != nil || panicked != nil {
				t.Fatalf("binding fails: error %v, panic %v", err, panicked)
			}
			if !c.warns {
				if strings.TrimSpace(output) != "" {
					t.Errorf("unexpected warning: %s", output)
				}
				return
			}
			if n := strings.Count(strings.TrimSpace(output), "\n") + 1; output == "" || n != 1 {
				t.Errorf("expected one warning, got %q", output)
			} else if !strings.Contains(output, ruleNS+"g") {
				t.Errorf("the warning does not name the predicate: %s", output)
			}
		})
	}
}
