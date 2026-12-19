package shawell

import (
	"slices"
	"strings"
	"testing"
)

// Tests S4.1 and S4.2 of docs/supported_semantics_plan.md: the completion as a program transformation, and its
// supported models as clingo computes them through runClingo.

// canonicalRule writes a rule with its body sorted and without the duplicate removal of String(), so that rules
// can be compared as text, and a rule that repeats a literal still shows it.
func canonicalRule(r Rule) string {
	literals := ruleAsLiterals(r)
	head, body := literals[0], slices.Sorted(slices.Values(literals[1:]))
	if len(body) == 0 {
		return head + "."
	}
	return head + " :- " + strings.Join(body, ", ") + "."
}

func canonicalRules(p Program) []string {
	var out []string
	for _, r := range p.Rules {
		out = append(out, canonicalRule(r))
	}
	return out
}

// completionInput has the cases S2.2 lists: two rules for one atom, built as separate atoms that completion must
// group by Key, an atom with one rule, a fact, a positive self-loop, the auxiliary predicate shape3intern, the
// predicate shape30 that is no shape here, a constraint, and a non-ground counting rule.
func completionInput(t *testing.T) Program {
	return Program{Rules: []Rule{
		testRule(t, "shape3(iri0)", "shape3intern(iri0)", "shape5(iri0)"),
		testRule(t, "shape3intern(iri0)", "shape5(iri1)"),
		testRule(t, "shape3(iri0)", "shape30(iri0)"),
		testRule(t, "shape3(iri1)", "shape5(iri1)"),
		testRule(t, "shape5(iri0)", "shape5(iri0)"),
		testRule(t, "shape5(iri1)"),
		testRule(t, "shape30(iri0)", "not shape3(iri1)"),
		testRule(t, "", "not shape3(iri0)"),
		testRule(t, "atLeast1(Y,Z+1)", "qual1(X,Y)", "atLeast1(X,Z)", "shape5(Y)"),
	}}
}

var completionShapes = map[string]bool{"shape3": true, "shape5": true}

func TestCompletion(t *testing.T) {
	input := completionInput(t)
	inputBefore := canonicalRules(input)
	got := input.completion(completionShapes)

	want := []string{
		// kept as they are
		"shape3intern(iri0) :- shape5(iri1).",
		"shape30(iri0) :- not shape3(iri1).",
		" :- not shape3(iri0).",
		"atLeast1(Y,Z+1) :- atLeast1(X,Z), qual1(X,Y), shape5(Y).",
		// shape3(iri0): two rules, two support rules
		"sup_shape3(iri0) :- shape3intern(iri0), shape5(iri0).",
		"sup_shape3(iri0) :- shape30(iri0).",
		"{ shape3(iri0) }.",
		" :- not sup_shape3(iri0), shape3(iri0).",
		" :- not shape3(iri0), sup_shape3(iri0).",
		"sup_shape3(iri1) :- shape5(iri1).",
		"{ shape3(iri1) }.",
		" :- not sup_shape3(iri1), shape3(iri1).",
		" :- not shape3(iri1), sup_shape3(iri1).",
		"sup_shape5(iri0) :- shape5(iri0).",
		"{ shape5(iri0) }.",
		" :- not sup_shape5(iri0), shape5(iri0).",
		" :- not shape5(iri0), sup_shape5(iri0).",
		// a fact becomes a support fact
		"sup_shape5(iri1).",
		"{ shape5(iri1) }.",
		" :- not sup_shape5(iri1), shape5(iri1).",
		" :- not shape5(iri1), sup_shape5(iri1).",
	}

	gotRules := canonicalRules(got)
	sortedGot, sortedWant := slices.Sorted(slices.Values(gotRules)), slices.Sorted(slices.Values(want))
	if !slices.Equal(sortedGot, sortedWant) {
		var missing, extra []string
		for _, r := range sortedWant {
			if !slices.Contains(sortedGot, r) {
				missing = append(missing, r)
			}
		}
		for _, r := range sortedGot {
			if !slices.Contains(sortedWant, r) {
				extra = append(extra, r)
			}
		}
		t.Errorf("completion differs\nmissing:\n\t%s\nunexpected:\n\t%s",
			strings.Join(missing, "\n\t"), strings.Join(extra, "\n\t"))
	}

	// deterministic: the same program on every run, also as written to clingo
	for range 20 {
		if again := input.completion(completionShapes); again.String() != got.String() {
			t.Fatalf("completion is not deterministic:\n%s\nversus\n%s", got, again)
		}
	}

	// the input is left alone
	if after := canonicalRules(input); !slices.Equal(after, inputBefore) {
		t.Errorf("completion changed its input from\n\t%s\nto\n\t%s",
			strings.Join(inputBefore, "\n\t"), strings.Join(after, "\n\t"))
	}
}

// The completion of a program without shape atoms is the program itself.
func TestCompletionNoShapes(t *testing.T) {
	input := completionInput(t)
	got := input.completion(map[string]bool{})
	if !slices.Equal(canonicalRules(got), canonicalRules(input)) {
		t.Errorf("completion without shape predicates changed the program:\n%s", got)
	}
}

// completed returns the completion of the given rules over the shape predicates shape1 to shape3. Rules for
// other predicates, such as the constraints a test adds, pass through unchanged.
func completed(rules ...Rule) Program {
	return Program{Rules: rules}.completion(map[string]bool{"shape1": true, "shape2": true, "shape3": true})
}

// TestClingoSupported solves completed programs through runClingo. Each case adds a constraint that asks for a
// model with or without a shape atom, as the brave and cautious calls do. That the shape atoms are in the
// returned model at all checks the #show fix of S2.3: after the completion, a shape atom is the head of a
// choice rule only.
func TestClingoSupported(t *testing.T) {
	r := func(head string, body ...string) Rule { return testRule(t, head, body...) }
	selfLoop := r("shape1(c)", "shape1(c)")
	for _, c := range []struct {
		name    string
		program Program
		status  solveStatus
		atoms   string
		comment string
	}{
		{"self-loop, holding", completed(selfLoop, r("", "not shape1(c)")), satisfiable, "shape1(c)",
			"a positive loop supports itself"},
		{"self-loop, not holding", completed(selfLoop, r("", "shape1(c)")), satisfiable, "",
			"the empty model is supported too"},
		{"self-loop, stable", Program{Rules: []Rule{selfLoop, r("", "not shape1(c)")}}, unsatisfiable, "",
			"without the completion, the loop has only the empty stable model"},
		{"unsupported", completed(r("shape1(c)", "shape2(c)"), r("", "not shape1(c)")), unsatisfiable, "",
			"shape2(c) has no rule, so nothing supports shape1(c)"},
		{"fact", completed(r("shape1(c)"), r("", "shape1(c)")), unsatisfiable, "",
			"a fact cannot be false"},
		{"one of two bodies", completed(
			r("shape1(c)", "shape2(c)"),
			r("shape1(c)", "shape3(c)"),
			r("shape2(c)", "shape2(c)"),
			r("shape3(c)"),
			r("", "shape1(c)")), unsatisfiable, "",
			"shape1(c) holds iff some body holds; the body shape3(c) does, whether or not shape2(c) does"},
		{"even loop through negation", completed(
			r("shape1(c)", "not shape2(c)"),
			r("shape2(c)", "not shape1(c)"),
			r("", "not shape1(c)")), satisfiable, "shape1(c)",
			"a tight program keeps its stable models"},
		{"odd loop", completed(r("shape1(c)", "not shape1(c)")), unsatisfiable, "",
			"an odd loop has no supported model either"},
	} {
		t.Run(c.name, func(t *testing.T) {
			out := solveProgramWithClingo(t, c.program)
			if !out.returned || out.status != c.status || strings.Join(out.atoms, " ") != c.atoms {
				t.Errorf("%s: expected status %v with atoms %q, got: %v\nprogram:\n%s", c.comment, c.status, c.atoms, out, c.program)
			}
		})
	}
}
