package shawell

import (
	"bytes"
	"errors"
	"fmt"
	"log"
	"os"
	"os/exec"
	"slices"
	"strings"

	"github.com/alecthomas/participle"
	rdf "github.com/cem-okulmus/rdf2go-1"
)

type TermKind int

const (
	TermVariable TermKind = iota // ASP variable: Name is its spelling (X, VAR, V_x); Offset ≠ 0 prints Name+Offset
	TermConstant                 // an RDF term, encoded by rewrite() only when serialised
	TermInteger                  // counting marks, bounds, iteration numbers
	TermSymbol                   // an internal predicate name; legal only as RuleAtom.Pred
)

type RuleTerm struct {
	Kind   TermKind
	Name   string   // TermVariable, TermSymbol
	Offset int      // TermVariable
	Value  rdf.Term // TermConstant
	Int    int      // TermInteger
}

func (r RuleTerm) StringGeneral(notation bool) (out string) {

	switch r.Kind {
	case TermVariable:
		if r.Offset == 0 {
			out = fmt.Sprint(r.Name)
		} else if r.Offset > 0 {
			out = fmt.Sprint(r.Name, "+", r.Offset)
		} else {
			out = fmt.Sprint(r.Name, "-", max(r.Offset, -r.Offset))
		}
		if notation {
			out = "?" + strings.TrimPrefix(out, "V_")
		}
	case TermConstant:
		if notation {
			out = r.Value.String()
		} else {
			out = rewrite(r.Value)
		}
	case TermSymbol:
		if notation && r.Value != nil {
			out = r.Value.String()
		} else {
			out = r.Name
		}
	case TermInteger:
		out = fmt.Sprint(r.Int)
	}

	return out
}

type AtomKind int // AtomTriple | AtomGeneral, as in shawellRules: how a rule set wrote the atom; AtomShape: set by bindShapes (A4)

const (
	AtomTriple AtomKind = iota
	AtomGeneral
	AtomShape // a shape atom in a body; set by bindShapes, never by the parser (A4)
)

// RuleAtom is Pred(Args…). A triple atom (s p o) is stored as Pred = p, Args = [s, o]; Kind keeps it apart from
// the general atom p(s, o) (A5). Subject(), Predicate() and Object() give the triple view back.
type RuleAtom struct {
	Kind AtomKind
	Pred RuleTerm // TermSymbol or TermConstant (an IRI)
	Args []RuleTerm
}

func (r RuleAtom) StringGeneral(notation bool) (out string) {

	if (r.Pred.Kind == TermInteger) || (r.Pred.Kind == TermVariable) {
		log.Panicln("Rule Atom with wrong kind of Atom in Pred position: ", r.Pred)
	}

	switch r.Kind {
	case AtomTriple:
		if len(r.Args) != 2 {
			log.Panicln("Triple term with incorrect num of arguments: ", len(r.Args))
		}

		if r.Pred.Kind == TermSymbol {
			log.Panicln("Atom Triple with Term Symbol as Kind: ", r)
		}

		if notation {
			out = strings.Join([]string{"(", r.Args[0].StringGeneral(true), r.Pred.StringGeneral(true), r.Args[1].StringGeneral(true), ")"}, " ")
		} else {
			out = strings.Join([]string{"triple_" + r.Pred.StringGeneral(false), "(", r.Args[0].StringGeneral(false), ",", r.Args[1].StringGeneral(false), ")"}, "")

		}

	case AtomGeneral, AtomShape:
		if r.Kind == AtomShape && len(r.Args) != 1 {
			log.Panicln("Atom shape with incorrect num of arguments: ", len(r.Args))
		}

		if len(r.Args) == 0 {
			out = r.Pred.StringGeneral(notation)
		} else {

			terms := []string{}

			for _, term := range r.Args {
				terms = append(terms, term.StringGeneral(notation))
			}

			out = r.Pred.StringGeneral(notation) + "(" + strings.Join(terms, ",") + ")"
		}

	}

	return out
}

func (r RuleAtom) Key() string {
	return strings.TrimSpace(r.StringGeneral(false))
}

func (r *RuleAtom) Substitute(substitution map[string]RuleTerm) {

	if newTerm, ok := substitution[r.Pred.Name]; ok && r.Pred.Kind == TermVariable {
		r.Pred = newTerm
	}

	r.Args = slices.Clone(r.Args)

	for i := range r.Args {
		if newTerm, ok := substitution[r.Args[i].Name]; ok && r.Args[i].Kind == TermVariable {
			r.Args[i] = newTerm
		}
	}
}

func (r RuleAtom) Rename(pred string, prepend ...RuleTerm) RuleAtom {
	r.Pred = RuleTerm{Kind: TermSymbol, Name: pred}
	prepend = slices.Concat(prepend, r.Args)
	r.Args = prepend

	return r
}

type ComparisonOp int // unchanged from shawellRules

const (
	CompEqual    ComparisonOp = iota // =
	CompNotEqual                     // !=
)

// RuleComparison is Left Op Right in a body. Unchanged from shawellRules, except that its String() moves into
// Program.String() and Notation() (4.2).
type RuleComparison struct {
	Left  RuleTerm
	Op    ComparisonOp
	Right RuleTerm
}

func (r RuleComparison) StringGeneral(notation bool) string {
	var op string

	switch r.Op {
	case CompEqual:
		op = "="
	case CompNotEqual:
		op = "!="
	}

	return r.Left.StringGeneral(notation) + op + r.Right.StringGeneral(notation)
}

func (r *RuleComparison) Substitute(substitution map[string]RuleTerm) {
	if newTerm, ok := substitution[r.Left.Name]; ok && r.Left.Kind == TermVariable {
		r.Left = newTerm
	}

	if newTerm, ok := substitution[r.Right.Name]; ok && r.Right.Kind == TermVariable {
		r.Right = newTerm
	}
}

type RuleBody struct { // unchanged from shawellRules
	Atoms        []RuleAtom
	NegatedAtoms []RuleAtom
	Comparisons  []RuleComparison
}

func (r RuleBody) Len() int {
	return len(r.Atoms) + len(r.NegatedAtoms) + len(r.Comparisons)
}

func (r RuleBody) StringGeneral(notation bool) (out string) {
	var tmp []string

	for _, atom := range r.Atoms {
		tmp = append(tmp, atom.StringGeneral(notation))
	}

	if notation && len(r.NegatedAtoms) > 0 {
		tmp2 := []string{}

		for _, neg_atoms := range r.NegatedAtoms {
			tmp2 = append(tmp2, neg_atoms.StringGeneral(true))
		}

		tmp = append(tmp, "NOT {"+strings.Join(tmp2, ",")+"}")

	} else {
		for _, neg_atoms := range r.NegatedAtoms {
			tmp = append(tmp, "not "+neg_atoms.StringGeneral(false))
		}
	}

	for _, comparison := range r.Comparisons {
		tmp = append(tmp, comparison.StringGeneral(notation))
	}

	if !notation {
		tmp = slices.Compact(slices.Sorted(slices.Values(tmp))) // a sorted copy, without duplicates
	}

	return strings.Join(tmp, ",")
}

// Rule is Head :- Body. A nil Head makes it a constraint; Choice writes the head as { Head }.
type Rule struct {
	Head    *RuleAtom
	Choice  bool
	Body    RuleBody
	Stratum int // [N] in a rule set, 0 if absent
}

func (r Rule) StringGeneral(notation bool) (out string) {

	if r.Head == nil && r.Body.Len() == 0 {
		log.Panicln("Trying to print rule with no body or head")
	}

	var stratum string

	if notation && r.Stratum != 0 {
		stratum = fmt.Sprint("[", r.Stratum, "] ")
	}

	if r.Choice {
		if r.Body.Len() != 0 {
			log.Panicln("Rule with Choice flag, but non-empty body.")
		}
		if r.Head == nil {
			log.Panicln("Rule with Choice flag, but no head atom.")
		}
		return stratum + "{ " + r.Head.StringGeneral(notation) + " } ."
	}

	var headString string

	if r.Head != nil {
		headString = r.Head.StringGeneral(notation) + " "
	}

	var bodyString string

	if r.Body.Len() > 0 {
		bodyString = ":- " + r.Body.StringGeneral(notation)
	}

	return stratum + headString + bodyString + " ."
}

func (r Rule) Substitute(substituion map[string]RuleTerm) (out Rule) {

	out = r

	if r.Head != nil {
		out.Head = &RuleAtom{}

		*out.Head = *r.Head

		out.Head.Substitute(substituion)
	}

	out.Body.Atoms = slices.Clone(r.Body.Atoms)

	for i := range r.Body.Atoms {
		out.Body.Atoms[i].Substitute(substituion)
	}

	out.Body.NegatedAtoms = slices.Clone(r.Body.NegatedAtoms)
	for i := range r.Body.NegatedAtoms {
		out.Body.NegatedAtoms[i].Substitute(substituion)
	}

	out.Body.Comparisons = slices.Clone(r.Body.Comparisons)
	for i := range r.Body.Comparisons {
		out.Body.Comparisons[i].Substitute(substituion)
	}

	return out
}

func (r Rule) IsSelfRule() bool {
	if r.Head == nil {
		return false
	}

	for _, atom := range r.Body.Atoms {
		if atom.StringGeneral(false) == r.Head.StringGeneral(false) {
			return true
		}
	}

	return false
}

type Program struct {
	Rules []Rule
}

func (p Program) StringGeneral(notation bool) string {
	var b strings.Builder

	for _, rule := range p.Rules {
		fmt.Fprintln(&b, rule.StringGeneral(notation))
	}

	return b.String()
}

func (p Program) String() (out string) {
	return p.StringGeneral(false)
}

func (p Program) Notation() (out string) {
	return p.StringGeneral(true)
}

func (p Program) HeadPredicates() map[string]int {

	out := make(map[string]int)
	for _, rule := range p.Rules {
		if rule.Head == nil {
			continue
		}

		if rule.Head.Kind == AtomTriple {
			out["triple_"+rule.Head.Pred.StringGeneral(false)] = len(rule.Head.Args)
		} else {
			out[rule.Head.Pred.StringGeneral(false)] = len(rule.Head.Args)
		}

	}

	return out
}

func (p Program) shownPredicates() map[string]bool {

	shapes := make(map[string]bool)
	// determine the list of shape atoms to pass to clingo as show lines

	for predName, arity := range p.HeadPredicates() {
		if strings.HasPrefix(predName, "shape") && !strings.HasSuffix(predName, "intern") {

			if arity != 1 {
				log.Panicln("Found a shape atom with arity other than 1", predName)
			}

			shapes[predName] = true
		}
	}

	return shapes
}

func (p Program) IsEmpty() bool {
	return len(p.Rules) == 0
}

// The Program layer: thin wrappers.
func (p Program) runClingo(debug bool) (LPOutput, solveStatus) {
	if p.IsEmpty() {
		return LPOutput{}, satisfiable
	}
	return runClingoText(p.String(), p.shownPredicates(), debug)
}

func (p Program) runDLV(debug, nofacts bool) LPOutput {
	if p.IsEmpty() {
		return LPOutput{}
	}
	return runDLVText(p.String(), debug, nofacts)
}

// The text layer: runs the solver on lp, parses its output. No knowledge of Program.
func runClingoText(lp string, show map[string]bool, debug bool) (LPOutput, solveStatus) {

	args := []string{"--verbose=1", "--quiet=1,2,2", "--warn=none"} // do not use enum mode brave, since we need a single model to satisfy all targets

	cmd := exec.Command(clingoCmd[0], append(clingoCmd[1:], args...)...)
	var outputLP strings.Builder
	outputLP.WriteString(lp)

	// write this in case the following loop is empty, to ensure syntactic correctness
	fmt.Fprintf(&outputLP, "#show. \n")

	for s := range show {
		fmt.Fprint(&outputLP, "#show ", s, "/1 .\n")
	}
	cmd.Stdin = strings.NewReader(outputLP.String())
	var stderr bytes.Buffer
	cmd.Stderr = &stderr

	out, err := cmd.Output()
	outString := string(out)

	var exitErr *exec.ExitError
	if err != nil && !errors.As(err, &exitErr) {
		check(err) // clingo could not be started
	}

	if debug {
		fmt.Println("----\n\n", DecodedString(outString), "\n\n-------")
	}

	parser := participle.MustBuild(&ClingoOutput{}, participle.UseLookahead(1), participle.Lexer(graphLexer),
		participle.Elide("Comment", "Whitespace"))

	// set max size for matchings in participle
	participle.MaxIterations = MaxInt

	var parsedClingoOutput ClingoOutput
	err = parser.ParseString(outString, &parsedClingoOutput)
	if err != nil {
		fmt.Println("----\n\n", outputLP.String(), "\n\n-------")
		log.Panicln("input for parser: ", outString, "\n \n", err)
	}

	var solveStatus solveStatus

	if strings.Contains(parsedClingoOutput.Status, "UNSATISFIABLE") {
		solveStatus = unsatisfiable
	} else if strings.Contains(parsedClingoOutput.Status, "UNKNOWN") {
		if !parsedClingoOutput.TimeLimit { // a syntax error or similar, not an interrupted search
			fmt.Fprintln(os.Stderr, "Clingo failed:\n", stderr.String())
			os.Exit(1)
		}
		solveStatus = unknown
	} else if strings.Contains(parsedClingoOutput.Status, "SATISFIABLE") {
		solveStatus = satisfiable
	} else { // unrecognised SATUS
		log.Panicln("Got unrecognised STATUS from clingo: ", parsedClingoOutput.Status)
	}

	return LPOutput{
		Answers: parsedClingoOutput.Answers,
	}, solveStatus
}

func runDLVText(lp string, debug, nofacts bool) LPOutput {
	args := []string{"--wellfounded"}
	if nofacts {
		args = []string{"--wellfounded", "--no-facts"}
	}

	cmd := exec.Command(dlv, args...)
	cmd.Stdin = strings.NewReader(lp)

	out, err := cmd.CombinedOutput()
	outString := string(out)

	if strings.Contains(outString, "INCOHERENT") {
		fmt.Fprintln(os.Stderr, "DLV semantic error: the logic program is incoherent (no model exists).")
		fmt.Fprintln(os.Stderr, "DLV output:\n", outString)
		os.Exit(1)
	}
	if strings.Contains(outString, "Safety Error") {
		fmt.Fprintln(os.Stderr, "DLV semantic error: safety violation detected (a variable appears only under negation without a positive occurrence).")
		fmt.Fprintln(os.Stderr, "DLV output:\n", outString)
		os.Exit(1)
	}

	check(err)

	if debug {
		fmt.Println("----\n\n", DecodedString(outString), "\n\n-------")
	}

	parser := participle.MustBuild(&LPOutput{}, participle.UseLookahead(1), participle.Lexer(graphLexer),
		participle.Elide("Comment", "Whitespace"))

	// set max size for matchings in participle
	participle.MaxIterations = MaxInt

	var parsedDLVOutput LPOutput
	err = parser.ParseString(outString, &parsedDLVOutput)
	if err != nil {
		fmt.Println("----\n\n", lp, "\n\n-------")
		log.Panicln("input for parser: ", outString, "\n \n", err)
	}

	return parsedDLVOutput
}
