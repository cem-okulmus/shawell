package shawell

import (
	"bytes"
	"errors"
	"fmt"
	"log"
	"maps"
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

func (t RuleTerm) Equal(o RuleTerm) bool {
	if t.Kind != o.Kind || t.Name != o.Name || t.Offset != o.Offset || t.Int != o.Int {
		return false
	}
	if t.Value == nil || o.Value == nil {
		return t.Value == o.Value
	}
	return t.Value == o.Value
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

func (a RuleAtom) Equal(o RuleAtom) bool {
	return a.Kind == o.Kind && a.Pred.Equal(o.Pred) &&
		slices.EqualFunc(a.Args, o.Args, RuleTerm.Equal)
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

// Contains check if the RuleBody contains the atom, either
// positively or negatively
func (r RuleBody) Contains(atom RuleAtom) bool {
	return slices.ContainsFunc(r.Atoms, atom.Equal) || slices.ContainsFunc(r.NegatedAtoms, atom.Equal)
}

func (r *RuleBody) AddPos(atom ...RuleAtom) {
	r.Atoms = append(r.Atoms, atom...)
}

func (r *RuleBody) AddNeg(atom ...RuleAtom) {
	r.NegatedAtoms = append(r.NegatedAtoms, atom...)
}

func (r *RuleBody) AddComp(comp ...RuleComparison) {
	r.Comparisons = append(r.Comparisons, comp...)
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

// SafetyCheck returns true iff all head variables, all negated atom varibles
// and comparison variables, also occur positively in the body once
func (r Rule) SafetyCheck() bool {

	var variablesNeedGuards []string

	var allPositiveVariables []string

	if r.Head != nil {
		for _, term := range r.Head.Args {
			if term.Kind == TermVariable {
				variablesNeedGuards = append(variablesNeedGuards, term.Name)
			}
		}
	}

	for _, atom := range r.Body.NegatedAtoms {
		for _, term := range atom.Args {
			if term.Kind == TermVariable {
				variablesNeedGuards = append(variablesNeedGuards, term.Name)
			}
		}
	}

	for _, atom := range r.Body.Comparisons {
		if atom.Left.Kind == TermVariable {
			variablesNeedGuards = append(variablesNeedGuards, atom.Left.Name)
		}
		if atom.Right.Kind == TermVariable {
			variablesNeedGuards = append(variablesNeedGuards, atom.Right.Name)
		}
	}

	for _, atom := range r.Body.Atoms {
		for _, term := range atom.Args {
			if term.Kind == TermVariable {
				allPositiveVariables = append(allPositiveVariables, term.Name)
			}
		}
	}

	// check that all variables that need a guard occur in the slice of positive variables

	for _, name := range variablesNeedGuards {
		if !slices.Contains(allPositiveVariables, name) {
			return false
		}
	}

	return true

}

func (r Rule) Rewrite(key string, value RuleTerm) Rule {
	rewrMap := make(map[string]RuleTerm)

	rewrMap[key] = value

	return r.Substitute(rewrMap)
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

func (p Program) Merge(other Program) (out Program) {
	out.Rules = make([]Rule, len(p.Rules))

	copy(out.Rules, p.Rules)

	out.Rules = append(out.Rules, other.Rules...)
	return out
}

func (p *Program) Add(r ...Rule) {
	p.Rules = append(p.Rules, r...)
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

func constTerm(v rdf.Term) RuleTerm {
	return RuleTerm{
		Kind:  TermConstant,
		Value: v,
	}
}

func intTerm(n int) RuleTerm {
	return RuleTerm{Kind: TermInteger, Int: n}
}

func symTerm(name string) RuleTerm {
	return RuleTerm{Kind: TermSymbol, Name: name}
}

// atomPtr returns a pointer to a copy of a, so that reusing the variable a came from cannot change a rule's head.
func atomPtr(a RuleAtom) *RuleAtom {
	return &a
}

func varTerm(v string) RuleTerm {
	return RuleTerm{
		Kind: TermVariable,
		Name: v,
	}
}

func symAtom(name string, args ...RuleTerm) RuleAtom {
	return RuleAtom{
		Kind: AtomGeneral,
		Pred: RuleTerm{
			Kind: TermSymbol,
			Name: name,
		},
		Args: args,
	}
}

// expandRules generates logic program rules for handling SHACL constraints.
// It creates rules that encode the logical conditions.
func expandRules(valuesSlice []rdf.Term, indices []int, deps []dependency, header, element RuleTerm) []Rule {

	// the single core rule that can assign shape "header" to element
	coreRule := Rule{
		// head: fmt.Sprint(header, "(", element, ")")
		Head: &RuleAtom{
			Kind: AtomGeneral,
			Pred: header,
			Args: []RuleTerm{element},
		},
	}

	// these are needed for or, xone and qualifiedShape
	var externalRules []Rule

	for _, i := range indices {
		switch deps[i].mode {
		case and, node, property: // should be ok?
			var body []RuleAtom

			for _, ref := range deps[i].name {
				for _, v := range valuesSlice {
					// body = append(body, fmt.Sprint(ref.GetLogName(), "(", rewrite(v), ")"))
					body = append(body, symAtom(ref.GetLogName(), constTerm(v)))
				}
			}

			// coreRule.Body.Atoms = append(coreRule.Body.Atoms, body...)
			coreRule.Body.AddPos(body...)

		case or:
			var bodyOr []RuleAtom

			var orRules []Rule

			// var bodyOne []string
			for _, v := range valuesSlice {
				// bodyOr = append(bodyOr, fmt.Sprint("orShape", orVar, "(", rewrite(v), ")"))
				orAtom := symAtom(fmt.Sprint("orShape", orVar), constTerm(v))

				bodyOr = append(bodyOr, orAtom)

				for _, ref := range deps[i].name {

					bodyAtom := symAtom(ref.ref.GetLogName(), constTerm(v))
					orRules = append(orRules, Rule{
						// head: fmt.Sprint("orShape", orVar, "(", rewrite(v), ")"),
						Head: atomPtr(orAtom),
						Body: RuleBody{Atoms: []RuleAtom{bodyAtom}},
					})
				}
			}

			// coreRule.body = append(coreRule.body, bodyOr...)
			coreRule.Body.AddPos(bodyOr...)

			// adding the value-specific or rules
			externalRules = append(externalRules, orRules...)

			orVar++
		case not:
			ref := deps[i].name[0].GetLogName() // not has only singular reference (in current design)

			var body []RuleAtom
			for _, v := range valuesSlice {
				// body = append(body, fmt.Sprint("not ", ref, "(", rewrite(v), ")"))
				body = append(body, symAtom(ref, constTerm(v)))
			}

			coreRule.Body.AddNeg(body...)

		case xone: // will require some simple combinatorics

			var refs []string

			for k := range deps[i].name {
				refs = append(refs, deps[i].name[k].GetLogName())
			}

			var genericXONErules []Rule

			// headXONEgeneric := fmt.Sprint("xone_term_", xoneVar, "( VAR )")
			headXONEgeneric := symAtom(fmt.Sprint("xone_term_", xoneVar), varTerm("VAR"))

			// Produce all valid combinations, to satisfy XONE,
			// where all the refs are negated, except one,
			// hence "exactly one" is true
			for k := range refs {
				var body RuleBody

				for j := range refs {
					// append all, but one atom to negated atom
					if j != k {
						// presPos = " not "
						body.AddNeg(symAtom(refs[j], varTerm("VAR")))
					} else {
						body.AddPos(symAtom(refs[j], varTerm("VAR")))
					}
					// body = append(body, fmt.Sprint(presPos, refs[j], "( VAR )"))
				}
				genericXONErules = append(genericXONErules, Rule{Head: atomPtr(headXONEgeneric), Body: body})
			}

			// produce bound rules
			var boundRules []Rule

			for v := range valuesSlice {
				subs := make(map[string]RuleTerm)
				subs["VAR"] = constTerm(valuesSlice[v])
				for r := range genericXONErules {
					// boundRules = append(boundRules, genericXONErules[r].rewrite("VAR", rewrite(valuesSlice[v]))) // #nosec G602 -- v ranges over valuesSlice
					boundRules = append(boundRules, genericXONErules[r].Substitute(subs))
				}
			}

			var specificXONErule Rule

			tmp := symAtom(fmt.Sprint("xone_", xoneVar), element)
			specificXONErule.Head = &tmp

			for v := range valuesSlice {
				specificXONErule.Body.AddPos(symAtom(fmt.Sprint("xone_term_", xoneVar), constTerm(valuesSlice[v])))
				// fmt.Sprint("xone_term_", xoneVar, "( ", rewrite(valuesSlice[v]), " )"))
			}

			// attach the XONE shape predicate to core rule
			coreRule.Body.AddPos(*specificXONErule.Head)

			// add XONE rules to the pile of external rules
			externalRules = append(externalRules, boundRules...)
			externalRules = append(externalRules, specificXONErule)

			xoneVar++
		case qualified: // will require crazy combinatorics
			ref := deps[i].name[0].GetLogName() // like not, qualified can only have single reference

			// When disjoint, any node matching a sibling qualified shape is excluded from counting.
			// Siblings refs are computed in GetShaclDocument
			var siblingRefs []string
			if deps[i].disjoint {
				for _, sib := range deps[i].siblings {
					siblingRefs = append(siblingRefs, sib.GetLogName())
				}
			}

			mark := fmt.Sprint("qual", qual)
			atLeast := fmt.Sprint("atLeast", qual)
			// qualHead := fmt.Sprint(mark, "head(", element, ")")
			qualHead := symAtom(mark+"head", element)

			qual++

			// attach to core rule
			coreRule.Body.AddPos(qualHead)
			// attach the counting rules
			externalRules = append(externalRules,
				addCountingRules(deps[i].min, deps[i].max, mark, atLeast, qualHead, ref, valuesSlice, siblingRefs)...)

		}
	}

	return append(externalRules, coreRule)
}

func (p Program) completion(shapePreds map[string]bool) (out Program) {

	bodyMap := make(map[string][]RuleBody)
	heads := make(map[string]RuleAtom)
	var order []string // keys in order of first appearance, so the output is deterministic

	for _, rule := range p.Rules {

		if rule.Head == nil || rule.Choice || !shapePreds[rule.Head.Pred.Name] { // unaffected rule, so we keep it as-is
			// out.rules = append(out.rules, rule)
			out.Add(rule)
			continue
		}

		key := rule.Head.Key()

		if _, seen := bodyMap[key]; !seen {
			order = append(order, key)
			heads[key] = *rule.Head
		}

		bodyMap[key] = append(bodyMap[key], rule.Body)

	}

	for _, key := range order {

		head := heads[key]
		sup := head.Rename("sup_" + head.Pred.Name)

		// each of the original bodies of shape now derive its support atom
		for _, body := range bodyMap[key] {
			out.Add(Rule{
				Head: atomPtr(sup),
				Body: body,
			})
		}

		// choice atom
		out.Add(Rule{Head: atomPtr(head), Choice: true})

		// constraints that force shape atoms and their support to be equivalent
		out.Add(Rule{
			Body: RuleBody{
				Atoms:        []RuleAtom{head},
				NegatedAtoms: []RuleAtom{sup}},
		})
		out.Add(Rule{
			Body: RuleBody{
				Atoms:        []RuleAtom{sup},
				NegatedAtoms: []RuleAtom{head}},
		})
	}

	return out
}

func (p Program) Answer(debug bool, nofacts bool, semantics Semantics) ([]Table[rdf.Term], []Table[rdf.Term], solveStatus) {

	var out LPOutput
	var solveStatus solveStatus
	switch semantics.(type) {
	case WellFounded:
		out = p.runDLV(debug, nofacts)
		solveStatus = satisfiable
	case StableBrave, StableCautious, SupportedBrave, SupportedCautious:
		out, solveStatus = p.runClingo(debug)
	default:
		log.Panicln("Unknown semantics or not yet implemented: ", semantics)
	}

	if p.IsEmpty() {
		return []Table[rdf.Term]{}, []Table[rdf.Term]{}, solveStatus
	}
	return out.ToTables(), out.UndefinedToTables(), solveStatus
}

// bindShapes performs a check on a given program and SHACL document, that all shapes atoms must have arity 1
// bindShapes also transforms shapeAtoms in the head into atom triples and throws warnings in cases
// - non-triple body atoms that never occur in the head of a rule
func bindShapes(p *Program, doc ShaclDocument) (out error) {

	if p == nil {
		return fmt.Errorf("Empty program")
	}

	shapesNames := slices.Collect(maps.Keys(doc.shapeNames))

	// for i := range shapesNames {
	// 	shapesNames[i] = fmt.Sprint(shapesNames[i], "\\", 1)
	// }

	var derivableGeneralAtoms []string
	var generalBodyAtoms []string

	test := func(atom RuleAtom) bool {
		return atom.Kind == AtomGeneral &&
			slices.Contains(shapesNames, atom.Pred.Value.RawValue())
	}

	// check for shape atom arities
	{

	outer:
		for _, rule := range (*p).Rules {

			// check if shape name in head
			if rule.Head != nil {

				if test(*rule.Head) && len(rule.Head.Args) != 1 {
					out = fmt.Errorf("Shape atom of incorrect arity: %s", rule.Head.StringGeneral(true))
					break outer
				}
				if !test(*rule.Head) && rule.Head.Kind == AtomGeneral {
					derivableGeneralAtoms = append(derivableGeneralAtoms, fmt.Sprint(rule.Head.Pred.StringGeneral(true), "\\", len(rule.Head.Args)))
				}

			}

			// check for shape atoms in body

			for i := range rule.Body.Atoms {
				if test(rule.Body.Atoms[i]) {

					if len(rule.Body.Atoms[i].Args) != 1 {
						out = fmt.Errorf("Shape atom of incorrect arity: %s", rule.Body.Atoms[i].StringGeneral(true))
						break outer
					}

					shape := doc.shapeNames[rule.Body.Atoms[i].Pred.Value.RawValue()]

					rule.Body.Atoms[i].Kind = AtomShape // mark the body atom as a shape atom
					rule.Body.Atoms[i].Pred = RuleTerm{Kind: TermSymbol, Name: shape.GetLogName(), Value: rule.Body.Atoms[i].Pred.Value}

				} else if rule.Body.Atoms[i].Kind == AtomGeneral {
					generalBodyAtoms = append(generalBodyAtoms, fmt.Sprint(rule.Body.Atoms[i].Pred.StringGeneral(true), "\\", len(rule.Body.Atoms[i].Args)))
				}

			}

			for i := range rule.Body.NegatedAtoms {
				if test(rule.Body.NegatedAtoms[i]) {

					if len(rule.Body.NegatedAtoms[i].Args) != 1 {
						out = fmt.Errorf("Shape atom of incorrect arity: %s", rule.Body.NegatedAtoms[i].StringGeneral(true))
						break outer
					}

					shape := doc.shapeNames[rule.Body.NegatedAtoms[i].Pred.Value.RawValue()]

					rule.Body.NegatedAtoms[i].Kind = AtomShape // mark the body atom as a shape atom
					rule.Body.NegatedAtoms[i].Pred = RuleTerm{Kind: TermSymbol, Name: shape.GetLogName(), Value: rule.Body.NegatedAtoms[i].Pred.Value}

				} else if rule.Body.NegatedAtoms[i].Kind == AtomGeneral {
					generalBodyAtoms = append(generalBodyAtoms, fmt.Sprint(rule.Body.NegatedAtoms[i].Pred.StringGeneral(true), "\\", len(rule.Body.NegatedAtoms[i].Args)))
				}
			}

		}
	}

	if out == nil {

		// transform shape atoms in head to triple atoms
		for i := range p.Rules {
			if p.Rules[i].Head != nil && test(*p.Rules[i].Head) && p.Rules[i].Head.Kind == AtomGeneral {
				// form the atom triple
				object := p.Rules[i].Head.Pred
				predicate := constTerm(rdf.Resource{URI: _rdf + "type"})
				subject := p.Rules[i].Head.Args[0]

				p.Rules[i].Head = &RuleAtom{
					Kind: AtomTriple,
					Pred: predicate,
					Args: []RuleTerm{subject, object},
				}
			}

		}

		// warning of general atoms that cannot be derived

		for _, bodyAtom := range slices.Compact(slices.Sorted(slices.Values(generalBodyAtoms))) {
			if !slices.Contains(derivableGeneralAtoms, bodyAtom) {
				fmt.Fprintln(os.Stderr, "Warning: The body atom ", bodyAtom, " never occurs in the head of a rule, and cannot be derived. Missing rule/typo?")
			}
		}
	}

	return out
}
