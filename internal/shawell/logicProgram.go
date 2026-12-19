package shawell

import (
	"errors"
	"fmt"
	"log"
	"runtime"
	"sort"
	"strings"

	rdf "github.com/cem-okulmus/rdf2go-1"

	"github.com/alecthomas/participle/lexer"
	"github.com/alecthomas/participle/lexer/ebnf"
)

var clingoCmd []string // to be defined in main()

// the hardcoded address to DLV
var dlv = func() string {
	if runtime.GOOS == "windows" {
		return "bin/dlv.exe"
	}
	return "bin/dlv"
}()
var demoLP bool

var (
	renameMap  map[rdf.Term]string
	reverseMap map[string]rdf.Term
)

// rewrite generates a unique term identifier for an RDF term that hasn't been encoded yet.
// Maintains bidirectional mappings between original terms and their encoded identifiers.
func rewrite(term rdf.Term) string {
	if demoLP {
		return term.RawValue()
	}

	// check if already encoded
	if encoding, ok := renameMap[term]; ok {
		return encoding
	}

	var prefix string
	switch v := term.(type) {
	case rdf.Resource:
		prefix = "iri" // these must be lower-case, since they are constants (in DLV syntax)!
	case rdf.BlankNode:
		prefix = "blank"
	case rdf.Literal:
		prefix = "literal"
	default:
		fmt.Println("Type of term is: ", v)
		log.Panicln("Unknown type of rdf.Term.")
		// 	prefix = "Xerm"
	}

	newTerm := fmt.Sprint(prefix, theCount)
	theCount++

	reverseMap[newTerm] = term
	renameMap[term] = newTerm

	return newTerm
}

// // decode reconstructs an rdf.Term from an encoded string produced by rewrite.
// // It uses the prefix ("iri", "blank", "literal") to determine the concrete type
// // and looks up the original raw value in renameMap.
// func decode(encoded string) (rdf.Term, bool) {
// 	raw, present := renameMap[encoded]

// 	if present == false {
// 		return nil, present
// 	}
// 	switch {
// 	case strings.HasPrefix(encoded, "iri"):
// 		return rdf.NewResource(raw), present
// 	case strings.HasPrefix(encoded, "blank"):
// 		return rdf.NewBlankNode(raw), present
// 	case strings.HasPrefix(encoded, "literal"):
// 		return rdf.NewLiteral(raw), present
// 	case strings.HasPrefix(encoded, "term"):
// 		log.Panicln("Old term encoding still used somewhere.")
// 		return nil, present
// 	default: // in this case, res is being used to create a new IRI from a rawValue string
// 		log.Panicln("Illformated string present in renameMap: ", encoded)
// 		return nil, present
// 	}
// }

// serialisedRule represents the serialised logic program
// type serialisedRule struct {
// 	head string
// 	body []string
// }

// // rewrite updates all occurrences of a substring in both the head and body of a rule.
// func (r serialisedRule) rewrite(replace, with string) serialisedRule {
// 	head := strings.ReplaceAll(r.head, replace, with)
// 	body := make([]string, len(r.body))
// 	copy(body, r.body)

// 	for i := range r.body {
// 		body[i] = strings.ReplaceAll(body[i], replace, with)
// 	}

// 	return serialisedRule{head: head, body: body}
// }

// type serialisedProgram struct {
// 	rules []serialisedRule
// }

// func (p serialisedProgram) Merge(other serialisedProgram) (out serialisedProgram) {
// 	out.rules = make([]serialisedRule, len(p.rules))
// 	copy(out.rules, p.rules)

// 	out.rules = append(out.rules, other.rules...)
// 	return out
// }

// // IsEmpty returns true if the logic program contains no rules.
// func (p serialisedProgram) IsEmpty() bool {
// 	return len(p.rules) == 0
// }

const (
	MaxUint = ^uint(0)
	MaxInt  = int(MaxUint >> 1)
)

type LPAnswer struct {
	Negation  string   `parser:" @\"-\"? "`
	Predicate string   `parser:" @(Number|Ident|String) "`
	Constant  []string `parser:"\"(\" [ @(Number|Ident|String) { \",\" @(Number|Ident|String) } ] \")\""`
}

type LPOutput struct {
	Answers          []LPAnswer `parser:" \"True:\" \"{\" ( @@ \",\"?)* \"}\" "`
	UndefinedAnswers []LPAnswer `parser:" \"Undefined:\" \"{\" ( @@ \",\"?)* \"}\" "`
}

// ToTables converts a LP output into a slice of result tables, one per arity level.
// Each row contains [decoded_predicate, decoded_arg0, ...]; predicate is column 0.
func (d LPOutput) ToTables() (out []Table[rdf.Term]) {
	arityMap := make(map[int][][]string)

	for i := range d.Answers {

		if d.Answers[i].Negation != "" {
			continue // skip negated results
		}

		p, v := d.Answers[i].Predicate, d.Answers[i].Constant

		arity := len(v) + 1
		tuple := []string{p}
		tuple = append(tuple, v...)

		prev, ok := arityMap[arity]
		if !ok {
			arityMap[arity] = [][]string{tuple}
		} else {
			arityMap[arity] = append(prev, tuple)
		}
	}

	for k, v := range arityMap {
		var tmp TableSimple[rdf.Term]

		header := []string{"predicate"}

		for i := range k - 1 {
			header = append(header, fmt.Sprint("argument ", i))
		}

		tmp.header = append(tmp.header, header...)

		// fmt.Println("Map content")
		// for k, v := range renameMap {
		// 	fmt.Println("Key ", k, " Value ", v)
		// }

		for i := range v {
			var actualTuple []rdf.Term

			for num, c := range v[i] {

				// column 0 used for the predicate -> never encoded hence nothing to decode
				if num == 0 {
					actualTuple = append(actualTuple, rdf.NewResource(c))
				} else {
					decoded, present := reverseMap[c]

					if !present {
						actualTuple = append(actualTuple, rdf.NewResource(c))
					} else {
						actualTuple = append(actualTuple, decoded)
					}

				}

			}

			tmp.content = append(tmp.content, actualTuple)
		}

		out = append(out, &tmp)
	}

	return out
}

// UndefinedToTables converts the Undefined set of a LP output into tables, one per arity level.
func (d LPOutput) UndefinedToTables() (out []Table[rdf.Term]) {
	arityMap := make(map[int][][]string)

	for i := range d.UndefinedAnswers {
		if d.UndefinedAnswers[i].Negation != "" {
			continue
		}
		p, v := d.UndefinedAnswers[i].Predicate, d.UndefinedAnswers[i].Constant
		arity := len(v) + 1
		tuple := []string{p}
		tuple = append(tuple, v...)
		prev, ok := arityMap[arity]
		if !ok {
			arityMap[arity] = [][]string{tuple}
		} else {
			arityMap[arity] = append(prev, tuple)
		}
	}

	for k, v := range arityMap {
		var tmp TableSimple[rdf.Term]
		header := []string{"predicate"}
		for i := range k - 1 {
			header = append(header, fmt.Sprint("argument ", i))
		}
		tmp.header = append(tmp.header, header...)
		for i := range v {
			var actualTuple []rdf.Term
			for num, c := range v[i] {
				// column 0 used for the predicate -> never encoded hence nothing to decode
				if num == 0 {
					actualTuple = append(actualTuple, rdf.NewResource(c))
				} else {
					decoded, present := reverseMap[c]

					if !present {
						actualTuple = append(actualTuple, rdf.NewResource(c))
					} else {
						actualTuple = append(actualTuple, decoded)
					}

				}
			}
			tmp.content = append(tmp.content, actualTuple)
		}
		out = append(out, &tmp)
	}
	return out
}

type solveStatus int

const (
	satisfiable solveStatus = iota
	unsatisfiable
	unknown
)

type ClingoOutput struct {
	Answers   []LPAnswer `parser:" ( !(\"Answer:\" | \"SATISFIABLE\" | \"UNSATISFIABLE\" | \"UNKNOWN\" | \"OPTIMUM\") )* ( \"Answer:\" (Number|Ident) \"(\" (!\")\")* \")\" @@* )? "`
	Status    string     `parser:" @(\"SATISFIABLE\" | \"UNSATISFIABLE\" | \"UNKNOWN\" | \"OPTIMUM\" \"FOUND\") "`
	TimeLimit bool       `parser:" @(\"TIME\" \"LIMIT\")? ( !\"Models\" )* "`
	Models    string     `parser:" \"Models\" \":\" @(Number|Ident) "`
	Rest      []string   `parser:" ( !\"\" )* "`
}

var graphLexer = lexer.Must(ebnf.New(`
    Comment = ("%" | "//") { "\u0000"…"\uffff"-"\n" } .
    Ident = (digit| alpha | "_") { Punct |  "_" | alpha | digit } .
    String = "\"" { "\u0000"…"\uffff"-"\""-"\\" | "\\" any } "\"" .
    Number = [ "-" | "+" ] ("." | digit) { "." | digit } .
    Punct = "." | ";"  | "_" | ":" | "!" | "?" | "\\" | "/" | "=" | "[" | "]" | "'" | "$" | "<" | ">" | "-" | "+" | "~" | "@" | "*" | "\""  .
    Parenthesis = "(" | ")"  | "," | "{" | "}".
    Whitespace = " " | "\t" | "\n" | "\r" .
    alpha = "a"…"z" | "A"…"Z" .
    digit = "0"…"9" .
    any = "\u0000"…"\uffff" .
    `))

// runClingo invokes clingo and returns the parsed output.
// When debug is true the raw Clingo output is printed, passed through DecodedString.
// func (p serialisedProgram) runClingo(debug bool) (LPOutput, solveStatus) {
// 	if p.IsEmpty() {
// 		return LPOutput{}, satisfiable
// 	}

// 	args := []string{"--verbose=1", "--quiet=1,2,2", "--warn=none"} // do not use enum mode brave, since we need a single model to satisfy all targets

// 	shapes := make(map[string]bool)
// 	// determine the list of shape atoms to pass to clingo as show lines

// 	for _, r := range p.rules {
// 		name, _, _ := strings.Cut(r.head, "(")
// 		name = strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(name), "{"))
// 		if strings.HasPrefix(name, "shape") && !strings.HasSuffix(name, "intern") {
// 			shapes[name] = true
// 		}
// 	}

// 	cmd := exec.Command(clingoCmd[0], append(clingoCmd[1:], args...)...)
// 	var outputLP strings.Builder
// 	outputLP.WriteString(p.String())

// 	// write this in case the following loop is empty, to ensure syntactic correctness
// 	fmt.Fprintf(&outputLP, "#show. \n")

// 	for s := range shapes {
// 		fmt.Fprint(&outputLP, "#show ", s, "/1 .\n")
// 	}
// 	cmd.Stdin = strings.NewReader(outputLP.String())
// 	var stderr bytes.Buffer
// 	cmd.Stderr = &stderr

// 	out, err := cmd.Output()
// 	outString := string(out)

// 	var exitErr *exec.ExitError
// 	if err != nil && !errors.As(err, &exitErr) {
// 		check(err) // clingo could not be started
// 	}

// 	if debug {
// 		fmt.Println("----\n\n", DecodedString(outString), "\n\n-------")
// 	}

// 	parser := participle.MustBuild(&ClingoOutput{}, participle.UseLookahead(1), participle.Lexer(graphLexer),
// 		participle.Elide("Comment", "Whitespace"))

// 	// set max size for matchings in participle
// 	participle.MaxIterations = MaxInt

// 	var parsedClingoOutput ClingoOutput
// 	err = parser.ParseString(outString, &parsedClingoOutput)
// 	if err != nil {
// 		fmt.Println("----\n\n", outputLP.String(), "\n\n-------")
// 		log.Panicln("input for parser: ", outString, "\n \n", err)
// 	}

// 	var solveStatus solveStatus

// 	if strings.Contains(parsedClingoOutput.Status, "UNSATISFIABLE") {
// 		solveStatus = unsatisfiable
// 	} else if strings.Contains(parsedClingoOutput.Status, "UNKNOWN") {
// 		if !parsedClingoOutput.TimeLimit { // a syntax error or similar, not an interrupted search
// 			fmt.Fprintln(os.Stderr, "Clingo failed:\n", stderr.String())
// 			os.Exit(1)
// 		}
// 		solveStatus = unknown
// 	} else if strings.Contains(parsedClingoOutput.Status, "SATISFIABLE") {
// 		solveStatus = satisfiable
// 	} else { // unrecognised SATUS
// 		log.Panicln("Got unrecognised STATUS from clingo: ", parsedClingoOutput.Status)
// 	}

// 	return LPOutput{
// 		Answers: parsedClingoOutput.Answers,
// 	}, solveStatus
// }

// runDLV invokes DLV under well-founded semantics and returns the parsed output.
// When debug is true the raw DLV output is printed, passed through DecodedString.
// func (p serialisedProgram) runDLV(debug bool, nofacts bool) LPOutput {
// 	if p.IsEmpty() {
// 		return LPOutput{}
// 	}

// 	args := []string{"--wellfounded"}
// 	if nofacts {
// 		args = []string{"--wellfounded", "--no-facts"}
// 	}

// 	cmd := exec.Command(dlv, args...)
// 	outLP := p.String()
// 	cmd.Stdin = strings.NewReader(outLP)

// 	out, err := cmd.CombinedOutput()
// 	outString := string(out)

// 	if strings.Contains(outString, "INCOHERENT") {
// 		fmt.Fprintln(os.Stderr, "DLV semantic error: the logic program is incoherent (no model exists).")
// 		fmt.Fprintln(os.Stderr, "DLV output:\n", outString)
// 		os.Exit(1)
// 	}
// 	if strings.Contains(outString, "Safety Error") {
// 		fmt.Fprintln(os.Stderr, "DLV semantic error: safety violation detected (a variable appears only under negation without a positive occurrence).")
// 		fmt.Fprintln(os.Stderr, "DLV output:\n", outString)
// 		os.Exit(1)
// 	}

// 	check(err)

// 	if debug {
// 		fmt.Println("----\n\n", DecodedString(outString), "\n\n-------")
// 	}

// 	parser := participle.MustBuild(&LPOutput{}, participle.UseLookahead(1), participle.Lexer(graphLexer),
// 		participle.Elide("Comment", "Whitespace"))

// 	// set max size for matchings in participle
// 	participle.MaxIterations = MaxInt

// 	var parsedDLVOutput LPOutput
// 	err = parser.ParseString(outString, &parsedDLVOutput)
// 	if err != nil {
// 		fmt.Println("----\n\n", outLP, "\n\n-------")
// 		log.Panicln("input for parser: ", outString, "\n \n", err)
// 	}

// 	return parsedDLVOutput
// }

// Answer sends the logic program to DLV configured for well-founded semantics or clingo and returns the computed interpretation.
// Returns (true tables, undefined tables), each grouped by predicate arity.
// func (p serialisedProgram) Answer(debug bool, nofacts bool, semantics Semantics) ([]Table[rdf.Term], []Table[rdf.Term], solveStatus) {

// 	var out LPOutput
// 	var solveStatus solveStatus
// 	switch semantics.(type) {
// 	case WellFounded:
// 		out = p.runDLV(debug, nofacts)
// 		solveStatus = satisfiable
// 	case StableBrave, StableCautious, SupportedBrave, SupportedCautious:
// 		out, solveStatus = p.runClingo(debug)
// 	default:
// 		log.Panicln("Unknown semantics or not yet implemented: ", semantics)
// 	}

// 	if p.IsEmpty() {
// 		return []Table[rdf.Term]{}, []Table[rdf.Term]{}, solveStatus
// 	}
// 	return out.ToTables(), out.UndefinedToTables(), solveStatus
// }

// String returns a string representation of the logic program with all rules.
// func (p serialisedProgram) String() string {
// 	var sb strings.Builder

// 	for _, r := range p.rules {
// 		if len(r.body) > 0 { // rule
// 			body := slices.Compact(slices.Sorted(slices.Values(r.body))) // a sorted copy, without duplicates
// 			fmt.Fprint(&sb, r.head, " :- ", strings.Join(body, ", "), ".\n")
// 		} else { // fact
// 			fmt.Fprint(&sb, r.head, ". \n")
// 		}
// 	}

// 	return sb.String()
// }

// DecodedString returns a human-readable string representation of the logic program
// where each encoded term (e.g. iri0, literal3) is replaced by its original RDF value.
// Keys are applied longest-first to prevent partial-match corruption (e.g. iri10 vs iri1).
// Note: intended for debug use only; may mis-decode if original values contain encoded-looking substrings (e.g. "http://ex.org/iri1" ).
func DecodedString(encoded string) string {

	// collect keys sorted by descending length
	keys := make([]string, 0, len(reverseMap))
	for k := range reverseMap {
		keys = append(keys, k)
	}

	sort.Slice(keys, func(i, j int) bool { return len(keys[i]) > len(keys[j]) })

	for _, k := range keys {
		encoded = strings.ReplaceAll(encoded, k, reverseMap[k].RawValue())
	}

	return abbr(encoded)
}

var (
	qual    = 1
	xoneVar = 1
	orVar   = 1
)

func addCountingRules(minVal, maxVal int, mark, atLeast string, qualHead RuleAtom, ref string, valuesSlice []rdf.Term, siblingRefs []string) (out []Rule) {
	var tmp RuleBody

	if minVal != 0 {
		if maxVal != -1 {
			// tmp = fmt.Sprint(atLeast, "Un(", minVal, "), not ", atLeast, "Un(", maxVal+1, ")")
			tmp = RuleBody{
				Atoms:        []RuleAtom{symAtom(atLeast+"Un", intTerm(minVal))},
				NegatedAtoms: []RuleAtom{symAtom(atLeast+"Un", intTerm(maxVal+1))},
			}
		} else {
			// tmp = fmt.Sprint(atLeast, "Un(", minVal, ")")
			tmp = RuleBody{
				Atoms: []RuleAtom{symAtom(atLeast+"Un", intTerm(minVal))},
			}
		}
	} else {
		if maxVal != -1 {
			// tmp = fmt.Sprint("not ", atLeast, "Un(", maxVal+1, ")")
			tmp = RuleBody{
				NegatedAtoms: []RuleAtom{symAtom(atLeast+"Un", intTerm(maxVal+1))},
			}
		} else {
			tmp = RuleBody{} // empty since trivially satisfied
		}
	}

	qualifiedRule := Rule{
		Head: &qualHead,
		Body: tmp,
	}

	// if tmp.Len() == 0 { // make rule body empty when the tmp body is just ""
	// 	qualifiedRule.Body = RuleBody{}
	// }

	Zero := intTerm(0)
	One := intTerm(1)

	out = append(out, qualifiedRule)
	// attach facts to values to mark for counting
	for i, v := range valuesSlice {

		if i == 0 {
			tmpHead := symAtom(mark, Zero, constTerm(v))
			out = append(out,
				Rule{
					Head: &tmpHead,
				},
			)
			if i != len(valuesSlice)-1 {
				tmpHead := symAtom(mark, constTerm(v), constTerm(valuesSlice[i+1]))
				out = append(out,
					Rule{
						Head: &tmpHead,
					},
				)
			}

		} else if i == len(valuesSlice)-1 {
			tmpHead := symAtom(mark, constTerm(v), One)
			out = append(out,
				Rule{
					Head: &tmpHead,
				},
			)
		} else {
			tmpHead := symAtom(mark, constTerm(v), constTerm(valuesSlice[i+1]))

			out = append(out,
				Rule{
					Head: &tmpHead,
				},
			)
		}
	}

	// AtLeastRules

	X := varTerm("X")
	Y := varTerm("Y")
	Z := varTerm("Z")

	tmpHead := symAtom(atLeast, X, Zero)
	out = append(out, Rule{
		// head: fmt.Sprint(atLeast, "(X,0)"),
		Head: atomPtr(tmpHead),
		// body: []string{fmt.Sprint(mark, "(0,X)")},
		Body: RuleBody{
			Atoms: []RuleAtom{symAtom(mark, Zero, X)},
		},
	})
	// fmt.Sprint(mark, "(0,X) "),
	// fmt.Sprint(ref, "(X)"),
	body := RuleBody{
		Atoms: []RuleAtom{symAtom(mark, Zero, X), symAtom(ref, X)},
	}
	for _, sib := range siblingRefs {
		// bodyBase1 = append(bodyBase1, fmt.Sprint("not ", sib, "(X)"))
		body.AddNeg(symAtom(sib, X))
	}
	tmpHead = symAtom(atLeast, X, One)
	out = append(out, Rule{
		Head: atomPtr(tmpHead),
		Body: body,
	})

	tmpHead = symAtom(atLeast, Y, Z)
	out = append(out, Rule{
		Head: atomPtr(tmpHead),
		Body: RuleBody{
			Atoms: []RuleAtom{symAtom(mark, X, Y), symAtom(atLeast, X, Z)},
		},
	})
	bodyStep := RuleBody{
		Atoms: []RuleAtom{symAtom(mark, X, Y), symAtom(atLeast, X, Z), symAtom(ref, Y)},
	}
	for _, sib := range siblingRefs {
		// bodyStep = append(bodyStep, fmt.Sprint("not ", sib, "(Y)"))
		bodyStep.AddNeg(symAtom(sib, Y))
	}
	tmpTerm := varTerm("Z")
	tmpTerm.Offset = 1
	tmpHead = symAtom(atLeast, Y, tmpTerm)
	out = append(out, Rule{
		Head: atomPtr(tmpHead),
		Body: bodyStep,
	})

	tmpHead = symAtom(atLeast+"Un", Y)
	out = append(out, Rule{
		Head: atomPtr(tmpHead),
		Body: RuleBody{
			Atoms: []RuleAtom{symAtom(atLeast, X, Y)},
		},
	})

	return out
}

// GetLogNameFromQualName is meant to transform a LogName into a QualName. Edge case: sometimes the attribute
// check is already in QualName, so in that case we just return it again.
func (s ShaclDocument) GetLogNameFromQualName(name string) (string, error) {

	for _, v := range s.shapeNames {
		switch vType := v.(type) {
		case *PropertyShape:
			if v.GetQualName() == name || v.GetLogName() == name {
				return v.GetLogName(), nil
			}
			test := NodeShape{}
			test.id = vType.id
			if test.GetQualName() == name || test.GetLogName() == name {
				return v.GetLogName(), nil
			}
		case *NodeShape:
			if v.GetQualName() == name || v.GetLogName() == name {
				return v.GetLogName(), nil
			}
		}
	}

	return "", errors.New("no shape with this qualname found: " + name)
}

// TableToLP converts a table representation of conditional answers into logic program rules.
// Each row in the table becomes facts or rules in the generated program.
func (s ShaclDocument) TableToLP(tablePreCast Table[rdf.Term], deps []dependency, internalDeps bool) (out Program) {
	table, ok := tablePreCast.(*GroupedTable[rdf.Term])
	if !ok {
		log.Panicln("Passed a non-group Tabled")
	}

	// fmt.Println("Transforming table: ", table.GetHeader())

	header := table.GetHeader()
	table.Regroup()

	if len(table.group) < 1 && !internalDeps {
		log.Panicln("Not provided a conditional table")
	}

	// if internalDeps {
	// }

	// need to this nonsense, since the head variable needs more complex logic to handle (sadly)
	headerName, err := s.GetLogNameFromQualName(header[0])
	check(err)

	v := varTerm("VAR")

	// head := headerName + " (  VAR )"
	headAtom := symAtom(headerName, v)
	var body RuleBody

	depMap := make(map[int]int)
	attrMap := make(map[int][]int)

	numMatched := 0

	if internalDeps {
		// body = append(body, headerName+"intern(  VAR )")
		body.AddPos(symAtom(headerName+"intern", v))

		for i := range deps {
			if !deps[i].external {
				depMap[i] = 0
				attrMap[0] = append(attrMap[0], i)
				numMatched++
			}
		}
	}

	for j, attr := range header {
		// attrProper := strings.ReplaceAll(attr, "group", "") // remove the "group"
		if j == 0 {
			continue // skip this for the main elemnet
		}

		// need to this nonsense, since the head variable needs more complex logic to handle (sadly)
		attrName, err := s.GetLogNameFromQualName(attr)
		check(err)

		// body = append(body, attrName+"( VAR )")
		body.AddPos(symAtom(attrName, v))

		matchingDepFound := false
		for i := range deps {
			// if dep[i]

			if deps[i].origin == attr {
				_, ok := depMap[i]
				if ok {
					log.Panicln("multiple appearances of attr ", attr, " in header")
				}
				matchingDepFound = true
				depMap[i] = j
				attrMap[j] = append(attrMap[j], i)
				numMatched++
			}
		}

		if !matchingDepFound {

			s.debug = true
			fmt.Println(s)

			fmt.Println("Header: ", header)
			fmt.Println("Dep origins: len(", len(deps), ") ")
			for i := range deps {
				fmt.Print(deps[i].origin, " ", "external: ", deps[i].external)
				fmt.Println("Comp res", deps[i].origin == attr)
			}
			log.Panicln("\nfor attribute ", attr, " there is no matching dependency")
		}
	}

	if numMatched != len(deps) {
		log.Panicln("Couldn't find a matching attribute for every dep")
	}

	generalRule := Rule{
		Head: &headAtom,
		Body: body,
	}

	// fmt.Println("Gotten general rule", generalRule)

	// check if generalRule contains its own head in the body, if so skip this rule alltogether
	// selfRule := slices.Contains(body, headerName+"( VAR )")
	// selfRule := body.Contains(symAtom(headerName, v))

	selfRule := generalRule.IsSelfRule()

	if len(table.group) < 1 {

		iterChan := table.IterTargets()

		for element := range iterChan {
			// generalRuleNew := generalRule.rewrite("VAR", rewrite(element))

			generalRuleNew := generalRule.Rewrite("VAR", constTerm(element))
			if !selfRule {
				out.Rules = append(out.Rules, generalRuleNew)
			}
			// var tempRules []serialisedRule // collection of all rules generated so far
			// expandRules for target if InternDep
			tempRules := expandRules([]rdf.Term{element}, attrMap[0], deps, symTerm(headerName+"intern"), constTerm(element))

			out.Add(tempRules...)
		}
	} else {
		for element, groupMap := range table.group {
			// element := row[0].RawValue()

			generalRuleNew := generalRule.Rewrite("VAR", constTerm(element))
			// generalRuleNew := generalRule.rewrite("VAR", rewrite(element))

			if !selfRule {
				out.Add(generalRuleNew)
			}

			var tempRules []Rule // collection of all rules generated so far

			// expandRules for target if InternDep
			if internalDeps {
				tempRules = expandRules([]rdf.Term{element}, attrMap[0], deps, symTerm(headerName+"intern"), constTerm(element))
			}

			// for _, groupMap := range  {
			for index, values := range groupMap {
				headerIndexName, err := s.GetLogNameFromQualName(header[index])
				check(err)

				tempRules = append(tempRules, expandRules(values, attrMap[index], deps, symTerm(headerIndexName), constTerm(element))...)
			}
			// }

			out.Add(tempRules...)
		}
	}

	return out
}

// FactsToLP converts a unary table (single column) of facts into logic program facts.
// Panics if the input table has more than one column.
func (s ShaclDocument) FactsToLP(table Table[rdf.Term]) (out Program) {
	header := table.GetHeader()
	if len(header) != 1 {
		log.Panic("FactsToLP requires unary table as input.")
	}

	// need to this nonsense, since the head variable needs more complex logic to handle (sadly)
	headerName, err := s.GetLogNameFromQualName(header[0])
	check(err)

	for row := range table.IterRows() {
		tmpHead := symAtom(headerName, constTerm(row[0]))
		out.Add(Rule{Head: &tmpHead})
	}

	return out
}

// GetOneLP generates a logic program encoding all constraints for a single named shape.
// Returns the combined program with facts and rules for the shape and its dependencies.
func (s ShaclDocument) GetOneLP(name string) (out Program) {
	if !s.answered {
		log.Panicln("Cannot produce logic programs, before conditional answers have been computed.")
	}

	shape, ok := s.shapeNames[name]

	if !ok {
		log.Panicln("Provided shape name does not exist in document.")
	}

	condTable, ok := s.condAnswers[name]

	// fmt.Println("~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~")
	// fmt.Println("~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~")
	// fmt.Println("Cond Table used in LP transformation; shape ", name)
	// fmt.Println("Table: \n ", condTable)
	// fmt.Println("~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~")
	// fmt.Println("~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~")

	if !ok { // no cond Table means there is nothing to do
		return out
	}

	deps := shape.GetDeps()

	areInternalDeps := false

	for i := range deps {
		if !deps[i].external {
			areInternalDeps = true
		}
	}
	if condTable.Len() == 0 {
		return out // empty program, since nothing in Table
	}

	// check if it is indeed a conditional table
	if len(condTable.GetHeader()) == 1 && !areInternalDeps {
		// fmt.Println("Shape: ", name, " had already uncond Table.")
		return s.FactsToLP(condTable)
	}

	// fmt.Println("For shape ", name, " computing LP with deps ", deps)
	return s.TableToLP(condTable, deps, areInternalDeps)
}

// GetAllLPs generates a logic program encoding all constraints for all shapes in the document.
// Returns a unified program that can be sent to the DLV solver.
func (s ShaclDocument) GetAllLPs() (out Program) {
	for name, value := range s.shapeNames {

		// fmt.Println("Producing LP for shape ", value.GetQualName())

		if !value.IsActive() {
			continue
		}

		outTmp := s.GetOneLP(name)

		// fmt.Println("For shape ", value.GetQualName(), " I got the program ", outTmp, "  with ", len(outTmp.rules))

		out.Rules = append(out.Rules, outTmp.Rules...)
	}

	return out
}

// GetTargetConstraintsLP generates a logic program encoding all constraints for all target shapes in the document.
// For every target atom t, it will add a rule of the form :- not t. to ensure that the target is satisfied in the stable model.
func (s *ShaclDocument) GetTargetConstraintsLP(ep endpoint) (out Program) {

	s.MaterialiseTargets(ep)

	for name, value := range s.shapeNames {

		// ignore shapes set to inactive, as they should be ignored for the purpose of validation
		if !value.IsActive() {
			continue
		}

		targetTable := s.targets[name]

		// this may produce dupliate entries, but that will not affect the logic program, since duplicates are ignored by the solver
		for row := range targetTable.IterRows() {
			// out.rules = append(out.rules, serialisedRule{head: "", body: []string{fmt.Sprint("not ", value.GetLogName(), "(", rewrite(row[0]), ")")}})

			out.Add(Rule{Body: RuleBody{
				NegatedAtoms: []RuleAtom{symAtom(value.GetLogName(), constTerm(row[0]))},
			}})
		}

	}

	return out
}

// GetTargetConstraintsLPCautious encodes a logic program to check that an LP cannot always satisfy all shape targets
// at the same time. This is used for the stable cautious check, as part of its first call
func (s *ShaclDocument) GetTargetConstraintsLPCautious(ep endpoint) (out Program) {

	s.MaterialiseTargets(ep)

	var allShapeTrueAtoms []RuleAtom

	for name, value := range s.shapeNames {

		// ignore shapes set to inactive, as they should be ignored for the purpose of validation
		if !value.IsActive() {
			continue
		}

		targetTable := s.targets[name]
		var allRewrittenTargetAtoms []RuleAtom

		for row := range targetTable.IterRows() {
			// allRewrittenTargetAtoms = append(allRewrittenTargetAtoms, value.GetLogName()+"("+rewrite(row[0])+")")
			allRewrittenTargetAtoms = append(allRewrittenTargetAtoms, symAtom(value.GetLogName(), constTerm(row[0])))
		}

		// for shape S: tgt + S is true iff all its targetAtoms are of shape S

		tmpHead := symAtom("tgt" + value.GetLogName()) // atom with empty arg list

		// out.rules = append(out.rules, Rule{head: "tgt" + value.GetLogName(), body: allRewrittenTargetAtoms})
		out.Add(Rule{Head: &tmpHead, Body: RuleBody{Atoms: allRewrittenTargetAtoms}})

		// allShapeTrueAtoms = append(allShapeTrueAtoms, "tgt"+value.GetLogName())
		allShapeTrueAtoms = append(allShapeTrueAtoms, tmpHead)
	}

	if len(allShapeTrueAtoms) == 0 {
		return Program{}
	}

	// constraint: do not make all shapes true at the same time
	out.Rules = append(out.Rules, Rule{Body: RuleBody{Atoms: allShapeTrueAtoms}})

	return out
}

// completion returns a program whose stable models are the supported models of p: every atom h of a shape
// predicate is chosen freely, and is true iff one of its rule bodies holds (Clark completion). Rules for other
// predicates are kept as they are.
// func (p serialisedProgram) completion(shapePreds map[string]bool) (out serialisedProgram) {

// 	bodyMap := make(map[string][][]string)

// 	var order []string // keys in order of first appearance, so the output is deterministic

// 	for _, rule := range p.rules {

// 		key := strings.Join(strings.Fields(rule.head), "")
// 		headAtom, _, found := strings.Cut(key, "(")

// 		if !found || !shapePreds[headAtom] { // unaffected rule, so we keep it as-is
// 			out.rules = append(out.rules, rule)
// 			continue
// 		}

// 		if _, seen := bodyMap[key]; !seen {
// 			order = append(order, key)
// 		}

// 		bodyMap[key] = append(bodyMap[key], rule.body)

// 	}

// 	for _, shape := range order {
// 		bodies := bodyMap[shape]

// 		// each of the original bodies of shape now derive its support atom
// 		for _, body := range bodies {
// 			out.rules = append(out.rules, serialisedRule{
// 				head: "sup_" + shape,
// 				body: body,
// 			})
// 		}

// 		// choice atom
// 		out.rules = append(out.rules, serialisedRule{
// 			head: "{ " + shape + " }",
// 		})

// 		// constraints that force shape atoms and their support to be equivalent
// 		out.rules = append(out.rules, serialisedRule{
// 			body: []string{shape, " not sup_" + shape},
// 		})

// 		out.rules = append(out.rules, serialisedRule{
// 			body: []string{"sup_" + shape, "not " + shape},
// 		})
// 	}

// 	return out
// }
