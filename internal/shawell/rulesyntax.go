package shawell

// rulesyntax.go - Data types and text-based parsing for SHACL 1.2 inference rules
// expressed in standard logic programming (Datalog-for-RDF) notation.
//
// # Syntax
//
// PREFIX declarations (optional, reuse SPARQL/Turtle convention):
//
//	PREFIX ex:  <http://example.com/>
//	PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
//
// A rule has a head (one or more triple templates) and an optional body
// (comma-separated body elements). Rules end with a period '.'.
//
//	# A fact (no body):
//	(?x ex:childOf ?y) .
//
//	# A rule – infer childOf from fatherOf:
//	(?x ex:childOf ?y) :- (?y ex:fatherOf ?x) .
//
//	# Recursive ancestry:
//	(?a ex:ancestorOf ?b) :- (?a ex:ancestorOf ?c), (?c ex:ancestorOf ?b) .
//
//	# Multiple head triples:
//	(?x ex:childOf ?y) (?y ex:parentOf ?x) :- (?y ex:fatherOf ?x) .
//
//	# Negation as failure:
//	(?x ex:hasName ?x) :-
//	    (?x rdf:type ex:Person),
//	    NOT { (?x ex:hasName ?n) } .
//
// # LP-to-SHACL correspondence
//
// This notation corresponds directly to SHACL 1.2 Rules abstract syntax:
//   - Head triple templates  →  srl:head  (triple templates)
//   - Body triple patterns   →  triple pattern elements
//   - NOT { ... }            →  negation elements
//
//  but with extensions, such as general higher-arity atoms

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/alecthomas/participle"
	"github.com/alecthomas/participle/lexer"
	rdf "github.com/cem-okulmus/rdf2go-1"
)

var rlLexer = lexer.Must(lexer.Regexp(`(?P<Comment>(?:#|//|%).*?(?:\n|$))|(?P<Whitespace>\s+)|(?P<Prefix>(?i:PREFIX)\b)|(?P<Not>(?i:NOT)\b)|(?P<Arrow>:-)|(?P<IRIRef><[^>\n]*>)|(?P<PName>(?:[A-Za-z_][A-Za-z0-9_-]*:[A-Za-z0-9_.-]*|:[A-Za-z0-9_.-]+))|(?P<Var>\?[A-Za-z_][A-Za-z0-9_]*)|(?P<String>"(?:[^"\\]|\\.)*"(?:\^\^(?:<[^>\n]*>|(?:[A-Za-z_][A-Za-z0-9_-]*:[A-Za-z0-9_.-]*|:[A-Za-z0-9_.-]+)|[A-Za-z_][A-Za-z0-9_-]*)|@[A-Za-z-]+)?)|(?P<Number>[+-]?(?:\d+(?:\.\d*)?|\.\d+))|(?P<Bool>(?i:true|false)\b)|(?P<Ident>[A-Za-z_][A-Za-z0-9_-]*)|(?P<StratumDecl>\[\d+\])|(?P<CompOp>!=|=)|(?P<Punct>[().,{}])`))

var rlRuleParser = participle.MustBuild(
	&rlRuleAST{},
	participle.Lexer(rlLexer),
	participle.Elide("Whitespace", "Comment"),
	participle.UseLookahead(4),
)

var rlRuleSetParser = participle.MustBuild(
	&rlProgramAST{},
	participle.Lexer(rlLexer),
	participle.Elide("Whitespace", "Comment"),
	participle.UseLookahead(4),
)

type rlTerm struct {
	Var    *string `parser:"  @Var"`
	IRIRef *string `parser:"| @IRIRef"`
	PName  *string `parser:"| @PName"`
	String *string `parser:"| @String"`
	Number *string `parser:"| @Number"`
	Bool   *string `parser:"| @Bool"`
	Ident  *string `parser:"| @Ident"`
}

func (t *rlTerm) toRuleTerm() RuleTerm {
	switch {
	case t.Var != nil:
		return RuleTerm{Kind: TermVariable, Name: strings.TrimPrefix(*t.Var, "?")}
	case t.IRIRef != nil:
		val := rdf.NewResource(*t.IRIRef)
		return RuleTerm{Kind: TermConstant, Value: val}
	case t.PName != nil:
		val := rdf.NewResource(*t.PName)
		return RuleTerm{Kind: TermConstant, Value: val}
	case t.String != nil:
		val := rdf.NewResource(*t.String)

		return RuleTerm{Kind: TermConstant, Value: val}
	case t.Number != nil:
		val, err := strconv.Atoi(*t.Number)
		check(err)
		return RuleTerm{Kind: TermInteger, Int: val}
	case t.Bool != nil:
		val := rdf.NewResource(strings.ToLower(*t.Bool))
		return RuleTerm{Kind: TermConstant, Value: val}
	default:
		val := rdf.NewResource(*t.Ident)
		return RuleTerm{Kind: TermConstant, Value: val}
	}
}

type rlFunctor struct {
	IRIRef *string `parser:"  @IRIRef"`
	PName  *string `parser:"| @PName"`
	Ident  *string `parser:"| @Ident"`
}

func (f *rlFunctor) toRuleTerm() RuleTerm {
	switch {
	case f.IRIRef != nil:
		val := rdf.NewResource(*f.IRIRef)
		return RuleTerm{Kind: TermConstant, Value: val}
	case f.PName != nil:
		val := rdf.NewResource(*f.PName)
		return RuleTerm{Kind: TermConstant, Value: val}
	default:
		val := rdf.NewResource(*f.Ident)
		return RuleTerm{Kind: TermConstant, Value: val}
	}
}

type rlParenTripleAtom struct {
	Subject   *rlTerm `parser:"\"(\" @@"`
	Predicate *rlTerm `parser:"@@"`
	Object    *rlTerm `parser:"@@ \")\""`
}

type rlBareTripleAtom struct {
	Subject   *rlTerm `parser:"@@"`
	Predicate *rlTerm `parser:"@@"`
	Object    *rlTerm `parser:"@@"`
}

type rlGeneralAtom struct {
	Functor *rlFunctor `parser:"@@ \"(\""`
	Args    []*rlTerm  `parser:"[ @@ { \",\" @@ } ] \")\""`
}

type rlAtomAST struct {
	ParenTriple *rlParenTripleAtom `parser:"  @@"`
	General     *rlGeneralAtom     `parser:"| @@"`
	BareTriple  *rlBareTripleAtom  `parser:"| @@"`
}

func (a *rlAtomAST) toRuleAtom() RuleAtom {
	switch {
	case a.ParenTriple != nil:
		return RuleAtom{
			Kind: AtomTriple,
			Pred: a.ParenTriple.Predicate.toRuleTerm(),
			Args: []RuleTerm{a.ParenTriple.Subject.toRuleTerm(), a.ParenTriple.Object.toRuleTerm()},
		}
	case a.General != nil:
		args := make([]RuleTerm, len(a.General.Args))
		for i, arg := range a.General.Args {
			args[i] = arg.toRuleTerm()
		}
		return RuleAtom{
			Kind: AtomGeneral,
			Pred: a.General.Functor.toRuleTerm(),
			Args: args,
		}
	default:
		return RuleAtom{
			Kind: AtomTriple,
			Pred: a.BareTriple.Predicate.toRuleTerm(),
			Args: []RuleTerm{a.BareTriple.Subject.toRuleTerm(), a.BareTriple.Object.toRuleTerm()},
		}
	}
}

type rlNegation struct {
	Keyword string       `parser:"@Not \"{\""`
	Atoms   []*rlAtomAST `parser:"[ @@ { \",\" @@ } ] \"}\""`
}

// rlComparison represents an equality or inequality constraint in a rule body,
// e.g. ?x != ?y or ?z = "someLiteral".
type rlComparison struct {
	Left  *rlTerm `parser:"@@"`
	Op    string  `parser:"@CompOp"`
	Right *rlTerm `parser:"@@"`
}

func (c *rlComparison) toRuleComparison() RuleComparison {
	op := CompEqual
	if c.Op == "!=" {
		op = CompNotEqual
	}
	return RuleComparison{Left: c.Left.toRuleTerm(), Op: op, Right: c.Right.toRuleTerm()}
}

// rlBodyItem is one element in a rule body: a negation block, a comparison constraint, or a positive atom.
type rlBodyItem struct {
	Negation   *rlNegation   `parser:"  @@"`
	Comparison *rlComparison `parser:"| @@"`
	Atom       *rlAtomAST    `parser:"| @@"`
}

type rlBodyAST struct {
	Items []*rlBodyItem `parser:"@@ { \",\" @@ }"`
}

func (b *rlBodyAST) toBodyElement() RuleBody {
	var atoms, negated []RuleAtom
	var comparisons []RuleComparison
	for _, item := range b.Items {
		if item.Negation != nil {
			for _, a := range item.Negation.Atoms {
				negated = append(negated, a.toRuleAtom())
			}
		} else if item.Comparison != nil {
			comparisons = append(comparisons, item.Comparison.toRuleComparison())
		} else {
			atoms = append(atoms, item.Atom.toRuleAtom())
		}
	}
	return RuleBody{Atoms: atoms, NegatedAtoms: negated, Comparisons: comparisons}
}

type rlRuleTail struct {
	Arrow string     `parser:"@Arrow"`
	Body  *rlBodyAST `parser:" @@ "`
}

type rlRuleAST struct {
	Stratum *string     `parser:"[ @StratumDecl ]"`
	Head    *rlAtomAST  `parser:"@@"`
	Tail    *rlRuleTail `parser:"[ @@ ] \".\""`
}

func (r *rlRuleAST) toRule() Rule {
	out := Rule{Head: atomPtr(r.Head.toRuleAtom())}
	if r.Stratum != nil {
		s := strings.TrimSuffix(strings.TrimPrefix(*r.Stratum, "["), "]")
		if n, err := strconv.Atoi(s); err == nil && n > 0 {
			out.Stratum = n
		}
	}
	if r.Tail == nil {
		return out
	}
	out.Body = r.Tail.Body.toBodyElement()
	return out
}

type rlPrefixDecl struct {
	Keyword string `parser:"@Prefix"`
	Name    string `parser:"@PName"`
	IRI     string `parser:"@IRIRef"`
}

func (p *rlPrefixDecl) toPrefixMapping() (string, string, error) {
	if !strings.HasSuffix(p.Name, ":") {
		return "", "", fmt.Errorf("PREFIX: expected label ending in ':', got %q", p.Name)
	}
	return p.Name, strings.TrimSuffix(strings.TrimPrefix(p.IRI, "<"), ">"), nil
}

type rlStatement struct {
	Prefix *rlPrefixDecl `parser:"  @@"`
	Rule   *rlRuleAST    `parser:"| @@"`
}

type rlProgramAST struct {
	Statements []*rlStatement `parser:"@@*"`
}

// ParseRule parses a single inference rule from text.
// The text must contain exactly one complete rule terminated by '.'.
func ParseRule(s string) (Rule, error) {
	var ast rlRuleAST
	err := rlRuleParser.ParseString(s, &ast)
	if err != nil {
		return Rule{}, err
	}
	return ast.toRule(), nil
}

// ParseRuleSet parses a complete rule set from text.
// The text may begin with zero or more PREFIX declarations followed by zero or
// more rules, each terminated by '.'.
func ParseRuleSet(s string) (Program, map[string]string, error) {
	var ast rlProgramAST
	err := rlRuleSetParser.ParseString(s, &ast)
	if err != nil {
		return Program{}, nil, err
	}
	prefixMap := make(map[string]string)
	result := Program{}
	for _, stmt := range ast.Statements {
		if stmt.Prefix != nil {
			prefix, iri, err := stmt.Prefix.toPrefixMapping()
			if err != nil {
				return Program{}, nil, err
			}
			prefixMap[prefix] = iri
			continue
		}

		rule := stmt.Rule.toRule()

		if !rule.SafetyCheck() {
			return Program{}, nil, fmt.Errorf("Unsafe rule parsed: %s", rule.StringGeneral(false))
		}

		result.Rules = append(result.Rules, rule)
	}
	return result, prefixMap, nil
}

// FilterByStratum returns a new RuleSet containing only rules with the given stratum number.
func (rs Program) FilterByStratum(n int) *Program {
	out := &Program{}
	for _, r := range rs.Rules {
		if r.Stratum == n {
			out.Rules = append(out.Rules, r)
		}
	}
	return out
}

// MaxStratum returns the highest stratum number across all rules, or 0 if none are annotated.
func (rs *Program) MaxStratum() int {
	if rs == nil {
		return 0
	}
	max := 0
	for _, r := range rs.Rules {
		if r.Stratum > max {
			max = r.Stratum
		}
	}
	return max
}

// ValidateStrata returns an error if any rule lacks a stratum annotation (Stratum == 0).
// This must pass before stratified evaluation can proceed.
func (rs *Program) ValidateStrata() error {
	if rs == nil {
		return nil
	}
	var missing []int
	for i, r := range rs.Rules {
		if r.Stratum == 0 {
			missing = append(missing, i+1)
		}
	}
	if len(missing) > 0 {
		return fmt.Errorf("stratified mode requires all rules to have a [N] stratum annotation; missing on rule(s) at position(s): %v", missing)
	}
	return nil
}
