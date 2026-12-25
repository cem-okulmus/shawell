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
)

var rlLexer = lexer.Must(lexer.Regexp(`(?P<Comment>(?:#|//|%).*?(?:\n|$))|(?P<Whitespace>\s+)|(?P<Prefix>(?i:PREFIX)\b)|(?P<Not>(?i:NOT)\b)|(?P<Arrow>:-)|(?P<IRIRef><[^>\n]*>)|(?P<PName>(?:[A-Za-z_][A-Za-z0-9_-]*)?:(?:[A-Za-z0-9_.-]*[A-Za-z0-9_-])?)|(?P<Var>\?[A-Za-z_][A-Za-z0-9_]*)|(?P<String>"(?:[^"\\]|\\.)*"(?:\^\^(?:<[^>\n]*>|(?:[A-Za-z_][A-Za-z0-9_-]*)?:(?:[A-Za-z0-9_.-]*[A-Za-z0-9_-])?|[A-Za-z_][A-Za-z0-9_-]*)|@[A-Za-z-]+)?)|(?P<Number>[+-]?(?:\d+(?:\.\d+)?|\.\d+))|(?P<Bool>(?i:true|false)\b)|(?P<Ident>[A-Za-z_][A-Za-z0-9_-]*)|(?P<StratumDecl>\[\d+\])|(?P<CompOp>!=|=)|(?P<Punct>[().,{}])`))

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

// resolveIRI turns <iri> or a prefixed name into an IRI. A bare identifier is an error (decision 8.3).
func resolveIRI(s string, prefixes map[string]string) (string, error) {
	if strings.HasPrefix(s, "<") {
		return strings.TrimSuffix(strings.TrimPrefix(s, "<"), ">"), nil
	}
	label, local, found := strings.Cut(s, ":")
	if !found {
		return "", fmt.Errorf("bare identifier %q: write a prefixed name, an <IRI> or a \"string\"", s)
	}
	base, ok := prefixes[label+":"]
	if !ok {
		return "", fmt.Errorf("undeclared prefix %q in %s", label+":", s)
	}
	return base + local, nil
}

// iriTerm is the constant for <iri> or a prefixed name. Constants are built by termFromBinding, as the endpoint's
// are, since renameMap only matches equal Go values (A6).
func iriTerm(s string, prefixes map[string]string) (RuleTerm, error) {
	iri, err := resolveIRI(s, prefixes)
	if err != nil {
		return RuleTerm{}, err
	}
	term, err := termFromBinding("uri", iri, "", "")
	return constTerm(term), err
}

func literalTerm(value, lang, datatype string) (RuleTerm, error) {
	term, err := termFromBinding("literal", value, lang, datatype)
	return constTerm(term), err
}

// stringTerm reads a String token: "…", "…"@lang, "…"^^<iri> or "…"^^prefix:name.
func stringTerm(token string, prefixes map[string]string) (RuleTerm, error) {
	var value strings.Builder
	rest := token[1:]
	for !strings.HasPrefix(rest, `"`) {
		c, _, tail, err := strconv.UnquoteChar(rest, '"')
		if err != nil {
			return RuleTerm{}, fmt.Errorf("bad escape in %s", token)
		}
		value.WriteRune(c)
		rest = tail
	}
	rest = rest[1:]

	if lang, ok := strings.CutPrefix(rest, "@"); ok {
		return literalTerm(value.String(), lang, "")
	}
	if name, ok := strings.CutPrefix(rest, "^^"); ok {
		datatype, err := resolveIRI(name, prefixes)
		if err != nil {
			return RuleTerm{}, err
		}
		return literalTerm(value.String(), "", datatype)
	}
	return literalTerm(value.String(), "", "")
}

func (t *rlTerm) toRuleTerm(prefixes map[string]string) (RuleTerm, error) {
	switch {
	case t.Var != nil:
		return varTerm("V_" + strings.TrimPrefix(*t.Var, "?")), nil
	case t.IRIRef != nil:
		return iriTerm(*t.IRIRef, prefixes)
	case t.PName != nil:
		return iriTerm(*t.PName, prefixes)
	case t.String != nil:
		return stringTerm(*t.String, prefixes)
	case t.Number != nil:
		if strings.Contains(*t.Number, ".") {
			return literalTerm(*t.Number, "", _xsd+"decimal")
		}
		return literalTerm(*t.Number, "", _xsd+"integer")
	case t.Bool != nil:
		return literalTerm(strings.ToLower(*t.Bool), "", _xsd+"boolean")
	default:
		return iriTerm(*t.Ident, prefixes) // always an error
	}
}

type rlFunctor struct {
	IRIRef *string `parser:"  @IRIRef"`
	PName  *string `parser:"| @PName"`
	Ident  *string `parser:"| @Ident"`
}

func (f *rlFunctor) toRuleTerm(prefixes map[string]string) (RuleTerm, error) {
	switch {
	case f.IRIRef != nil:
		return iriTerm(*f.IRIRef, prefixes)
	case f.PName != nil:
		return iriTerm(*f.PName, prefixes)
	default:
		return iriTerm(*f.Ident, prefixes) // always an error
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

func tripleAtom(s, p, o *rlTerm, prefixes map[string]string) (RuleAtom, error) {
	if p.IRIRef == nil && p.PName == nil && p.Ident == nil {
		return RuleAtom{}, fmt.Errorf("the predicate of a triple must be an IRI")
	}
	if p.Ident != nil && *p.Ident == "a" { // as in Turtle: a stands for rdf:type, but only here
		rdfType := "<" + _rdf + "type>"
		p = &rlTerm{IRIRef: &rdfType}
	}
	pred, err := p.toRuleTerm(prefixes)
	if err != nil {
		return RuleAtom{}, err
	}
	args, err := toRuleTerms([]*rlTerm{s, o}, prefixes)
	return RuleAtom{Kind: AtomTriple, Pred: pred, Args: args}, err
}

func toRuleTerms(terms []*rlTerm, prefixes map[string]string) ([]RuleTerm, error) {
	out := make([]RuleTerm, len(terms))
	for i, t := range terms {
		term, err := t.toRuleTerm(prefixes)
		if err != nil {
			return nil, err
		}
		out[i] = term
	}
	return out, nil
}

func (a *rlAtomAST) toRuleAtom(prefixes map[string]string) (RuleAtom, error) {
	switch {
	case a.ParenTriple != nil:
		return tripleAtom(a.ParenTriple.Subject, a.ParenTriple.Predicate, a.ParenTriple.Object, prefixes)
	case a.General != nil:
		pred, err := a.General.Functor.toRuleTerm(prefixes)
		if err != nil {
			return RuleAtom{}, err
		}
		args, err := toRuleTerms(a.General.Args, prefixes)
		return RuleAtom{Kind: AtomGeneral, Pred: pred, Args: args}, err
	default:
		return tripleAtom(a.BareTriple.Subject, a.BareTriple.Predicate, a.BareTriple.Object, prefixes)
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

func (c *rlComparison) toRuleComparison(prefixes map[string]string) (RuleComparison, error) {
	op := CompEqual
	if c.Op == "!=" {
		op = CompNotEqual
	}
	sides, err := toRuleTerms([]*rlTerm{c.Left, c.Right}, prefixes)
	if err != nil {
		return RuleComparison{}, err
	}
	return RuleComparison{Left: sides[0], Op: op, Right: sides[1]}, nil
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

func (b *rlBodyAST) toBodyElement(prefixes map[string]string) (out RuleBody, err error) {
	for _, item := range b.Items {
		switch {
		case item.Negation != nil:
			for _, a := range item.Negation.Atoms {
				atom, err := a.toRuleAtom(prefixes)
				if err != nil {
					return RuleBody{}, err
				}
				out.AddNeg(atom)
			}
		case item.Comparison != nil:
			comparison, err := item.Comparison.toRuleComparison(prefixes)
			if err != nil {
				return RuleBody{}, err
			}
			out.AddComp(comparison)
		default:
			atom, err := item.Atom.toRuleAtom(prefixes)
			if err != nil {
				return RuleBody{}, err
			}
			out.AddPos(atom)
		}
	}
	return out, nil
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

func (r *rlRuleAST) toRule(prefixes map[string]string) (Rule, error) {
	head, err := r.Head.toRuleAtom(prefixes)
	if err != nil {
		return Rule{}, err
	}
	out := Rule{Head: &head}
	if r.Stratum != nil {
		s := strings.TrimSuffix(strings.TrimPrefix(*r.Stratum, "["), "]")
		if n, err := strconv.Atoi(s); err == nil && n > 0 {
			out.Stratum = n
		}
	}
	if r.Tail == nil {
		return out, nil
	}
	out.Body, err = r.Tail.Body.toBodyElement(prefixes)
	return out, err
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

		rule, err := stmt.Rule.toRule(prefixMap)
		if err != nil {
			return Program{}, nil, fmt.Errorf("rule %d: %w", len(result.Rules)+1, err)
		}

		if !rule.SafetyCheck() {
			return Program{}, nil, fmt.Errorf("rule %d is unsafe: %s", len(result.Rules)+1, rule.StringGeneral(true))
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
