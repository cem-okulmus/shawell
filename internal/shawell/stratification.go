package shawell

import (
	"slices"
	"sort"
	"strings"

	"gonum.org/v1/gonum/graph/simple"
	"gonum.org/v1/gonum/graph/topo"
)

type polarity int

const (
	positive polarity = iota
	negative
)

// depEdge is a reference from one shape's definition to another shape, keyed by shapeNames keys.
type depEdge struct {
	from, to string
	polarity polarity
}

// Stratification maps each shape (key of shapeNames) to its stratum, 1-based; count is the number of strata.
type Stratification struct {
	stratum map[string]int
	count   int
}

// NotStratifiedError names a negative edge whose ends share an SCC, plus a path back, for the error message.
type NotStratifiedError struct {
	edge  depEdge
	cycle []string // to … from, closing the cycle
}

func (e *NotStratifiedError) Error() string {
	return "negative edge from " + e.edge.from + " to " + e.edge.to + " in cycle: {" + strings.Join(e.cycle, ",") + "}"
}

func (s ShaclDocument) dependencyGraph() (out []depEdge, nodes []string) {

	for name, shape := range s.shapeNames {

		nodes = append(nodes, name)

		// ignore deactivated shapes
		if !shape.IsActive() {
			continue
		}

		for _, dep := range shape.GetDeps() {

			switch dep.mode {
			case and, or, node, property: // positive

				for _, depName := range dep.name {
					out = append(out, depEdge{
						from:     name,
						to:       depName.name,
						polarity: positive,
					})
				}

			case xone, not:

				for _, depName := range dep.name {
					out = append(out, depEdge{
						from:     name,
						to:       depName.name,
						polarity: negative,
					})
				}

			case qualified:

				for _, depName := range dep.name {

					var polarity polarity
					if dep.max != -1 {
						polarity = negative
					} else {
						polarity = positive
					}

					out = append(out, depEdge{
						from:     name,
						to:       depName.name,
						polarity: polarity,
					})
				}

				// sibling deps
				for _, depName := range dep.siblings {

					if dep.min > 0 {
						out = append(out, depEdge{
							from:     name,
							to:       depName.name,
							polarity: negative,
						})
					} else if dep.min == 0 && dep.max != -1 {
						out = append(out, depEdge{
							from:     name,
							to:       depName.name,
							polarity: positive,
						})
					}

				}

			}

		}

	}

	// eliminate duplicate depEdges, in case polarity differs, the negative one wins

	seen := make(map[[2]string]polarity) // [from,to] -> negative
	for _, edge := range out {
		if existing, ok := seen[[2]string{edge.from, edge.to}]; ok {
			if existing == negative || edge.polarity == negative {
				seen[[2]string{edge.from, edge.to}] = negative
			}
		} else {
			seen[[2]string{edge.from, edge.to}] = edge.polarity
		}
	}

	edges := make([]depEdge, 0, len(seen))
	for k, neg := range seen {
		edges = append(edges, depEdge{from: k[0], to: k[1], polarity: neg})
	}

	// sort edges by from, then to
	sort.Slice(edges, func(i, j int) bool {
		if edges[i].from == edges[j].from {
			return edges[i].to < edges[j].to
		}
		return edges[i].from < edges[j].from
	})

	sort.Strings(nodes)

	return edges, nodes
}

// sccs returns the strongly connected components, following
// Tarjans algorithm. Returns sccs in reverse topological order
func sccs(nodes []string, edges []depEdge) (out [][]string) {

	g := simple.NewDirectedGraph()

	// encode edges into gonum graph

	nodeMap := make(map[string]int64)
	nodeMapReverse := make(map[int64]string)

	var id int64
	id = 0
	for _, node := range nodes {

		g.AddNode(simple.Node(id))
		nodeMap[node] = id
		nodeMapReverse[id] = node

		id++
	}

	for _, edge := range edges {

		// skip loops, as gonum.topo TarjanSCC will error on them
		if edge.from == edge.to {
			continue
		}

		g.SetEdge(simple.Edge{
			F: g.Node(nodeMap[edge.from]),
			T: g.Node(nodeMap[edge.to]),
		})
	}

	sccs := topo.TarjanSCC(g)

	// convert back to string names
	for _, scc := range sccs {
		var sccNames []string
		for _, node := range scc {
			sccNames = append(sccNames, nodeMapReverse[node.ID()])
		}
		out = append(out, sccNames)
	}

	return out
}

// Stratify returns a stratification of the shapes in the ShaclDocument, or an error if not stratifiable.
func (s ShaclDocument) Stratify() (Stratification, *NotStratifiedError) {

	// compute the scc of the dependency graph, and the edges between them

	edges, nodes := s.dependencyGraph()

	// get an sccs in reverse topological order
	sccs := sccs(nodes, edges)

	// check if any negative edge is within an scc, if so, return error

	sccMap := make(map[string]int) // shape name -> scc index
	for i, scc := range sccs {
		for _, name := range scc {
			sccMap[name] = i
		}
	}

	for _, edge := range edges {
		if edge.polarity == negative {
			if sccMap[edge.from] == sccMap[edge.to] {

				var cycle []string
				// find a path from edge.to to edge.from in the scc

				visited := make(map[string]bool)
				// find bfs path from edge.to to edge.from in the scc
				queue := []string{edge.to}
				visited[edge.to] = true
				parent := make(map[string]string)
				found := false
				for len(queue) > 0 && !found {
					current := queue[0]
					queue = queue[1:]
					if current == edge.from {
						found = true
						break
					}
					for _, e := range edges {
						if e.from == current && sccMap[e.to] == sccMap[edge.from] && !visited[e.to] {
							visited[e.to] = true
							parent[e.to] = current
							queue = append(queue, e.to)
						}
					}
				}
				if found {
					// reconstruct path from edge.from to edge.to using parent map
					path := []string{edge.from}
					for current := edge.from; current != edge.to; {
						current = parent[current]
						path = append(path, current)
					}
					slices.Reverse(path)
					cycle = path
				} else {
					cycle = []string{edge.from, edge.to}
				}

				return Stratification{}, &NotStratifiedError{
					edge:  edge,
					cycle: cycle,
				}
			}
		}
	}

	// minimise the stratification by using the following formula
	// σ(C) = max(1, max over edges C → D of σ(D) + w(C → D))
	// where w(C → D) = 1 if C and D are from different sccs and connected by a negative edge, else 0

	stratum := make(map[string]int)

	// outEdges[i] = keyed by shape name i to outgoing edges from i
	outEdges := make(map[string][]depEdge)

	for _, edge := range edges {
		outEdges[edge.from] = append(outEdges[edge.from], edge)
	}

	sigma := make([]int, len(sccs))
	for i, scc := range sccs {
		sigma[i] = 1
		for _, n := range scc {
			for _, e := range outEdges[n] {
				j := sccMap[e.to]
				if j == i {
					continue
				}
				w := 0
				if e.polarity == negative {
					w = 1
				}
				sigma[i] = max(sigma[i], sigma[j]+w)
			}
		}
	}

	for _, name := range nodes {
		stratum[name] = sigma[sccMap[name]]
	}

	count := 0
	for _, v := range sigma {
		count = max(count, v)
	}

	// return the stratification
	return Stratification{
		stratum: stratum,
		count:   count,
	}, nil
}

// strataByLogName maps the log name of every shape to its stratum. Requires a stratified document.
func (s ShaclDocument) strataByLogName() map[string]int {
	out := make(map[string]int, len(s.shapeNames))
	for name, shape := range s.shapeNames {
		out[shape.GetLogName()] = s.strata.stratum[name]
	}
	return out
}
