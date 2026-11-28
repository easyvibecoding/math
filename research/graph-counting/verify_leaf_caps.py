"""Verify the new oracle graphs with exact integer counts."""

import json
from dataclasses import dataclass
from itertools import product

from graph_counts import Graph, girth, independent_partition, is_bipartite, line_graph, maximum_matching_count
from leaf_caps import compact_query, modular_cap, recover_crt, single_query
from stretching import maximum_wire, replace_by_maximum_wires
from verify import brute_matchings, remove_vertices, small_graphs


@dataclass(frozen=True)
class LeadingTerm:
    degree: int
    coefficient: int

    def __bool__(self):
        return bool(self.coefficient)

    def __mul__(self, other):
        if isinstance(other, int):
            return LeadingTerm(self.degree, self.coefficient * other)
        return LeadingTerm(self.degree + other.degree, self.coefficient * other.coefficient)

    __rmul__ = __mul__

    def __add__(self, other):
        if isinstance(other, int):
            other = LeadingTerm(0, other)
        if not self:
            return other
        if not other or self.degree > other.degree:
            return self
        if self.degree < other.degree:
            return other
        return LeadingTerm(self.degree, self.coefficient + other.coefficient)

    __radd__ = __add__


def maximum_count(graph):
    # The matching generating polynomial has only nonnegative coefficients.
    # Keeping its leading term avoids storing zero padding between coefficients.
    term, _ = independent_partition(line_graph(graph), weight=LeadingTerm(1, 1))
    return (0, term) if isinstance(term, int) else (term.degree, term.coefficient)


def check_structure(graph, lower_girth):
    assert is_bipartite(graph)
    assert {len(neighbors) for neighbors in graph.neighbors()} <= {2, 3}
    shortest = girth(graph)
    assert shortest is None or shortest >= lower_girth
    return shortest


def main():
    cap_checks = []
    for diamonds, stretch in product(range(1, 6), (1, 2, 4)):
        cap, port = modular_cap(diamonds, stretch)
        _, modulus, _ = maximum_wire(diamonds, stretch)
        assert len(cap.neighbors()[port]) == 2
        assert maximum_count(cap) == (cap.order // 2, 4)
        assert maximum_count(remove_vertices(cap, {port})) == (cap.order // 2 - 1, 2 * modulus)
        cap_checks.append([diamonds, stretch, check_structure(cap, 2 * stretch - 1)])

    counts = [0, 0]
    examples = {}
    cases = [(None, g) for g in small_graphs() if is_bipartite(g)]
    cases.extend((
        ("path_on_five", Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4)))),
        ("six_cycle", Graph(6, tuple((i, (i + 1) % 6) for i in range(6)))),
        ("two_squares_with_bridge", Graph(8, (
            (0, 1), (1, 2), (2, 3), (3, 0), (3, 4),
            (4, 5), (5, 6), (6, 7), (7, 4),
        ))),
    ))
    for name, source in cases:
        _, source_size, source_solutions = brute_matchings(source)
        expected = len(source_solutions)
        assert maximum_count(source) == maximum_matching_count(source) == (source_size, expected)
        stretch = 3
        query, modulus, inverse = single_query(source, stretch)
        shortest = check_structure(query, 2 * stretch - 1)
        assert maximum_count(query)[1] * inverse % modulus == expected
        counts[0] += 1
        residues = []
        moduli = (3, 5, 7, 11) if len(source.edges) >= 6 else (3, 5, 7)
        for prime in moduli:
            graph, multiplier = compact_query(source, prime)
            check_structure(graph, 2 * prime)
            residue = maximum_count(graph)[1] * multiplier % prime
            assert residue == expected % prime
            residues.append((residue, prime))
            counts[1] += 1
        assert recover_crt(residues, len(source.edges)) == expected
        if name:
            examples[name] = {
                "source_vertices": source.order, "source_edges": len(source.edges),
                "one_query_vertices": query.order, "one_query_girth": shortest,
                "one_query_modulus": modulus, "compact_residues": residues,
                "exact_maximum_matchings": expected,
            }
    path = Graph(3, ((0, 1), (1, 2)))
    query, modulus, inverse = single_query(path, 24)
    shortest = check_structure(query, 47)
    wired, _, _ = replace_by_maximum_wires(path, stretch=24)
    leaves = sum(len(neighbors) == 1 for neighbors in wired.neighbors())
    size, count = maximum_count(query)
    assert shortest ** 3 > query.order and count * inverse % modulus == 2
    print(json.dumps({
        "above_cube_root_girth_example": {
            "source": "path on three vertices", "stretch": 24, "removed_leaves": leaves,
            "query_vertices": query.order, "query_girth": shortest, "maximum_size": size,
            "oracle_count": count, "modulus": modulus, "inverse_multiplier": inverse,
            "exact_maximum_matchings": count * inverse % modulus,
        },
        "cap_rows_diamonds_stretch_girth": cap_checks,
        "source_cases_with_exact_recovery": counts[0],
        "compact_queries_with_exact_residues": counts[1],
        "examples": examples,
    }, indent=2))


if __name__ == "__main__":
    main()
