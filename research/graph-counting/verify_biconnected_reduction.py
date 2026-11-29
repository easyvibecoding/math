"""Check both biconnected reductions against independent matching counts."""

import json
from itertools import product

import networkx as nx

from biconnected_reduction import (compact_biconnected, neutral_wire,
                                   odd_stretch_parameters, signal_wire, single_biconnected)
from graph_counts import Graph, girth
from leaf_caps import recover_crt
from verify import brute_matchings, remove_vertices
from verify_leaf_caps import maximum_count


def counts_for_trace(gadget):
    count = []
    for used_left, used_right in ((0, 0), (1, 0), (0, 1), (1, 1)):
        removed = {vertex for used, vertex in (
            (used_left, gadget.left), (used_right, gadget.right),
        ) if used}
        size, multiplicity = maximum_count(remove_vertices(gadget.graph, removed))
        count.append((size + len(removed), multiplicity))
    return count


def graph_checks(query, lower_girth):
    target = nx.Graph(query.graph.edges)
    assert query.graph.order == len(target)
    assert nx.is_biconnected(target), list(nx.articulation_points(target))[:5]
    assert nx.is_bipartite(target) and nx.check_planarity(target)[0]
    assert set(map(len, query.graph.neighbors())) <= {2, 3}
    shortest = girth(query.graph)
    assert shortest >= lower_girth
    return shortest


def main():
    cap_checks = 0
    for diamonds, minimum in product((1, 2, 4), (4, 8, 12)):
        stretch, modulus, paths, multiplier = odd_stretch_parameters(diamonds, minimum)
        signal = signal_wire(diamonds, stretch)
        neutral = neutral_wire(diamonds, stretch)
        sd, nd = signal.graph.order // 2, neutral.graph.order // 2
        assert counts_for_trace(signal) == [
            (sd, 1), (sd, modulus), (sd, modulus), (sd + 1, paths),
        ]
        assert counts_for_trace(neutral) == [
            (nd, multiplier), (nd, modulus * (1 + paths)),
            (nd, modulus * (1 + paths)), (nd, modulus * modulus),
        ]
        cap_checks += 1
    input_graphs = {
        "edge": Graph(2, ((0, 1),)),
        "path": Graph(4, ((0, 1), (1, 2), (2, 3))),
        "star": Graph(4, ((0, 1), (0, 2), (0, 3))),
        "square": Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0))),
        "grid_2x3": Graph(6, ((0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5))),
        "K2_3": Graph(5, ((0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4))),
        "pendent_square": Graph(5, ((0, 1), (1, 2), (2, 3), (3, 0), (0, 4))),
        "two_squares_with_bridge": Graph(8, ((0, 1), (1, 2), (2, 3), (3, 0), (3, 4),
                                            (4, 5), (5, 6), (6, 7), (7, 4))),
    }
    atlas_checked = 0
    for candidate in nx.graph_atlas_g():
        if (2 <= len(candidate) <= 6 and nx.is_connected(candidate)
                and max(dict(candidate.degree).values()) <= 3 and nx.is_bipartite(candidate)
                and nx.check_planarity(candidate)[0]):
            # Reverse and permute the input edges independently of the plane rotation.
            source = Graph(len(candidate), tuple((v, u) for u, v in reversed(list(candidate.edges))))
            query = compact_biconnected(source, 11)
            graph_checks(query, 24)
            assert maximum_count(query.graph)[1] * query.inverse % 11 == len(brute_matchings(source)[2]) % 11
            atlas_checked += 1
    measurements = {}
    for name, graph in input_graphs.items():
        assert nx.is_connected(nx.Graph(graph.edges))
        expected = len(brute_matchings(graph)[2])
        query = single_biconnected(graph)
        shortest = graph_checks(query, 2 * query.stretch - 1)
        oracle = maximum_count(query.graph)[1]
        assert oracle * query.inverse % query.modulus == expected
        residues = []
        for prime in (11, 13, 17):
            compact = compact_biconnected(graph, prime)
            compact_girth = graph_checks(compact, 2 * prime + 2)
            assert compact.graph.order <= 9 * (graph.order + len(graph.edges)) * compact_girth
            residues.append((maximum_count(compact.graph)[1] * compact.inverse % prime, prime))
        assert recover_crt(residues, len(graph.edges)) == expected
        measurements[name] = {
            "source_vertices": graph.order, "source_edges": len(graph.edges),
            "exact_count": expected, "oracle_vertices": query.graph.order,
            "oracle_girth": shortest, "modulus": query.modulus, "stretch": query.stretch,
            "ear_count": query.ears, "oracle_remainder": oracle % query.modulus,
            "recovery_multiplier": query.inverse, "compact_residues": residues,
        }
    high = single_biconnected(input_graphs["star"], minimum_stretch=32)
    g = graph_checks(high, 2 * high.stretch - 1)
    assert g ** 3 > high.graph.order and maximum_count(high.graph)[1] * high.inverse % high.modulus == 3
    print(json.dumps({
        "two_terminal_parameter_combinations": cap_checks,
        "exhaustive_connected_source_atlas_up_to_six_vertices": atlas_checked,
        "source_examples": measurements,
        "girth_above_cube_root": {"source": "star", "vertices": high.graph.order, "girth": g},
    }, indent=2))


if __name__ == "__main__":
    main()
