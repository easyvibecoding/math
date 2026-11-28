import json
from collections import Counter, defaultdict, deque
from itertools import product

from research.exact_one import ExactOne
from research.three_candidates import build_graph, fill_clause_singles, latin_square, stretch_two_candidate_edges
from research.verify_three_candidates import colorings, exact_covers, graph_solutions, sparse_sudoku_completions
from sudoku_general import Sudoku, embed_latin_square


def distinct_support(domains):
    """Test every candidate against permutations in a single unit."""
    if any(not domain for domain in domains):
        return False
    supported = [set() for _ in domains]
    for values in product(*domains):
        if len(values) == len(set(values)):
            for entries, value in zip(supported, values):
                entries.add(value)
    return all(wanted == actual for wanted, actual in zip(domains, supported))


def inspect_graph(graph):
    """Recompute local support and the free-edge graph from the precoloring."""
    remaining = [{1, 2, 3} for _ in range(2 * graph.order)]
    free = []
    for row, col, pin in graph.edges:
        right = graph.order + col
        if pin:
            remaining[row].remove(pin)
            remaining[right].remove(pin)
        else:
            free.append((row, right))

    domains = {edge: remaining[edge[0]] & remaining[edge[1]] for edge in free}
    by_vertex = defaultdict(list)
    adjacency = [[] for _ in remaining]
    for (left, right), domain in domains.items():
        by_vertex[left].append(domain)
        by_vertex[right].append(domain)
        adjacency[left].append(right)
        adjacency[right].append(left)
    for vertex, choices in by_vertex.items():
        if len(choices) != len(remaining[vertex]) or not distinct_support(choices):
            raise RuntimeError(f"unsupported candidate at graph vertex {vertex}")

    ternary = {edge for edge, domain in domains.items() if len(domain) == 3}
    left, right = ({edge[side] for edge in ternary} for side in (0, 1))
    if len(left) != len(ternary) or len(right) != len(ternary):
        raise RuntimeError("ternary edges must form a matching")
    if any(edge not in ternary and edge[0] in left and edge[1] in right for edge in domains):
        raise RuntimeError("ternary edges must form an induced matching")
    return Counter(map(len, domains.values())), adjacency


def shortest_cycle(adjacency):
    best = None
    size = len(adjacency)
    for source, edges in enumerate(adjacency):
        if len(edges) < 2:
            continue
        distances = [-1] * size
        parents = [-1] * size
        distances[source] = 0
        pending = deque([source])
        while pending:
            vertex = pending.popleft()
            for neighbor in adjacency[vertex]:
                if distances[neighbor] < 0:
                    distances[neighbor] = distances[vertex] + 1
                    parents[neighbor] = vertex
                    pending.append(neighbor)
                elif parents[vertex] != neighbor and parents[neighbor] != vertex:
                    length = distances[vertex] + distances[neighbor] + 1
                    if best is None or length < best:
                        best = length
    return best


def list_coloring_ports(edges, port_count, limit):
    degrees = Counter(vertex for a, b, _ in edges for vertex in (a, b))
    if set(degrees.values()) - {1, 3}:
        raise RuntimeError("expected trivalent vertices and dangling ports in Marx's graph")
    required = [(0, index) for index in range(len(edges))]
    required.extend((1, vertex, color) for vertex in degrees for color in range(1, 4))
    options = {
        (index, color): ((0, index), (1, a, color), (1, b, color))
        for index, (a, b, domain) in enumerate(edges) for color in map(int, domain)
    }
    # A terminal leaves two colors unused. Each unused color has one slack row.
    for index, (vertex, degree) in enumerate(degrees.items(), len(edges)):
        if degree == 1:
            for color in range(1, 4):
                options[index, color] = ((1, vertex, color),)
    return Counter(tuple(color for _, color in solution[:port_count])
                   for solution in exact_covers(required, options, limit))


def verify_marx_list_coloring():
    """Transcribe and check the port signatures of Marx's Figures 1 and 2."""
    ports = tuple((f"{first}{i}", f"{second}{i}", "12")
                  for i in range(1, 4) for first, second in (("A", "C"), ("B", "D")))
    variable = ports + (
        ("A1", "B1", "31"), ("B1", "A2", "23"), ("A2", "B2", "31"),
        ("B2", "A3", "23"), ("A3", "B3", "31"), ("B3", "A1", "23"),
    )
    clause = ports + (
        ("C1", "D1", "13"), ("C1", "E1", "23"), ("D1", "F1", "23"), ("E1", "F1", "12"),
        ("E1", "G1", "13"), ("F1", "H1", "13"), ("G1", "H1", "23"),
        ("G1", "I1", "12"), ("H1", "J1", "12"), ("I1", "J1", "13"),
        ("I1", "F2", "123"), ("J1", "E3", "123"), ("D2", "C2", "13"),
        ("D2", "F2", "23"), ("C2", "E2", "23"), ("F2", "E2", "12"),
        ("E2", "F3", "123"), ("E3", "F3", "23"), ("E3", "C3", "12"),
        ("F3", "D3", "12"), ("C3", "D3", "13"),
    )
    expected = {
        "variable": Counter({(1,) * 6: 1, (2,) * 6: 1}),
        "clause": Counter(tuple(1 if i == true_port else 2 for i in range(3) for _ in range(2))
                          for true_port in range(3)),
    }
    signatures = {}
    for name, edges in (("variable", variable), ("clause", clause)):
        actual = list_coloring_ports(edges, len(ports), len(expected[name]) + 1)
        if actual != expected[name]:
            raise RuntimeError(f"unexpected coloring signature in Marx's {name} gadget")
        signatures[name] = [{"port_colors": colors, "extensions": count} for colors, count in sorted(actual.items())]
    return signatures


def verify_figure_four():
    """Count Figure 4 of Marx's paper before and after pinning its cube."""
    upper_edges = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 2),
                   (2, 3), (2, 0), (3, 2), (3, 3), (3, 1))
    path_edges = ((5, 4), (4, 4), (4, 5))
    cube_left = (0b000, 0b110, 0b101, 0b011)
    cube_right = (0b100, 0b010, 0b001, 0b111)
    direction_colors = {0b100: 3, 0b010: 2, 0b001: 1}
    counts = []
    for left_terminal, right_terminal in product((1, 2), repeat=2):
        left = [set(), {3}, set(), set(), {3}, {3, 3 - left_terminal}]
        right = [set(), {3}, set(), set(), {3}, {3, 3 - right_terminal}]
        original = len(colorings((*upper_edges, *path_edges), left, right, 9))
        for row, col in upper_edges:
            color = direction_colors[cube_left[row] ^ cube_right[col]]
            if color in left[row] or color in right[col]:
                raise RuntimeError("coordinate cube coloring conflicts with Figure 4 pins")
            left[row].add(color)
            right[col].add(color)
        repaired = len(colorings(path_edges, left, right, 2))
        expected = (8, 1) if left_terminal == right_terminal else (0, 0)
        if (original, repaired) != expected:
            raise RuntimeError("unexpected coloring count in Marx's connector")
        counts.append({"terminal_colors": [left_terminal, right_terminal], "original": original,
                       "with_pinned_cube": repaired})
    return {"pinned_color": 3, "terminal_extension_counts": counts}


def verify_materialized_sudoku(graph, expected):
    board = embed_latin_square(latin_square(graph))
    sudoku = Sudoku(graph.order)
    state = sudoku.propagate(board)
    if state is None or state[0] != board:
        raise RuntimeError("expected a materialized board with exhausted singles")
    by_unit = defaultdict(list)
    for cell, mask in state[1].items():
        candidates = {digit for digit in range(1, sudoku.side + 1) if mask & (1 << (digit - 1))}
        for unit in sudoku.cell_units[cell]:
            by_unit[unit].append(candidates)
    if not all(distinct_support(domains) for domains in by_unit.values()):
        raise RuntimeError("materialized unit lacked local support")
    solutions, widths = sparse_sudoku_completions(board, sudoku.side, expected + 1)
    if len(solutions) != expected or widths != Counter({2: 48, 3: 2}):
        raise RuntimeError("unexpected count in independent Sudoku exact cover")
    return {"side": sudoku.side, "blank_cells": sum(widths.values()), "supported_units": len(by_unit),
            "solutions": len(solutions)}


def verify_stretching():
    cases = (
        ("no solution", ExactOne(1, ((0, 0, 0),)), 6),
        ("unique", ExactOne(2, ((0, 0, 1),), (False, True)), 6),
        ("three solutions", ExactOne(3, ((0, 1, 2),), (True, False, False)), 6),
        ("shared variable", ExactOne(5, ((0, 1, 2), (0, 3, 4)), (True, False, False, False, False)), 18),
    )
    result = []
    for name, formula, min_units in cases:
        assignments = {
            bits for bits in product((False, True), repeat=formula.variable_count)
            if all(sum(bits[var] for var in clause) == 1 for clause in formula.clauses)
        }
        original = build_graph(formula)
        graph = stretch_two_candidate_edges(original, min_units=min_units)
        solutions = graph_solutions(graph, len(assignments) + 1)
        projected = {tuple(solution[index] == 1 for index in graph.variable_edges) for solution in solutions}
        if len(solutions) != len(assignments) or projected != assignments:
            raise RuntimeError(f"solution correspondence failed for {name}")
        if graph.witness is not None and graph.witness not in solutions:
            raise RuntimeError(f"reference coloring failed for {name}")
        width_counts, adjacency = inspect_graph(graph)
        girth = shortest_cycle(adjacency)
        if girth is not None and girth <= min_units:
            raise RuntimeError(f"cycle too short for {name}")
        clauses = len(formula.clauses)
        pairs = max(3, (min_units + 1) // 2)
        if graph.order != (23 + 48 * pairs) * clauses:
            raise RuntimeError(f"unexpected stretched graph order for {name}")
        if width_counts != Counter({2: 48 * clauses * (2 * pairs + 1), 3: 2 * clauses}):
            raise RuntimeError(f"unexpected domain histogram for {name}")
        case = {
            "name": name, "requested_unit_bound": min_units, "subdivision_pairs": pairs,
            "blank_graph_girth": girth, "guaranteed_unit_bound": girth - 1 if girth is not None else None,
            "sudoku_side": graph.order ** 2, "width_counts": dict(width_counts),
            "exact_completions": len(solutions), "supplied_reference": graph.witness is not None,
        }
        if clauses == 1:
            case["materialized_unstretched_sudoku"] = verify_materialized_sudoku(
                fill_clause_singles(original), len(assignments)
            )
        result.append(case)
    return result


if __name__ == "__main__":
    print(json.dumps({"marx_list_coloring": verify_marx_list_coloring(), "marx_figure_four": verify_figure_four(),
                      "cases": verify_stretching()}, indent=2))
