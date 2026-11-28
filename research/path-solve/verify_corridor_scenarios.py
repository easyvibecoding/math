"""Validate independent corridor scenarios against exact rational elimination."""

import json
from fractions import Fraction

import numpy as np

from benchmark_scenarios import PreparedWoodbury, absolute_error, adjacency_from_edges
from corridor_scenarios import CorridorScenarios


def exact_solution(order, edges, shunts, sources, values):
    matrix = [[Fraction() for _ in range(order + 1)] for _ in range(order)]
    for v, shunt in enumerate(shunts):
        matrix[v][v] = shunt
    for (u, v), weight in edges.items():
        matrix[u][u] += weight
        matrix[v][v] += weight
        matrix[u][v] -= weight
        matrix[v][u] -= weight
    for source, value in zip(sources, values):
        matrix[source][-1] += value
    for pivot in range(order):
        row = matrix[pivot]
        denominator = row[pivot]
        for later in range(pivot + 1, order):
            target = matrix[later]
            ratio = target[pivot] / denominator
            for column in range(pivot, order + 1):
                target[column] -= ratio * row[column]
    solution = [Fraction()] * order
    for row in range(order - 1, -1, -1):
        solution[row] = (
            matrix[row][-1] - sum(matrix[row][j] * solution[j] for j in range(row + 1, order))
        ) / matrix[row][row]
    return solution


def near_open_edge():
    ground = Fraction(1, 1 << 40)
    tiny = Fraction(1, 1 << 62)
    adjacency = adjacency_from_edges(3, np.array([0, 1]), np.array([1, 2]), np.ones(2))
    model = CorridorScenarios(adjacency, float(ground), limit=1)
    baseline = PreparedWoodbury(model, [(0, 0)], np.array([0, 2]))
    currents = np.array([float(ground)])
    edited_edge = tuple(sorted(model.corridors[0].vertices[:2]))
    sources = np.array([model.corridors[0].vertices[0]])
    targets = np.array([model.corridors[0].vertices[-1]])
    result = []
    for updated in (Fraction(), tiny):
        edges = {(0, 1): Fraction(1), (1, 2): Fraction(1)}
        edges[edited_edge] = updated
        reference = float(exact_solution(3, edges, [ground] * 3, sources, [ground])[targets[0]])
        proposed = float(model.solve([(0, 0, float(updated))], sources, currents, targets)[0])
        delta = float(updated) - 1.0
        generic = float(baseline.solve(np.array([0]), np.array([delta]), sources, currents, targets)[0])
        assert abs(reference - proposed) <= 1e-12 * abs(reference)
        result.append({
            "new_conductance": float(updated), "binary64_change_from_one": delta,
            "reference": reference, "corridor": proposed, "prepared_woodbury": generic,
        })
    assert result[0]["binary64_change_from_one"] == result[1]["binary64_change_from_one"]
    assert result[0]["prepared_woodbury"] == result[1]["prepared_woodbury"]
    return {"uniform_ground": float(ground), "selected_node_voltage": result}


def main():
    seed = 16127
    random = np.random.default_rng(seed)
    fixtures = {
        "path": [(i, i + 1) for i in range(8)],
        "cycle_with_one_port": [(i, (i + 1) % 8) for i in range(8)],
        "shared_ports_and_static_edge": [
            (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (0, 6), (6, 1), (0, 1), (0, 7),
        ],
    }
    error = {name: 0.0 for name in ("tree", "scan", "jump", "auto")}
    count = 0
    for name, pairs in fixtures.items():
        n = max(max(edge) for edge in pairs) + 1
        shunts = [Fraction(int(q), 32) for q in random.integers(1, 8, size=n)]
        edges = {tuple(sorted(edge)): Fraction(int(w), 8) for edge, w in zip(
            pairs, random.integers(1, 40, size=len(pairs))
        )}
        u, v = np.array(list(edges)).T
        adjacency = adjacency_from_edges(n, u, v, np.asarray(list(edges.values()), dtype=float))
        extra = [7] if name == "shared_ports_and_static_edge" else []
        model = CorridorScenarios(adjacency, np.asarray(shunts, dtype=float), additional_ports=extra)
        candidates = [(p, x) for p, c in enumerate(model.corridors) for x in range(len(c.weights))]
        for trial in range(32):
            count += 1
            modified = edges.copy()
            edits = []
            for p, x in candidates:
                if trial > 0 and (trial == 1 or random.random() < 0.55):
                    weight = Fraction() if trial == 1 else Fraction(int(random.integers(0, 30)), 8)
                    u, v = model.corridors[p].vertices[x:x + 2]
                    modified[tuple(sorted((u, v)))] = weight
                    edits.append((p, x, float(weight)))
            sources = random.integers(n, size=5)
            values = [Fraction(int(f), 16) for f in random.integers(-24, 25, size=5)]
            targets = random.integers(n, size=7)
            reference = exact_solution(n, modified, shunts, sources, values)
            expected = np.array([float(reference[target]) for target in targets])
            for method in error:
                result = model.solve(edits[::-1], sources, list(map(float, values)), targets, method=method)
                difference = absolute_error(result, expected)
                assert difference < 2e-11, (name, trial, method, difference)
                error[method] = max(error[method], difference)
        restored = model.solve([], [0, 0], [2.0, -1.0], [0, 0])
        reference = float(exact_solution(n, edges, shunts, [0], [Fraction(1)])[0])
        assert np.max(np.abs(restored - reference)) < 2e-11
        assert not model.solve([], [], [], []).size
    print(json.dumps({
        "reference": "full Gaussian elimination over rational numbers",
        "seed": seed, "cases": count, "methods_per_case": len(error),
        "maximum_absolute_error": error, "fixture_order": list(fixtures), "near_open_edge": near_open_edge(),
    }, indent=2))


if __name__ == "__main__":
    main()
