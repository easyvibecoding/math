"""Compare the graphic certificate with brute forests and rational responses."""

import json
from fractions import Fraction
from itertools import combinations

import numpy as np

from benchmark_scenarios import adjacency_from_edges
from patch_scenarios import PatchScenarios
from intervention_rank import Components, generic_port_rank
from verify_corridor_scenarios import exact_solution


def rank(rows):
    rows = [list(row) for row in rows]
    if not rows:
        return 0
    pivot = 0
    for col in range(len(rows[0])):
        selected = next((r for r in range(pivot, len(rows)) if rows[r][col]), None)
        if selected is None:
            continue
        rows[pivot], rows[selected] = rows[selected], rows[pivot]
        for r in range(pivot + 1, len(rows)):
            factor = rows[r][col] / rows[pivot][col]
            rows[r] = [x - factor*y for x, y in zip(rows[r], rows[pivot])]
        pivot += 1
    return pivot


def inverse(rows):
    order = len(rows)
    m = [list(row) + [Fraction(i == j) for j in range(order)] for i, row in enumerate(rows)]
    for col in range(order):
        p = next(i for i in range(col, order) if m[i][col])
        m[p], m[col] = m[col], m[p]
        leading = m[col][col]
        m[col] = [x / leading for x in m[col]]
        for i in range(order):
            if i != col:
                ratio = m[i][col]
                m[i] = [x - ratio*y for x, y in zip(m[i], m[col])]
    return [row[order:] for row in m]


def brute_rank(order, base, edits, ports):
    port_edges = [(0, x) for x in ports]
    for size in range(order):
        for rows in combinations(base, size):
            if (Components(order, (*rows, *edits)).count == 1
                    and Components(order, (*rows, *port_edges)).count == 1):
                return order - 1 - size
    raise AssertionError("base graph is connected")


def transfer(order, weights, q, ports, edits):
    columns = []
    for u, v in edits:
        voltages = exact_solution(order, weights, q, [u, v], [Fraction(1), Fraction(-1)])
        columns.append(tuple(voltages[i] for i in ports))
    return columns


def boundary(order, weights, q, ports):
    values = [exact_solution(order, weights, q, [v], [Fraction(1)]) for v in ports]
    return inverse([[x[u] for u in ports] for x in values])


def difference(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def check_topology(physical, ports, edited, random):
    order = max(max(edge) for edge in physical) + 1
    lift = lambda edges: [tuple(v + 1 for v in edge) for edge in edges]
    augmented = lift(physical) + [(0, v + 1) for v in range(order)]
    lifted_edits, lifted_ports = lift(edited), [p + 1 for p in ports]
    result = generic_port_rank(order + 1, augmented, lifted_edits, lifted_ports)
    assert result.rank == brute_rank(order + 1, augmented, lifted_edits, lifted_ports)
    forest = [augmented[i] for i in result.forest]
    assert Components(order + 1, forest).count == order + 1 - len(forest)
    assert Components(order + 1, (*forest, *lifted_edits)).count == 1
    assert Components(order + 1, (*forest, *((0, v) for v in lifted_ports))).count == 1
    cut = set(result.cut_side)
    observation_edges = [(0, v) for v in lifted_ports]
    edit_side = [edge for i, edge in enumerate(augmented) if i in cut]
    port_side = [edge for i, edge in enumerate(augmented) if i not in cut]
    upper = order + 2 - Components(order + 1, edit_side + lifted_edits).count
    upper -= Components(order + 1, port_side + observation_edges).count
    assert result.rank == upper
    seen = 0
    for _ in range(4):
        weights = dict(zip(physical, map(lambda x: Fraction(int(x)), random.integers(1, 30, len(physical)))))
        q = [Fraction(int(x)) for x in random.integers(1, 24, size=order)]
        numerical_rank = rank(transfer(order, weights, q, ports, edited))
        assert numerical_rank <= result.rank
        seen = max(seen, numerical_rank)
        boundary_before = boundary(order, weights, q, ports)
        for edge in edited:
            weights[edge] += Fraction(int(random.integers(1, 20)))
        boundary_after = boundary(order, weights, q, ports)
        assert rank(difference(boundary_after, boundary_before)) == numerical_rank
    assert seen == result.rank
    return result.rank


def check_patch(random):
    topology = [(0, 1), (1, 2), (1, 3), (0, 4), (4, 5), (3, 5)]
    u, v = np.array(topology).T
    weights = {edge: Fraction(i + 1, 4) for i, edge in enumerate(topology)}
    adjacency = adjacency_from_edges(6, u, v, np.asarray(list(weights.values()), dtype=float))
    ground = [Fraction(int(x), 32) for x in random.integers(1, 13, size=6)]
    model = PatchScenarios(adjacency, np.asarray(ground, dtype=float), [1, 2], additional_ports=[5])
    error = 0.0
    for trial in range(24):
        edits = np.arange(len(model.weights)) if trial == 0 else random.choice(len(model.weights), size=2, replace=False)
        new = [Fraction()] * len(edits) if trial == 0 else [Fraction(int(x), 16) for x in random.integers(0, 20, len(edits))]
        changed = weights.copy()
        for (u, v), replacement in zip(model.edit_edges[edits], new):
            changed[tuple(sorted((u, v)))] = replacement
        s = random.choice(model.vertices, size=4, replace=True)
        t = random.choice(model.vertices, size=6, replace=True)
        b = [Fraction(int(x), 16) for x in random.integers(-10, 11, len(s))]
        true = exact_solution(6, changed, ground, s, b)
        expected = np.array([float(true[i]) for i in t])
        got = model.solve(edits, list(map(float, new)), s, list(map(float, b)), t)
        error = max(error, float(np.max(np.abs(got-expected))))
    assert error < 2e-12
    return {"rational_cases": 24, "max_absolute_error": error}


def main():
    seed = 741977
    random = np.random.default_rng(seed)
    results = []
    for _ in range(36):
        n = int(random.integers(3, 7))
        physical = [(v, v+1) for v in range(n - 1)]
        physical += [(u, v) for u, v in combinations(range(n), 2) if v-u > 1 and random.random() < 0.4]
        ports = sorted(random.choice(n, size=int(random.integers(1, n + 1)), replace=False))
        changed = random.choice(len(physical), size=int(random.integers(1, len(physical) + 1)), replace=False)
        results.append(check_topology(physical, ports, [physical[c] for c in changed], random))

    q = [Fraction(1)] * 3
    triangle = {(0, 1): Fraction(1), (0, 2): Fraction(1), (1, 2): Fraction(1)}
    balanced_rank = rank(transfer(3, triangle, q, [0], [(1, 2)]))
    generic = generic_port_rank(4, [(1, 2), (1, 3), (2, 3), (0, 1), (0, 2), (0, 3)], [(2, 3)], [1])
    assert (balanced_rank, generic.rank) == (0, 1)
    before = {(0, 1): Fraction(1), (0, 2): Fraction(1)}
    after = {(0, 1): Fraction(3), (0, 2): Fraction(1, 3)}
    mixed_rank = rank(difference(boundary(3, after, q, [0]), boundary(3, before, q, [0])))
    assert mixed_rank == 0 and rank(transfer(3, before, q, [0], list(before))) == 1
    print(json.dumps({
        "random_graphs": len(results), "seed": seed,
        "exact_assignments_per_graph": 4, "ranks": results, "branching_patch": check_patch(random),
        "balanced_triangle": {"actual_rank": balanced_rank, "generic_rank": generic.rank},
        "mixed_sign_two_arm_example": {"actual_response_change_rank": mixed_rank, "transfer_rank": 1},
    }, indent=2))


if __name__ == "__main__":
    main()
