"""Check routed patch solves against exact rational linear equations."""

import argparse
from collections import Counter
import ctypes as ct
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from benchmark_scenarios import adjacency_from_edges
from hybrid_patches import HybridPatch, family_references
from patch_decisions import NativeReferenceRouter, NativeVoltageScreen
from patch_scenarios import PatchScenarios
from verify_corridor_scenarios import exact_solution


def rational_voltage(edges, grounds, sources, values, targets):
    exact = exact_solution(len(grounds), edges, grounds, sources, values)
    return np.array([float(exact[target]) for target in targets])


def weak_edge(library):
    ground = Fraction(1, 1 << 52)
    tiny = Fraction(1, 1 << 56)
    bank = np.array([[0.0], [float(tiny)], [float(tiny)]])
    floor, modal = family_references(bank)
    graph = adjacency_from_edges(2, np.array([0]), np.array([1]), np.array([1.0]))
    patch = PatchScenarios(graph, float(ground), [0, 1], library=library)
    solver = HybridPatch(patch, library, floor=floor)
    rows = []
    try:
        for updated in [Fraction(), tiny]:
            weights = np.array([float(updated)])
            delta = float(updated) - 1.0
            expected = rational_voltage({(0, 1): updated}, [ground, ground], [0, 1],
                                        [ground, -ground], [0])[0]
            answer, route = solver.solve([0], weights, [0, 1], [float(ground), -float(ground)],
                                         [0], cutoff=1)
            np.testing.assert_allclose(answer[0], expected, rtol=2e-13, atol=0)
            assert route == "floor"
            if updated:
                assert solver.choose(weights, 1, ("nominal",)) is None
            rows.append({
                "target_conductance": float(updated), "delta_from_unit_reference": delta,
                "exact_voltage": expected, "hybrid_voltage": float(answer[0]), "route": route,
            })
    finally:
        solver.close()
        patch.close()
    assert rows[0]["delta_from_unit_reference"] == rows[1]["delta_from_unit_reference"]
    assert rows[0]["exact_voltage"] != rows[1]["exact_voltage"]
    return {"ground": float(ground), "modal_conductance": float(modal[0]), "cases": rows}


def rational_cases(library):
    rng = np.random.default_rng(95021)
    maximum_difference = 0.0
    routes = Counter()
    for _ in range(16):
        order = 9
        physical = {(i, i + 1) for i in range(order - 1)}
        physical.update(tuple(sorted((int(a), int(b))))
                        for a, b in rng.integers(order, size=(12, 2)) if a != b)
        physical = sorted(physical)
        u, v = np.asarray(physical).T
        weights = rng.integers(1, 9, size=len(physical)).astype(float) / 4
        exact_edges = dict(zip(physical, map(Fraction, weights)))
        grounds = rng.integers(1, 5, size=order).astype(float) / 16
        adjacency = adjacency_from_edges(order, u, v, weights)
        patch = PatchScenarios(adjacency, grounds, [2, 3, 4, 5], additional_ports=[0, 8], library=library)
        floor = patch.weights / 4
        modal = patch.weights * 1.5
        solver = HybridPatch(patch, library, floor=floor, modal=modal)
        try:
            references = [patch.weights, floor, modal, patch.weights * 2] * 2
            for number, reference in enumerate(references):
                changed = reference.copy()
                chosen = int(rng.integers(len(changed)))
                changed[chosen] = 2 * changed[chosen] if number == 1 else 0
                indices = np.flatnonzero(changed != patch.weights)
                sources = rng.choice(patch.vertices, size=4)
                targets = rng.choice(patch.vertices, size=5)
                currents = rng.integers(-4, 5, size=len(sources)).astype(float) / 8
                expected_edges = exact_edges.copy()
                for i in indices:
                    edge = tuple(sorted(map(int, patch.edit_edges[i])))
                    expected_edges[edge] = Fraction(changed[i])
                expected = rational_voltage(expected_edges, list(map(Fraction, grounds)),
                                            sources, list(map(Fraction, currents)), targets)
                answer, route = solver.solve(indices, changed[indices], sources, currents, targets, cutoff=2)
                routes[route] += 1
                np.testing.assert_allclose(answer, expected, rtol=5e-12, atol=5e-13)
                maximum_difference = max(maximum_difference, float(np.max(np.abs(answer - expected))))
            # A weight below the floor is ineligible for its additive route.
            outside = floor.copy()
            outside[0] = 0.0
            assert solver.choose(outside, len(outside), ("floor",)) is None
            covered, route = solver.solve(np.arange(len(floor)), floor, [0], [0.0], [8], cutoff=0)
            assert route == "floor" and covered[0] == 0.0
        finally:
            solver.close()
            patch.close()
    assert set(routes) == {"nominal", "floor", "modal", "refactor"}
    return {"cases": sum(routes.values()), "maximum_absolute_error": maximum_difference,
            "routes": dict(routes)}


def subtraction_cases():
    rng = np.random.default_rng(95031)
    unit_roundoff = Fraction(1, 1 << 53)
    for _ in range(192):
        target = float(np.ldexp(rng.uniform(1, 2), int(rng.integers(-900, 901))))
        reference = float(np.ldexp(target, -int(rng.integers(0, 72))))
        delta = target - reference
        error = abs(Fraction(reference) + Fraction(delta) - Fraction(target))
        assert error <= unit_roundoff * Fraction(target)
    return 192


def packed_decision_cases(library):
    handle = ct.CDLL(str(library))
    if not hasattr(handle, "cs_route_patch"):
        return {}
    random = np.random.default_rng(95821)
    checked = 0
    for _ in range(16):
        nominal = random.choice([0.01, 0.25, 1., 2.], size=23)
        references = {
            "floor": nominal * random.choice([0.25, 1., 2.], size=len(nominal)),
            "modal": nominal * random.choice([0.5, 1., 3.], size=len(nominal)),
            "nominal": nominal,
        }
        router = NativeReferenceRouter(handle, nominal, references)
        for k in range(16):
            indices = random.choice(len(nominal), size=k, replace=False)
            revised = nominal[indices] * random.choice([0., 0.01, 1., 2.], size=k)
            absolute = nominal.copy()
            absolute[indices] = revised
            cutoff = int(random.integers(len(nominal) + 1))
            candidates = []
            for name, before in references.items():
                eligible = (np.all(before <= absolute) if name == "floor"
                            else not np.any((absolute > 0.) & (before * 0.25 > absolute)))
                changed = np.flatnonzero(before != absolute)
                if eligible and len(changed) <= cutoff:
                    candidates.append((name, changed, absolute[changed] - before[changed]))
            find = router.choose(indices, revised, cutoff)
            if candidates:
                expected = min(candidates, key=lambda plan: len(plan[1]))
                assert find[0] == expected[0]
                np.testing.assert_array_equal(find[1], expected[1])
                np.testing.assert_array_equal(find[2], expected[2])
            else:
                assert find is None
            checked += 1

    screen = NativeVoltageScreen(handle, np.zeros(2), np.full(2, 2.),
                                 np.diag([2., 1.]), 0.25 * np.eye(2), np.arange(2))
    request = ([0], [1.], [0, 0], [1., -0.5], [0])
    for limit, expected in [(0.6, "above_limit"), (1., "needs_solve"), (1.2, "within_limit")]:
        assert screen.classify(*request, limit, 2e-11) == expected
    assert screen.classify([0], [3.], *request[2:], 1., 2e-11) == "outside_box"
    return {"native_route_edge_cases": checked, "native_screen_edge_cases": 4}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    library = parser.parse_args().library
    print(json.dumps({
        "rational_full_solves": rational_cases(library),
        "weak_edge": weak_edge(library),
        "binary64_positive_differences_checked_exactly": subtraction_cases(),
        **packed_decision_cases(library),
    }, indent=2))


if __name__ == "__main__":
    main()
