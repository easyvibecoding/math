"""Check the shared-scale solver and AMPS against exact rational elimination."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import numpy as np

from amps_baselines import AMPS
from benchmark_scenarios import adjacency_from_edges, scaled_error
from patch_scenarios import PatchScenarios
from template_patches import TemplatePatch
from verify_corridor_scenarios import exact_solution
from verify_intervention_rank import rank


def verify_chain(maximum):
    """One observed coordinate can coexist with an arbitrarily large active rank."""
    sizes = []
    for length in range(1, maximum + 1):
        count = length + 1
        base = [Fraction(1)] + [Fraction(0)] * length
        shunts = [Fraction(1)] * count
        edges = {}
        corrections = []
        for step in range(length):
            edges[(step, step + 1)] = Fraction(1, 3)
            result = exact_solution(count, edges, shunts, [0], [Fraction(1)])
            corrections.append([value - before for value, before in zip(result, base)])
            assert result[step + 1] > 0
        assert rank(corrections) == length
        # Mixed source/observation support can first couple through an entire
        # chordless path. Every strict subset of this path gives zero transfer.
        used = tuple(edges)
        for subset in combinations(used, length - 1):
            result = exact_solution(count, dict.fromkeys(subset, Fraction(1, 3)),
                                    [Fraction(1)] * count, [0], [Fraction(1)])
            assert result[-1] == 0
        sizes.append(length)
    return sizes


def verify_trials(library):
    rng = np.random.default_rng(117027)
    fixtures = [
        (12, [(i, i + 1) for i in range(10)] + [(1, 5), (4, 8), (5, 9), (3, 7)], [1, 3, 4, 5, 6, 7], [11]),
        (10, [(i, i + 1) for i in (0, 1, 2, 4, 5, 6, 7)] + [(1, 3), (4, 7)], [1, 2, 5, 6], [9]),
    ]
    max_errors = {}
    routes = Counter()
    count = 0
    for order, pairs, interior, ports in fixtures:
        weights = {edge: Fraction(int(w), 8) for edge, w in zip(pairs, rng.integers(1, 40, len(pairs)))}
        shunts = [Fraction(int(g), 64) for g in rng.integers(1, 8, order)]
        u, v = np.asarray(pairs).T
        adjacency = adjacency_from_edges(order, u, v, np.asarray(list(weights.values()), dtype=float))
        patch = PatchScenarios(adjacency, np.asarray(shunts, dtype=float), interior,
                               additional_ports=ports, library=library)
        try:
            group = np.arange(0, len(patch.weights), 2)
            model = TemplatePatch(patch, group, np.arange(len(patch.vertices)))
            ends = patch.index[patch.edit_edges]
            amps = AMPS(library, patch.baseline_matrix(), ends, np.arange(len(patch.vertices)))
            assert np.allclose(amps.green, np.linalg.inv(patch.baseline_matrix().toarray())[
                np.ix_(amps.vertices, amps.vertices)
            ], rtol=5e-13, atol=5e-13)
            for i in range(56):
                scale = Fraction(i % 11, 4)
                override = np.sort(rng.choice(len(patch.weights), min(i % 6, len(patch.weights)), replace=False))
                revised = weights.copy()
                for left, right in patch.edit_edges[group]:
                    revised[tuple(sorted((left, right)))] *= scale
                replacements = []
                for left, right in patch.edit_edges[override]:
                    key = tuple(sorted((left, right)))
                    revised[key] = weights[key] * (Fraction(0), Fraction(3, 5), Fraction(4, 1),
                                                  Fraction(1, 1 << 40))[int(rng.integers(0, 4))]
                    replacements.append(float(revised[key]))
                src = rng.choice(patch.vertices, 3, replace=True)
                dst = rng.choice(patch.vertices, 4, replace=True)
                currents = [Fraction(int(b), 17) for b in rng.integers(-8, 9, size=len(src))]
                exact = exact_solution(order, revised, shunts, src, currents)
                expected = np.array([float(exact[v]) for v in dst])
                values = np.asarray(currents, dtype=float)
                actual, method = model.solve(float(scale), override, replacements, src, values, dst)
                routes[method] += 1
                answers = {"template": actual}
                proposed = np.array([float(revised[tuple(sorted(edge))]) for edge in patch.edit_edges])
                changed = np.flatnonzero(proposed != patch.weights)
                changes = proposed[changed] - patch.weights[changed]
                for mode in ("partial-direct", "partial-gmres", "cached-direct", "cached-gmres"):
                    answers[mode] = amps.solve(changed, changes, patch.index[src], values,
                                               patch.index[dst], mode=mode)[0]
                for name, answer in answers.items():
                    max_errors[name] = max(max_errors.get(name, 0), scaled_error(answer, expected))
                count += 1
            assert routes["template"] > 0 and routes["refactor"] > 0
            for invalid_args in (
                (-1, [], [], [patch.vertices[0]], [1], [patch.vertices[0]]),
                (1, [0, 0], [1, 1], [patch.vertices[0]], [1], [patch.vertices[0]]),
                (1, [0], [-1], [patch.vertices[0]], [1], [patch.vertices[0]]),
            ):
                try:
                    model.solve(*invalid_args)
                except ValueError:
                    continue
                raise AssertionError("invalid request accepted")
        finally:
            patch.close()
    assert max(max_errors.values()) < 5e-9, max_errors
    return {"seed": 117027, "rational_cases": count, "max_scaled_error": max_errors, "routes": dict(routes)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps({"exact_chain_ranks": verify_chain(12), **verify_trials(args.library)}, indent=2))


if __name__ == "__main__":
    main()
