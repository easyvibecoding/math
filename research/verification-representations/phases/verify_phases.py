"""Exact signed-cycle checks and a two-terminal rank-two Gram solver."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "path-solve"))
from rational_planar_gram import rational_square_root, verify_planar_gram


def cycles_of_k4():
    for size in (3, 4):
        for subset in combinations(range(4), size):
            for tail in permutations(subset[1:]):
                if tail[0] < tail[-1]:
                    yield (subset[0], *tail)


def k4_regression():
    # z = (-1 + i sqrt(3))/2. Both edge directions are powers ±1 of z.
    edges = tuple(combinations(range(4), 2))
    cycles = tuple(cycles_of_k4())

    independent = {}
    for cycle in cycles:
        # These exponents refer to traversal directions, not to fixed edges.
        witness = next(s for s in product((1, -1), repeat=len(cycle)) if sum(s) % 3 == 0)
        independent[''.join(map(str, cycle))] = witness

    all_signings = list(product((1, -1), repeat=len(edges)))
    specifications = [(u, v, Q(-1, 2)) for u, v in edges]
    common = [s for s in all_signings if verify_planar_gram([Q(1)] * 4, specifications, s)]
    assert len(independent) == 7 and not common
    # The same datum also fails every-rank PSD, since the all-ones test is -2.
    ones_quadratic_form = 4 + 2 * len(edges) * Q(-1, 2)
    assert ones_quadratic_form == -2
    return {
        "independent_cycle_signings_in_traversal_order": independent,
        "global_signings_checked": len(all_signings),
        "global_signings_accepted": len(common),
        "ones_quadratic_form": str(ones_quadratic_form),
    }


def canonical_surd(center, radicand, sign):
    """Structural equality for center + sign*sqrt(radicand), over Q."""
    root = rational_square_root(radicand)
    if root is not None:
        return center + sign * root, Q(0), 0
    return center, radicand, sign


def candidates(a, b):
    if abs(a) > 1 or abs(b) > 1:
        raise ValueError("unit-vector correlations must be in [-1, 1]")
    center, radicand = a * b, (1 - a * a) * (1 - b * b)
    values = []
    for sign in (-1, 1):
        c = canonical_surd(center, radicand, sign)
        if c not in values:
            values.append(c)
    return values


def solve_parallel_paths(paths):
    """Run with at least one two-edge path, keeping ≤2 live terminal values."""
    initial = candidates(*paths[0])
    live = list(initial)
    excluded_by = {}
    comparisons = 0
    for i, path in enumerate(paths[1:], start=1):
        current = candidates(*path)
        kept = []
        for x in live:
            for y in current:
                comparisons += 1
                if x == y:
                    kept.append(x)
                    break
            else:
                excluded_by[x] = i
        live = kept
        if not live:
            certificate = [0, *sorted(set(excluded_by.values()))]
            assert len(certificate) <= 3
            return None, certificate, comparisons
    return live[0], None, comparisons


def theta_regression():
    a = (Q(4, 5), Q(4, 5))
    b = (Q(0), Q(24, 25))
    c = (Q(3, 5), Q(3, 5))
    paths = (a, b, c)
    expected = ((Q(7, 25), Q(1)), (Q(-7, 25), Q(7, 25)), (Q(-7, 25), Q(1)))
    for path, pair in zip(paths, expected, strict=True):
        assert candidates(*path) == [(r, Q(0), 0) for r in pair]
    for i, j in combinations(range(3), 2):
        assert solve_parallel_paths((paths[i], paths[j]))[0] is not None
    assert solve_parallel_paths(paths)[1] == [0, 1, 2]
    # Third coordinate means a rational multiple of sqrt(7).
    root, terminal = (Q(1), Q(0), Q(0)), (Q(7, 25), Q(24, 25), Q(0))
    middles = ((Q(4, 5), Q(3, 5), Q(0)), (Q(0), Q(1), Q(0)),
               (Q(3, 5), Q(9, 20), Q(1, 4)))

    def dot(v, w):
        return v[0] * w[0] + v[1] * w[1] + 7 * v[2] * w[2]

    vertices = (root, terminal, *middles)
    assert all(dot(v, v) == 1 for v in vertices)
    for (left, right), middle in zip(paths, middles, strict=True):
        assert (dot(root, middle), dot(terminal, middle)) == (left, right)
    assert root[0] * terminal[1] * middles[2][2] != 0

    costs = []
    for size in (16, 128, 1024):
        end, certificate, comparisons = solve_parallel_paths([a] * (size - 2) + [b, c])
        assert end is None and certificate == [0, size - 2, size - 1]
        costs.append({"paths": size, "simple_cycles": comb(size, 2),
                      "terminal_candidate_comparisons": comparisons,
                      "obstruction_path_indices": certificate})
    return {"endpoint_dot_options": [[str(x) for x in pair] for pair in expected],
            "combined_rank_exactly": 3,
            "rational_psd_completion": [[str(dot(v, w)) for w in vertices] for v in vertices],
            "costs": costs}


def irrational_terminal():
    paths = [(Q(1, 3), Q(0)), (Q(0), Q(1, 3))]
    choice, obstruction, comparisons = solve_parallel_paths(paths)
    assert choice == (Q(0), Q(8, 9), -1) and obstruction is None
    return {"center_radicand_sign": [str(choice[0]), str(choice[1]), choice[2]],
            "comparisons": comparisons}


def phase_near_identity():
    # Cayley phase t = (1 + i b)/(1 - i b) for b = 1/1000.
    b = Q(1, 1000)
    re, im = (1 - b * b) / (1 + b * b), 2 * b / (1 + b * b)
    dist_squared = (re - 1) ** 2 + im ** 2
    assert re * re + im * im == 1
    assert 0 < dist_squared < Q(1, 500) ** 2
    return {"real": str(re), "imaginary": str(im), "distance_to_identity_squared": str(dist_squared)}


if __name__ == "__main__":
    print(json.dumps({"k4": k4_regression(), "theta": theta_regression(),
                      "irrational_terminal": irrational_terminal(),
                      "nonidentity_near_identity": phase_near_identity()}, indent=2))
