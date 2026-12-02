"""Exact finite three-dimensional KS calculations with standard Python."""

import itertools
import json
import math
from fractions import Fraction
from functools import cache
from pathlib import Path


HERE = Path(__file__).resolve().parent


def primitive(ray):
    divisor = math.gcd(*ray)
    if not divisor:
        raise ValueError("zero ray")
    coords = tuple(c // divisor for c in ray)
    return coords if next(c for c in coords if c) > 0 else tuple(-c for c in coords)


def geometry(rays):
    if len(set(map(primitive, rays))) != len(rays):
        raise ValueError("repeated ray")
    edges = {
        (i, j)
        for i, j in itertools.combinations(range(len(rays)), 2)
        if sum(a * b for a, b in zip(rays[i], rays[j])) == 0
    }
    bases = [
        (i, j, k)
        for i, j, k in itertools.combinations(range(len(rays)), 3)
        if {(i, j), (i, k), (j, k)} <= edges
    ]
    return edges, bases


def colouring(n, edges, bases):
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    masks = [sum(1 << i for i in b) for b in bases]

    def search(ones, excluded):
        pending = [b & ~excluded for b in masks if not (b & ones)]
        if not pending:
            return ones
        choices = min(pending, key=int.bit_count)
        while choices:
            bit = choices & -choices
            choices ^= bit
            found = search(ones | bit, excluded | neighbors[bit.bit_length() - 1])
            if found is not None:
                return found
        return None

    ones = search(0, 0)
    if ones is None:
        return None
    witness = [i for i in range(n) if ones >> i & 1]
    if (any(i in witness and j in witness for i, j in edges) or
            any(sum(i in witness for i in b) != 1 for b in bases)):
        raise ArithmeticError("invalid colouring witness")
    return witness


def square_free_closure(n, edges, first):
    """Search both possible diagonal identifications for every 4-cycle."""
    def merge(classes, i, j):
        source, target = classes[j], classes[i]
        return tuple(min(source, target) if value in (source, target) else value
                     for value in classes)

    @cache
    def search(classes):
        current = {tuple(sorted((classes[i], classes[j]))) for i, j in edges}
        if any(i == j for i, j in current):
            return None
        neighbors = [set() for _ in classes]
        for i, j in current:
            neighbors[i].add(j)
            neighbors[j].add(i)
        forced = None
        for i, j in itertools.combinations(sorted(set(classes)), 2):
            shared = sorted(neighbors[i] & neighbors[j])
            if len(shared) >= 2:
                forced = ((i, j), (shared[0], shared[1]))
                break
        if forced is None:
            rename = {i: k for k, i in enumerate(sorted(set(classes)))}
            return tuple(rename[i] for i in classes), {
                tuple(sorted((rename[i], rename[j]))) for i, j in current
            }
        return search(merge(classes, *forced[0])) or search(merge(classes, *forced[1]))

    return search(merge(tuple(range(n)), *first))


def static_checks():
    rays = json.loads((HERE / "ck31.json").read_text())["rays"]
    edges, bases = geometry(rays)
    n = len(rays)
    if colouring(n, edges, bases) is not None:
        raise ArithmeticError("witness unexpectedly colourable")
    deletions = [
        colouring(n, {e for e in edges if v not in e}, [b for b in bases if v not in b])
        for v in range(n)
    ]
    if any(c is None for c in deletions):
        raise ArithmeticError("witness unexpectedly noncritical")
    basis_edges = {edge for b in bases for edge in itertools.combinations(b, 2)}
    if any(colouring(n, edges - {edge}, bases) is None for edge in edges - basis_edges):
        raise ArithmeticError("a free edge is redundant")
    survivors = {}
    for pair in itertools.combinations(range(n), 2):
        outcome = square_free_closure(n, edges, pair)
        if outcome is not None:
            classes, quotient = outcome
            survivors["-".join(map(str, pair))] = {
                "rays": len(set(classes)), "edges": len(quotient)
            }
    print(json.dumps({
        "rays": n,
        "orthogonal_pairs": len(edges),
        "bases": len(bases),
        "colourable": False,
        "deleted_ray_colourings": deletions,
        "checked_initial_merges": math.comb(n, 2),
        "merges_surviving_square_free_propagation": survivors,
        "essential_free_edges": len(edges - basis_edges),
        "probability_constants": exact_bounds(),
    }, indent=2, sort_keys=True))


def exact_bounds():
    Q = Fraction
    t, root_t = Q(12, 25), Q(693, 1000)
    delta, root_delta, sqrt_floor = Q(1, 25), Q(1, 5), Q(99, 100)
    if not (delta == 1 - 2 * t and root_delta**2 == delta
            and root_t**2 > t and sqrt_floor**2 < 1 - delta**2):
        raise ArithmeticError("invalid rational square-root bounds")
    pair = 4 * delta * root_delta / (3 * 3 * (1 - delta) * sqrt_floor)
    if pair != Q(10, 2673) or pair >= Q(3, 800):
        raise ArithmeticError("invalid pair-event bound")
    if 3 * root_t - 2 != Q(79, 1000):
        raise ArithmeticError("invalid one-ray bound")
    budget = max(
        n * (n + 29) // 20 + min(3 * b, 4 * (3 * b - n))
        for b in range(10) for n in range(3 * b + 1)
    )
    bound = 9 * Q(79, 1000) + budget * Q(3, 800)
    if budget != 76 or bound != Q(249, 250):
        raise ArithmeticError("invalid nine-basis probability bound")

    t_ten, root_t_ten = Q(47, 100), Q(68557, 100000)
    delta_ten, root_delta_ten = 1 - 2 * t_ten, Q(49, 200)
    inverse_sqrt, pi_lower = Q(501, 500), Q(6283, 2000)
    if not (root_delta_ten**2 > delta_ten and root_t_ten**2 > t_ten
            and inverse_sqrt**2 * (1 - delta_ten**2) > 1):
        raise ArithmeticError("invalid ten-basis square-root bounds")
    pair_ten = (4 * delta_ten * root_delta_ten * inverse_sqrt / (3 * pi_lower)
                * (1 + delta_ten / (5 * (1 - delta_ten))))
    pair_upper_ten = Q(317, 50000)
    failure_ten = 10 * (3 * root_t_ten - 2) + 68 * pair_upper_ten
    if not (pair_ten < pair_upper_ten and failure_ten == Q(49911, 50000)):
        raise ArithmeticError("invalid ten-basis probability bound")
    return {
        "pair_upper": str(pair),
        "max_budget": budget,
        "failure_upper": str(bound),
        "ten_basis_pair_upper": str(pair_ten),
        "ten_basis_failure_upper_at_budget_68": str(failure_ten),
    }


if __name__ == "__main__":
    static_checks()
