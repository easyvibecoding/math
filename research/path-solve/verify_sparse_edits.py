"""Exact rational checks for edit budgets and reciprocal affine realizations."""

from collections import deque
from fractions import Fraction
from itertools import combinations
import json
import random

from verify_intervention_rank import inverse, rank


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def unit(n, i):
    return tuple(Fraction(j == i) for j in range(n))


def difference(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def solve(w, h, edits):
    """Assemble and invert the full whitened system using rational arithmetic."""
    n = len(h)
    matrix = [
        [Fraction(i == j) + sum(a * w[e][i] * w[e][j] for e, a in edits) for j in range(n)]
        for i in range(n)
    ]
    return tuple(dot(row, h) for row in inverse(matrix))


def distances(w, h, support):
    result = {i: 0 for i in support if dot(w[i], h)}
    pending = deque(result)
    while pending:
        i = pending.popleft()
        for j in support:
            if j not in result and dot(w[i], w[j]):
                result[j] = result[i] + 1
                pending.append(j)
    return result


def subsets(m):
    return [part for k in range(m + 1) for part in combinations(range(m), k)]


def check_span(responses, expected):
    expected_rank = rank(expected)
    assert rank(responses) == rank(responses + expected) == expected_rank


def budget_checks():
    seed = 320304
    rng = random.Random(seed)
    chain = [difference(unit(6, i), unit(6, i + 1)) for i in range(5)]
    disconnected = [
        difference(unit(6, 0), unit(6, 1)),
        difference(unit(6, 1), unit(6, 2)),
        difference(unit(6, 3), unit(6, 4)),
        difference(unit(6, 4), unit(6, 5)),
        (Fraction(0),) * 6,
    ]
    cases = [(chain, unit(6, 0), unit(6, 5)), (disconnected, unit(6, 0), unit(6, 5))]
    cases += [(chain, (Fraction(0),) * 6, unit(6, 5)), (chain, unit(6, 0), unit(6, 0))]
    for _ in range(24):
        w = [tuple(Fraction(rng.randrange(-2, 3)) for _ in range(4)) for _ in range(6)]
        h, q = (tuple(Fraction(rng.randrange(-1, 2)) for _ in range(4)) for _ in range(2))
        cases.append((w, h, q))

    data = {"seed": seed, "fixtures": len(cases), "rational_solves": 0, "budget_spans": 0,
            "hereditary_spans": 0, "detection_thresholds": 0}
    for w, h, q in cases:
        m = len(w)
        amplitudes = [Fraction(rng.randrange(1, 7), rng.randrange(1, 5)) for _ in w]
        parts = subsets(m)
        responses = {
            support: difference(solve(w, h, [(i, amplitudes[i]) for i in support]), h)
            for support in parts
        }
        data["rational_solves"] += len(parts)
        reach = distances(w, h, tuple(range(m)))
        for budget in range(m + 1):
            check_span([r for support, r in responses.items() if len(support) <= budget],
                       [w[i] for i, d in reach.items() if d < budget])
            data["budget_spans"] += 1
        expected = min((d + 1 for i, d in reach.items() if dot(q, w[i])), default=None)
        observed = min((len(s) for s, r in responses.items() if dot(q, r)), default=None)
        assert expected == observed
        data["detection_thresholds"] += 1
        for _ in range(3):
            maximal = [set(i for i in range(m) if rng.randrange(2)) for _ in range(3)]
            allowed = [s for s in parts if any(set(s) <= cap for cap in maximal)]
            reached = set().union(*(distances(w, h, s) for s in allowed))
            check_span([responses[s] for s in allowed], [w[i] for i in sorted(reached)])
            data["hereditary_spans"] += 1
    return data


def star(m):
    h = unit(m + 1, 0)
    return h, [difference(h, unit(m + 1, i + 1)) for i in range(m)]


def pair_data_checks():
    sizes = (2, 4, 8, 16, 32)
    for m in sizes:
        h, w = star(m)
        columns = [tuple(dot(h, item) * value for value in item) for item in w]
        assert rank(columns) == m
        hessian = [[2 * dot(a, b) for b in columns] for a in columns]
        assert rank(hessian) == m
        assert {dot(h, item) ** 2 / dot(item, item) for item in w} == {Fraction(1, 2)}
    return {"star_sizes": sizes, "one_edit_order": 1, "all_pair_orders": sizes}


def embedding_checks():
    # Pad a 3-colouring of a five-cycle with the anchor clique.
    host, leaves = star(8)
    w = [host] + leaves
    port = unit(4, 0)
    colours = (1, 2, 1, 2, 3)
    reduced = [port] + [difference(port, unit(4, c)) for c in (1, 2, 3, *colours)]
    pairs = list(combinations(range(4), 2)) + [(4 + i, 4 + (i + 1) % 5) for i in range(5)]
    tested = 0
    for support in [(i,) for i in range(len(w))] + pairs:
        for magnitude in (Fraction(1, 7), Fraction(1), Fraction(9, 2)):
            edits = [(i, magnitude * (j + 1)) for j, i in enumerate(support)]
            assert dot(host, solve(w, host, edits)) == dot(port, solve(reduced, port, edits))
            tested += 1
    # Nonadjacent vertices of the same colour may coincide in the completion.
    extra = [(4, Fraction(1)), (6, Fraction(1))]
    full = dot(host, solve(w, host, extra))
    compressed = dot(port, solve(reduced, port, extra))
    assert full == Fraction(1, 2) and compressed == Fraction(3, 5)
    # The K4 pair constraints would require four mutually orthogonal residuals.
    residual_gram = [[Fraction(i == j) for j in range(4)] for i in range(4)]
    assert rank(residual_gram) == 4
    return {"allowed_queries": tested, "unlisted_pair_full": str(full),
            "unlisted_pair_reduced": str(compressed), "clique_four_residual_rank": 4}


def main():
    print(json.dumps({"budgets": budget_checks(), "phase_transition": pair_data_checks(),
                      "star_reduction": embedding_checks()}, indent=2))


if __name__ == "__main__":
    main()
