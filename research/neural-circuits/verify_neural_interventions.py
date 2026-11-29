"""Exact arithmetic verification for the directed edit model."""

from fractions import Fraction
from itertools import combinations
import json
import random


def solve(matrix, sources, edits):
    """Run the original feedforward graph after applying its concrete edge edits."""
    state = list(sources)
    for target, row in enumerate(matrix):
        state[target] += sum(
            (row[source] + edits.get((source, target), 0)) * state[source]
            for source in range(target)
        )
    return state


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def masks(count):
    return [tuple(i for i in range(count) if bits & (1 << i)) for bits in range(1 << count)]


def mixed(values, count):
    coefficients = list(values)
    for i in range(count):
        for subset in range(1 << count):
            if subset & (1 << i):
                coefficients[subset] -= coefficients[subset ^ (1 << i)]
    return coefficients


def recover(single, pair, support, amounts):
    emitted = {}
    for i in support:
        state = single[i] + sum(pair[j, i] / single[j] * signal for j, signal in emitted.items())
        emitted[i] = amounts[i] * state
    return sum(emitted.values())


def verify_dags():
    seed = 170041
    rng = random.Random(seed)
    size = 7
    edges = [(i, j) for j in range(1, size) for i in range(j)]
    report = {"seed": seed, "fixtures": 256, "mixed_checks": 0,
              "detection_checks": 0, "visible_fixtures": 0, "recovered_responses": 0}
    for _ in range(report["fixtures"]):
        matrix = [[rng.randrange(-2, 3) if i < j else 0 for i in range(size)] for j in range(size)]
        source = [rng.randrange(-2, 3) for _ in range(size)]
        sink = [rng.randrange(-1, 2) for _ in range(size)]
        chosen = sorted(rng.sample(edges, 6), key=lambda edge: (edge[1], edge[0]))
        impulses = [solve(matrix, [int(k == target) for k in range(size)], {})
                    for _, target in chosen]
        start = solve(matrix, source, {})
        a = [start[tail] for tail, _ in chosen]
        b = [dot(sink, impulse) for impulse in impulses]
        transfer = [[impulses[first][tail] for first in range(len(chosen))] for tail, _ in chosen]
        reference = dot(sink, start)

        def evaluate(support, amount):
            return dot(sink, solve(matrix, source, {chosen[i]: amount[i] for i in support})) - reference

        amounts = [Fraction(rng.choice((-3, -1, 1, 3)), rng.randrange(1, 5)) for _ in chosen]
        supports = masks(len(chosen))
        scores = [evaluate(support, amounts) for support in supports]
        coefficients = mixed(scores, len(chosen))
        for subset, coefficient in zip(supports[1:], coefficients[1:], strict=True):
            value = a[subset[0]] * b[subset[-1]]
            for i in subset:
                value *= amounts[i]
            for before, after in zip(subset, subset[1:]):
                value *= transfer[after][before]
            assert value == coefficient
            report["mixed_checks"] += 1

        distance = []
        for i, input_overlap in enumerate(a):
            predecessor = [distance[j] + 1 for j in range(i) if transfer[i][j]]
            distance.append(min([1] + predecessor if input_overlap else predecessor, default=float("inf")))
        predicted = min((d for i, d in enumerate(distance) if b[i]), default=float("inf"))
        measured = min((len(support) for support, score in zip(supports, scores, strict=True) if score),
                       default=float("inf"))
        assert predicted == measured
        report["detection_checks"] += 1

        active = tuple(i for i in range(len(chosen)) if a[i] * b[i] != 0)
        if len(active) >= 3:
            report["visible_fixtures"] += 1
            unit = [Fraction(1)] * len(chosen)
            single = {i: evaluate((i,), unit) for i in active}
            pair = {(i, j): evaluate((i, j), unit) - single[i] - single[j]
                    for i, j in combinations(active, 2)}
            for packed in masks(len(active)):
                support = tuple(active[i] for i in packed)
                assert recover(single, pair, support, amounts) == evaluate(support, amounts)
                report["recovered_responses"] += 1
    return report


def verify_obstructions():
    # Sources enter at the tails 0, 2 and 4. The editable edges are
    # 0->1, 2->3 and 4->5. A latent transfer 3->4 changes the triple only.
    source = [1, 0, 0, 0, 1, 0]
    edits = [(0, 1), (2, 3), (4, 5)]
    comparisons = []
    for hidden in (0, 1):
        matrix = [[0] * 6 for _ in range(6)]
        matrix[2][1], matrix[4][3] = 1, hidden
        comparisons.append([
            sum(solve(matrix, source, {edits[i]: 1 for i in support})[1::2])
            for support in masks(3)
        ])
    assert comparisons[0][:-1] == comparisons[1][:-1] and comparisons[0][-1] != comparisons[1][-1]
    # Local addition at the boundary can acquire a mixed term downstream.
    assert 3**2 - 2**2 - 2**2 + 1**2 == 2
    return {"silent_middle_triple": [table[-1] for table in comparisons], "square_suffix_interaction": 2}


def verify_attention():
    rng = random.Random(170042)
    comparisons = 0
    for _ in range(32):
        routes = [tuple(Fraction(x, sum(weights)) for x in weights)
                  for weights in ([rng.randrange(1, 8) for _ in range(7)] for _ in range(5))]
        values = [tuple(Fraction(rng.randrange(-5, 6), 3) for _ in range(7)) for _ in range(6)]
        for route in routes[1:]:
            for value in values[1:]:
                delta = dot(route, value) - dot(route, values[0]) - dot(routes[0], value) + dot(routes[0], values[0])
                assert delta == dot([x-y for x,y in zip(route,routes[0],strict=True)],
                                    [x-y for x,y in zip(value,values[0],strict=True)])
                comparisons += 1
    return {"seed": 170042, "exact_mixed_scores": comparisons}


def main():
    print(json.dumps({"feedforward": verify_dags(), "obstructions": verify_obstructions(),
                      "local_attention": verify_attention()}, indent=2))


if __name__ == "__main__":
    main()
