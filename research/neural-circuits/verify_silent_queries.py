"""Exact verification for bounded-support recovery and on/off lower bounds."""

from fractions import Fraction
from itertools import product
import json
from math import comb, prod
import random

from silent_query_recovery import recover
from verify_neural_interventions import dot, solve


def graph_oracle(sources, readouts, transfers, baseline=0):
    """Build a physical DAG of separate editable tail-to-head edges."""
    size = len(sources)
    matrix = [[0] * (2 * size) for _ in range(2 * size)]
    start, end = [0] * (2 * size), [0] * (2 * size)
    for i in range(size):
        start[2 * i] = sources[i]
        end[2 * i + 1] = readouts[i]
        for j in range(i):
            matrix[2 * i][2 * j + 1] = transfers.get((i, j), 0)

    def evaluate(values):
        return baseline + dot(end, solve(matrix, start, {(2 * i, 2 * i + 1): values[i] for i in range(size)}))

    return evaluate


def checked_recover(oracle, size, h, rng, **settings):
    queries = []

    def instrumented(values):
        assert all(0 <= value <= 1 for value in values)
        if settings.get("binary_nonnegative"):
            assert all(value in (0, 1) for value in values)
        assert sum(bool(value) for value in values) <= min(size, h + 2)
        queries.append(values)
        return oracle(values)

    response = recover(instrumented, size, rng, **settings)
    assert response.queries == len(queries) == len(set(queries))
    visible = size - h
    context_count = 1 + visible + comb(visible, 2)
    depth = max(0, h - 1).bit_length()
    query_bound = 2 + 6 * size + 2 * context_count + 2 * h * depth + 6 * h + 4 * comb(size, 2)
    assert response.queries <= query_bound
    return response


def signed_fixtures():
    seed = 177013
    rng = random.Random(seed)
    fixtures = points = silent_fixtures = all_silent = 0
    maximum_queries = 0
    for size in range(3, 10):
        for index in range(12):
            sources = [rng.choice((-2, -1, 0, 0, 1, 2)) for _ in range(size)]
            readouts = [rng.choice((-2, -1, 0, 0, 1, 2)) for _ in range(size)]
            if index == 0:
                # A chain with no visible singleton, including its two endpoints.
                sources = [1] + [0] * (size - 1)
                readouts = [0] * (size - 1) + [-1]
            transfer = {(i, j): rng.choice((-2, -1, 0, 0, 1, 2)) for i in range(size) for j in range(i)}
            oracle = graph_oracle(sources, readouts, transfer, Fraction(rng.randrange(-3, 4), 3))
            h = sum(a * b == 0 for a, b in zip(sources, readouts, strict=True))
            recovered = checked_recover(oracle, size, h, rng)
            for values in product((0, 1), repeat=size):
                points += 1
                assert oracle(values) == recovered.evaluate(values)
            for _ in range(20):
                values = [Fraction(rng.randrange(-5, 6), rng.randrange(1, 5)) for i in range(size)]
                points += 1
                assert oracle(values) == recovered.evaluate(values)
            fixtures += 1
            silent_fixtures += bool(h)
            all_silent += h == size
            maximum_queries = max(maximum_queries, recovered.queries)
    return {
        "seed": seed, "graphs": fixtures, "with_silent_edits": silent_fixtures,
        "all_singletons_silent": all_silent, "exact_response_checks": points,
        "largest_acquisition_query_count": maximum_queries,
    }


def needle_graph(h, mandatory):
    last = h + 1
    outer = [1] + [0] * h + [1]
    transfers = {
        (i, j): -1 if i < last and i not in mandatory else 1
        for i in range(1, last + 1) for j in range(i)
        if not any(j < k < i for k in mandatory)
    }
    return graph_oracle(outer, outer, transfers)


def binary_family():
    rng = random.Random(177014)
    graph_count = tests = 0
    for h in range(1, 6):
        for assignment in product((0, 1), repeat=h):
            mandatory = {i + 1 for i, bit in enumerate(assignment) if bit}
            oracle = needle_graph(h, mandatory)
            for middle in product((0, 1), repeat=h):
                assert oracle((1, *middle, 1)) == 2 + (middle == assignment)
                tests += 1
            recovered = checked_recover(oracle, h + 2, h, rng)
            for _ in range(12):
                graded = tuple(Fraction(rng.randrange(-3, 4), 2) for _ in range(h + 2))
                assert recovered.evaluate(graded) == oracle(graded)
            graph_count += 1
    return {"seed": 177014, "graphs": graph_count, "binary_address_checks": tests}


def needle_benchmark():
    size, h = 100, 30
    rng = random.Random(177015)
    required = set(range(1, h + 1, 2))

    def oracle(values):
        hidden = prod(values[i] if i in required else 1 - values[i] for i in range(1, h + 1))
        return values[0] + sum(values[h + 1:]) + values[0] * values[h + 1] * hidden

    recovered = checked_recover(oracle, size, h, rng)
    for _ in range(100):
        values = [Fraction(rng.randrange(-5, 6), 3) for i in range(size)]
        assert recovered.evaluate(values) == oracle(values)
    return {
        "seed": 177015, "edits": size, "silent": h,
        "binary_worst_case_lower_bound": 2**h,
        "graded_queries": recovered.queries, "largest_query_support": recovered.largest_support,
        "failure_probability_bound": str(recovered.failure_bound), "readback_checks": 100,
    }


def degenerate_grid():
    # At the only sampled center (1/4, 1/4), both silent first derivatives
    # vanish even though changing the two coordinates together has an effect.
    oracle = graph_oracle(
        [1, 0, 0, 1], [1, 0, 0, 1],
        {(1, 0): -4, (2, 0): -4, (2, 1): -4, (3, 0): Fraction(1, 16),
         (3, 1): Fraction(1, 16), (3, 2): Fraction(1, 16)},
    )
    recovered = checked_recover(oracle, 4, 2, random.Random(0), grid_size=1)
    point = (1, 0, 0, 1)
    assert recovered.order == (0, 3) and recovered.evaluate(point) != oracle(point)
    return {"grid_size": 1, "missed_response": str(oracle(point) - recovered.evaluate(point))}


def nonnegative_binary():
    seed = 177016
    rng = random.Random(seed)
    fixtures = points = 0
    for size in range(5, 9):
        for _ in range(8):
            sources = [rng.randrange(2) for _ in range(size)]
            readouts = [rng.randrange(2) for _ in range(size)]
            transfers = {(i, j): rng.randrange(2) for i in range(size) for j in range(i)}
            oracle = graph_oracle(sources, readouts, transfers)
            h = sum(a * b == 0 for a, b in zip(sources, readouts, strict=True))
            recovered = checked_recover(oracle, size, h, None, binary_nonnegative=True)
            assert recovered.failure_bound == 0
            for values in product((0, 1), repeat=size):
                assert recovered.evaluate(values) == oracle(values)
                points += 1
            fixtures += 1
    return {"seed": seed, "graphs": fixtures, "exact_response_checks": points}


if __name__ == "__main__":
    print(json.dumps({
        "signed_dags": signed_fixtures(),
        "binary_family": binary_family(),
        "hundred_edit_needle": needle_benchmark(),
        "degenerate_grid": degenerate_grid(),
        "nonnegative_binary": nonnegative_binary(),
    }, indent=2))
