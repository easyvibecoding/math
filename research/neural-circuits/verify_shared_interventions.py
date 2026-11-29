"""Verify anchored reconstruction and finite pair errors using exact fractions."""

from fractions import Fraction
from itertools import combinations, product
import json
import random


def identity(rank):
    return [[Fraction(i == j) for j in range(rank)] for i in range(rank)]


def add(a, b, sign=1):
    return [[v + sign * w for v, w in zip(x, y, strict=True)] for x, y in zip(a, b, strict=True)]


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in zip(*b, strict=True)] for row in a]


def scale(factor, matrix):
    return [[factor * value for value in row] for row in matrix]


def norm(matrix):
    return max(sum(abs(value) for value in row) for row in matrix)


def invert(matrix):
    size = len(matrix)
    rows = [a + b for a, b in zip(matrix, identity(size), strict=True)]
    for i in range(size):
        pivot = next((j for j in range(i, size) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("singular context matrix")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [entry / rows[i][i] for entry in rows[i]]
        for j in range(size):
            if j != i:
                factor = rows[j][i]
                rows[j] = [a - factor * b for a, b in zip(rows[j], rows[i], strict=True)]
    return [row[size:] for row in rows]


def evaluate(base, late, transfer, early, amplitudes):
    emitted = []
    result = base
    for i, amount in enumerate(amplitudes):
        arrived = early[i]
        for j in range(i):
            arrived = add(arrived, multiply(transfer[i, j], emitted[j]))
        emitted.append(scale(amount, arrived))
        result = add(result, multiply(late[i], emitted[i]))
    return result


def raw_boundary(matrix, right, left):
    result = matrix[0][0]
    if right:
        result += matrix[right][0]
    if left:
        result += matrix[0][left]
    if right and left:
        result += matrix[right][left]
    return result


def boundary_difference(raw):
    return [
        [value - (raw[i][0] if j else 0) - (raw[0][j] if i else 0) + (raw[0][0] if i and j else 0)
         for j, value in enumerate(row)]
        for i, row in enumerate(raw)
    ]


def measure(base, late, transfer, early):
    size = len(early)
    rank = len(base)
    table = {}
    for order in range(3):
        for support in combinations(range(size), order):
            matrix = evaluate(base, late, transfer, early, [int(i in support) for i in range(size)])
            raw = [[raw_boundary(matrix, i, j) for j in range(rank)] for i in range(rank)]
            table[support] = boundary_difference(raw)
    observed_base = table[()]
    pivots = [add(table[i,], observed_base, -1) for i in range(size)]
    pairs = {
        (i, j): add(add(add(table[j, i], pivots[i], -1), pivots[j], -1), observed_base, -1)
        for i, j in transfer
    }
    return observed_base, pivots, pairs, rank * rank * len(table)


def normalize(pivots, pairs):
    inverses = [invert(pivot) for pivot in pivots]
    return {(i, j): multiply(inverses[i], matrix) for (i, j), matrix in pairs.items()}


def bound_noisy_response(base, pivots, pairs, measured_base, measured_pivots, measured_pairs, amounts):
    normalized = normalize(measured_pivots, measured_pairs)
    pivot_errors = [norm(add(a, b, -1)) for a, b in zip(pivots, measured_pivots, strict=True)]
    inverse_bounds = [
        1 / (1 / norm(invert(measured_pivots[i])) - error)
        for i, error in enumerate(pivot_errors)
    ]
    assert all(bound > 0 for bound in inverse_bounds)
    transfer_errors = {
        (i, j): inverse_bounds[i] * (norm(add(pairs[i, j], matrix, -1)) +
                                    pivot_errors[i] * norm(normalized[i, j]))
        for (i, j), matrix in measured_pairs.items()
    }
    rank = len(base)
    measured = []
    errors = []
    output_error = norm(add(base, measured_base, -1))
    for i, amount in enumerate(amounts):
        arrived = identity(rank)
        error = Fraction(0)
        for j in range(i):
            transfer = normalized[i, j]
            delta = transfer_errors[i, j]
            arrived = add(arrived, multiply(transfer, measured[j]))
            error += (norm(transfer) + delta) * errors[j] + delta * norm(measured[j])
        measured.append(scale(amount, arrived))
        errors.append(abs(amount) * error)
        output_error += (
            (norm(measured_pivots[i]) + pivot_errors[i]) * errors[i] +
            pivot_errors[i] * norm(measured[i])
        )
    return output_error


def verify_reconstruction():
    seed = 194071
    rng = random.Random(seed)
    exact_checks = noise_checks = acquired_queries = 0
    for rank in (1, 2, 3):
        size = 4

        def matrix(denominator):
            return [[Fraction(rng.randrange(-3, 4), denominator) for _ in range(rank)] for _ in range(rank)]

        for _ in range(24):
            base = matrix(3)
            late = [add(identity(rank), matrix(16)) for _ in range(size)]
            early = [add(identity(rank), matrix(16)) for _ in range(size)]
            transfer = {(i, j): matrix(5) for i in range(size) for j in range(i)}
            m_base, pivots, pairs, queries = measure(base, late, transfer, early)
            normalized = normalize(pivots, pairs)
            acquired_queries += queries
            identity_inputs = [identity(rank)] * size
            for mask in range(1 << size):
                amounts = [
                    Fraction(rng.choice((-3, -2, -1, 1, 2, 3)), 2) if mask & (1 << i) else Fraction()
                    for i in range(size)
                ]
                truth = evaluate(base, late, transfer, early, amounts)
                exact = evaluate(m_base, pivots, normalized, identity_inputs, amounts)
                assert truth == exact
                exact_checks += 1
            amounts = [Fraction(rng.randrange(-3, 4), 2) for _ in range(size)]
            measured_base = add(base, matrix(2000))
            measured_pivots = [add(pivot, matrix(2000)) for pivot in pivots]
            measured_pairs = {ij: add(pair, matrix(2000)) for ij, pair in pairs.items()}
            bound = bound_noisy_response(
                base, pivots, pairs, measured_base, measured_pivots, measured_pairs, amounts,
            )
            approximate = evaluate(
                measured_base, measured_pivots, normalize(measured_pivots, measured_pairs),
                identity_inputs, amounts,
            )
            assert norm(add(evaluate(base, late, transfer, early, amounts), approximate, -1)) <= bound
            noise_checks += 1
    return {"seed": seed, "instances": 72, "acquired_scalar_queries": acquired_queries,
            "arbitrary_amplitude_reconstructions": exact_checks, "certified_noise_checks": noise_checks}


def verify_sharpness():
    rank = 2
    base = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    maps = [identity(rank), identity(rank)]
    zero = scale(0, identity(rank))
    hidden = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    tests = 0
    full_difference = None
    for left, first, second, right in product((0, 1), repeat=4):
        models = [evaluate(base, maps, {(1, 0): k}, maps, (first, second)) for k in (zero, hidden)]
        difference = raw_boundary(models[1], right, left) - raw_boundary(models[0], right, left)
        assert difference == left * first * second * right
        if sum((left, first, second, right)) < 4:
            tests += 1
        else:
            full_difference = int(difference)
    return {"agree_through_order_three": tests, "full_interaction_difference": full_difference}


def verify_discrete_remainder():
    seed = 194072
    rng = random.Random(seed)
    checks = 0
    for size in range(3, 9):
        for _ in range(12):
            responses = [rng.randrange(-50, 51) for _ in range(1 << size)]
            for active in range(1 << size):
                edits = [i for i in range(size) if active & (1 << i)]

                def interaction(subset, background=0):
                    value = 0
                    for flags in product((0, 1), repeat=len(subset)):
                        mask = background | sum(flag << edit for flag, edit in zip(flags, subset, strict=True))
                        value += (-1) ** (len(subset) - sum(flags)) * responses[mask]
                    return value

                low_order = sum(interaction(subset) for order in range(3) for subset in combinations(edits, order))
                remainder = sum(
                    interaction(triple, sum(1 << j for j in edits if j > triple[-1]))
                    for triple in combinations(edits, 3)
                )
                assert responses[active] == low_order + remainder
                checks += 1
    return {"seed": seed, "conditioned_third_difference_checks": checks}


if __name__ == "__main__":
    print(json.dumps({
        "reconstruction": verify_reconstruction(),
        "sharpness": verify_sharpness(),
        "finite_pair_remainder": verify_discrete_remainder(),
    }, indent=2))
