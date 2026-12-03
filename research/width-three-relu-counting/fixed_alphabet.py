"""Exact width-three compiler and an independent rational input-partition check."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from random import Random


COPY_X = (1, 0, 0, 0)
COPY_P = (0, 1, 0, 0)
COPY_Z = (0, 0, 1, 0)
ZERO = (0, 0, 0, 0)
ALPHABET = {-1, 0, 1, 2}
OUTPUT = (-1, 0, 0, 1)


def binary(number):
    return [int(bit) for bit in f"{number:b}"] if number else []


def compile_network(weights, target):
    """Rows encode three incoming weights followed by one bias."""
    if min([target, *weights]) < 0:
        raise ValueError("nonnegative binary integers are required")
    layers = [(COPY_X, ZERO, ZERO)]
    for weight in weights:
        # Preserve the orbit x and the sum p while forming clip(16x-7).
        layers.append((COPY_X, COPY_P, (2, 0, 0, 0)))
        layers.extend([(COPY_X, COPY_P, (0, 0, 2, 0))] * 3)
        layers.extend([(COPY_X, COPY_P, (0, 0, 1, -1))] * 7)
        layers.extend([(COPY_X, COPY_P, (0, 0, -1, 1))] * 2)
        for digit in reversed(binary(weight)):
            layers.append((COPY_X, (0, 1, digit, 0), (0, 0, 2, 0)))

        # Replace x by min(1, |4x-2|). All layers remain width three.
        layers.extend([((2, 0, 0, 0), COPY_P, ZERO)] * 2)
        layers.append(((1, 0, 0, -1), COPY_P, (-1, 0, 0, 1)))
        layers.append(((1, 0, -1, -1), COPY_P, (-1, 0, 1, 1)))
        layers.append(((-1, 0, -1, 1), COPY_P, ZERO))
        layers.append(((-1, 0, 0, 1), COPY_P, ZERO))

    for digit in binary(target):
        layers.append((COPY_X, COPY_P, (0, 0, 2, digit)))
    layers.append((COPY_X, (0, 1, -1, 0), (0, -1, 1, 0)))
    layers.append(((2, 0, 0, 0), (0, 1, 1, 0), ZERO))
    layers.append(((1, 0, 0, -1), COPY_P, (-1, 0, 0, 1)))
    layers.extend([((2, 0, 0, 0), COPY_P, (0, 0, 2, 0))] * 2)
    layers.append(((-1, -1, -1, 1), ZERO, ZERO))
    return layers, OUTPUT


def affine(row, state):
    return row[3] + sum(coef * x for coef, x in zip(row, state))


def evaluate(network, x):
    layers, output = network
    state = (x, Q(0), Q(0))
    for rows in layers:
        state = tuple(max(0, affine(row, state)) for row in rows)
    return affine(output, state)


def exact_pieces(network):
    """Split solely at actual preactivation zeros, with no digit or orbit rules."""
    layers, output = network
    cells = [(Q(0), Q(1), ((1, 0), (0, 0), (0, 0)))]
    for rows in layers:
        refined = []
        for left, right, old in cells:
            slopes, offsets = zip(*old)
            pre = [(affine((*row[:3], 0), slopes), affine(row, offsets)) for row in rows]
            cuts = {left, right}
            for slope, offset in pre:
                if slope:
                    root = Q(-offset, slope)
                    if left < root < right:
                        cuts.add(root)
            points = sorted(cuts)
            for a, b in zip(points, points[1:]):
                midpoint = (a + b) / 2
                state = tuple((m, c) if m * midpoint + c > 0 else (0, 0) for m, c in pre)
                if refined and refined[-1][1] == a and refined[-1][2] == state:
                    refined[-1] = (refined[-1][0], b, state)
                else:
                    refined.append((a, b, state))
        cells = refined
    for left, right, state in cells:
        slopes, offsets = zip(*state)
        yield left, right, affine((*output[:3], 0), slopes), affine(output, offsets)


def encoded_input(word):
    state = Q(1, 2)
    for bit in reversed(word):
        state = (2 + (state if bit else -state)) / 4
    return state


def expected_roots(weights, target):
    words = [word for word in product((0, 1), repeat=len(weights))
             if sum(a * b for a, b in zip(weights, word)) == target]
    values = {encoded_input(word) for word in words}
    assert len(values) == len(words)
    return values


def check_instance(weights, target):
    network = compile_network(weights, target)
    assert len(network[0]) == (7 + 19 * len(weights) + sum(a.bit_length() for a in weights)
                              + target.bit_length())
    assert all(coef in ALPHABET for layer in network[0] for row in layer for coef in row)
    assert set(network[1]) <= ALPHABET
    expected = expected_roots(weights, target)
    actual = set()
    sublevel_measure = Q(0)
    for lo, hi, slope, offset in exact_pieces(network):
        assert 0 <= slope * lo + offset <= 1 and 0 <= slope * hi + offset <= 1
        assert slope or offset, (weights, target, lo, hi, "zero interval")
        if not expected:
            assert slope == 0 and offset == 1, (weights, target, lo, hi, "NO is not constant one")
        if slope and lo <= Q(-offset, slope) <= hi:
            actual.add(Q(-offset, slope))
        if slope > 0:
            sublevel_measure += max(0, min(hi, (Q(1, 2) - offset) / slope) - lo)
        elif slope < 0:
            sublevel_measure += max(0, hi - max(lo, (Q(1, 2) - offset) / slope))
        elif offset <= Q(1, 2):
            sublevel_measure += hi - lo
    assert actual == expected, (weights, target, expected, actual)
    assert sublevel_measure == Q(len(expected), 8 * 4 ** len(weights))
    assert all(evaluate(network, x) == 0 for x in actual)
    return len(actual)


def run_checks():
    # Include empty lists, duplicate/zero weights, exact boundaries, YES and constant-NO.
    instances = [((), 0), ((), 1), ((1,), 0), ((1,), 1), ((2,), 1),
                 ((0, 1, 1), 1), ((2, 3, 5, 7), 5), ((0, 0, 0, 0), 0)]
    rng = Random(20261203)
    for _ in range(72):
        weights = tuple(rng.randrange(9) for _ in range(rng.randrange(7)))
        instances.append((weights, rng.randrange(2 + sum(weights))))
    counts = [check_instance(weights, target) for weights, target in instances]
    a = (1 << 500) + 21
    cases = [((a,), a), ((a,), a + 1)]
    for weights, target in cases:
        counts.append(check_instance(weights, target))
    print(json.dumps({"instances": len(counts), "yes": sum(c != 0 for c in counts),
                      "no_constant_one": sum(c == 0 for c in counts), "total_exact_roots": sum(counts),
                      "exact_half_sublevel_measures": len(counts),
                      "two_identical_items_roots": [str(x) for x in sorted(expected_roots((1, 1), 1))],
                      "binary_stress_bits": a.bit_length(), "random_seed": 20261203}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, nargs="+", metavar="INT",
                        help="serialize target followed by any number of nonnegative integer weights")
    args = parser.parse_args()
    if args.emit:
        print(json.dumps(compile_network(args.emit[1:], args.emit[0])))
    else:
        run_checks()
