#!/usr/bin/env python3
"""Check the explicit discrete reduction and interval test with exact arithmetic."""

from fractions import Fraction as Q
from itertools import product
from random import Random

from discrete import interval_has_code, subset_sum_network
from verify import affine, analyze, parse_network


def code(digits):
    value = Q(0)
    for digit in reversed(digits):
        value = (value + digit) / 4
    return value


def execute(spec, value):
    start, end = spec[0]
    point = tuple(a + value * (b - a) for a, b in zip(start, end))
    for layer in spec[1]:
        point = tuple(max(0, affine(row, point)) for row in layer)
    return affine(spec[2], point)


def check_reduction():
    checked = 0
    for n in range(5):
        for weights in product(range(3), repeat=n):
            target = sum(weights) // 2
            generated = subset_sum_network(list(weights), target)
            assert len(generated["hidden"]) == 4 * n
            assert all(len(layer) == 2 for layer in generated["hidden"])
            built = parse_network(generated)
            eta = Q(1, 2 * (1 + sum(weights)))
            for digits in product((1, 3), repeat=n):
                subset_total = sum(weight for weight, digit in zip(weights, digits) if digit == 3)
                assert execute(built, code(digits)) == eta * (subset_total - target)
                checked += 1
    bad = subset_sum_network([2], 1)
    exact = parse_network(bad)
    assert all(execute(exact, Q(digit, 4)) != 0 for digit in (1, 3))
    assert execute(exact, Q(7, 24)) == 0
    assert analyze(bad)["zero_exists"]
    print(f"{checked} exact digit evaluations agree with Subset Sum, including the one-digit domain gap.")


def check_intervals():
    random = Random(20261202)
    for n in range(8):
        codes = [code(digits) for digits in product((1, 3), repeat=n)]
        for _ in range(200):
            a, b = sorted(Q(random.randrange(-50, 200), random.randrange(20, 160))
                          for _ in range(2))
            assert interval_has_code(a, b, n) == any(a <= x <= b for x in codes)
        for value in codes:
            assert interval_has_code(value, value, n)

    huge = 10**100
    assert interval_has_code(Q(1, 3), Q(17, 50), huge)
    assert not interval_has_code(Q(1, 2), Q(3, 4), huge)
    assert not interval_has_code(Q(1, 3), Q(1, 3), huge)
    assert not interval_has_code(Q(1), Q(1), huge)
    assert interval_has_code(Q(0), Q(1, 3), huge)
    print("1600 seeded interval queries and all small code points agree with enumeration.")
    print("Five binary-length stress cases pass with n = 10**100.")


if __name__ == "__main__":
    check_reduction()
    check_intervals()
