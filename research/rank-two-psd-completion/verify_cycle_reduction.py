"""Check the rational X3C-to-cycle reduction with exact arithmetic."""

import json
import sys
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "path-solve"))
from rational_planar_gram import cycle_accepts, verify_planar_gram

ONE = (Fraction(1), Fraction(0))
I = (Fraction(0), Fraction(1))


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def signed_phase(z, sign):
    real, imag = z
    return real, sign * imag


def cycle_product(phases, signs):
    total = ONE
    for phase, sign in zip(phases, signs, strict=True):
        total = multiply(total, signed_phase(phase, sign))
    return total


def primes_split_in_gaussian_integers(count):
    p = 5
    while count:
        if all(p % divisor for divisor in range(3, isqrt(p) + 1, 2)):
            yield p
            count -= 1
        p += 4


def element_phases(count):
    for p in primes_split_in_gaussian_integers(count):
        for b in range(1, isqrt(p // 2) + 1):
            a = isqrt(p - b * b)
            if a * a + b * b == p:
                yield Fraction(a * a - b * b, p), Fraction(2 * a * b, p)
                break
        else:
            raise AssertionError(f"No two-square representation of {p}")


def build_cycle(universe_size, triples):
    phases = tuple(element_phases(universe_size))
    occurrences = [0] * universe_size
    path = []
    for triple in triples:
        value = ONE
        for j in triple:
            value = multiply(value, phases[j])
            occurrences[j] += 1
        path.append(value)
    balance = ONE
    for phase, count in zip(phases, occurrences, strict=True):
        exponent = count - 2
        factor = signed_phase(phase, -1 if exponent < 0 else 1)
        for _ in range(abs(exponent)):
            balance = multiply(balance, factor)
    path.append(balance)

    quarter_turns = 0
    for j, phase in enumerate(path):
        if abs(phase[0]) > abs(phase[1]):
            phase = multiply(I, phase)
            quarter_turns += 1
        if phase[0] < 0:
            phase = (-phase[0], -phase[1])
            quarter_turns += 2
        path[j] = phase
    padding = 3 if quarter_turns % 2 else 4
    return tuple(path) + (I,) * padding, padding


def three_dimensional_witness(phases, padding):
    point = ONE
    vertices = [(*point, Fraction(0))]
    for phase in phases[:-padding]:
        point = multiply(point, phase)
        vertices.append((*point, Fraction(0)))
    e1 = (Fraction(1), Fraction(0), Fraction(0))
    e2 = (Fraction(0), Fraction(1), Fraction(0))
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    return vertices + ([e3, e2] if padding == 3 else [e3, e1, e3])


def brute_cover(universe_size, triples):
    for chosen in product((False, True), repeat=len(triples)):
        elements = [j for flag, triple in zip(chosen, triples, strict=True) if flag for j in triple]
        if sorted(elements) == list(range(universe_size)):
            return chosen
    return None


def verify_reduction(universe_size, triples):
    cover = brute_cover(universe_size, triples)
    phases, padding = build_cycle(universe_size, triples)
    vertices = three_dimensional_witness(phases, padding)
    edges = []
    assert len(vertices) == len(phases) >= 4
    for j, (real, imag) in enumerate(phases):
        assert 0 <= real and real * real <= Fraction(1, 2)
        assert real * real + imag * imag == 1
        h = (j + 1) % len(phases)
        assert sum(x * x for x in vertices[j]) == 1
        assert sum(x * y for x, y in zip(vertices[j], vertices[h], strict=True)) == real
        edges.append((j, h, real))

    # Check the direct rational construction of a signing from a source witness.
    if cover is not None:
        signs = [-1 if flag else 1 for flag in cover] + [-1] + [1] * padding
        if cycle_product(phases, signs) == (-Fraction(1), Fraction(0)):
            signs[-1] = -1
        assert cycle_product(phases, signs) == ONE

    # Exhaustive test on small fixtures. Fix the first sign by conjugation.
    n = len(phases)
    witness = next(
        ((1, *signs) for signs in product((-1, 1), repeat=n - 1)
         if cycle_product(phases, (1, *signs)) == ONE),
        None,
    )
    assert (witness is not None) == (cover is not None)
    if witness is not None:
        orientation = [sign if phase[1] >= 0 else -sign
                       for phase, sign in zip(phases, witness, strict=True)]
        assert verify_planar_gram([Fraction(1)] * n, edges, orientation)
    return cover is not None, padding


def verify_quadratic_cases():
    # Includes the dependent classes -1, -2, -3 and -6 and a merge of 2 with 8.
    cases = (
        ([(1, 2, 1), (2, 8, -1)], True),
        ([(1, 2, 1), (2, 8, 1)], False),
        ([(0, 2, 1), (0, 3, -1)], True),
        ([(0, 2, 1), (0, 3, 1)], False),
        ([(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 6, 1)], True),
        ([(0, 1, 1), (1, 2, 1), (0, 3, 1), (0, 6, 1)], False),
        ([(0, 1, 1), (0, 2, 1), (0, 3, 1)], False),
        ([(-1, 0, 1), (0, 2, 1), (0, 3, 1)], True),
    )
    for factors, expected in cases:
        phases = [(Fraction(a), Fraction(r), sign) for a, r, sign in factors]
        assert cycle_accepts(phases) == expected
    return len(cases)


def main():
    candidates = ((0, 1, 2), (3, 4, 5), (0, 2, 4), (1, 3, 5), (1, 2, 5), (0, 3, 4))
    fixtures = [(6, tuple(triple for on, triple in zip(mask, candidates, strict=True) if on))
                for mask in product((False, True), repeat=len(candidates))]
    fixtures += [(0, ()), (3, ((0, 1, 2),)), (3, ((0, 1, 2),) * 3),
                 (9, ((0, 1, 2), (3, 4, 5), (6, 7, 8))),
                 (9, ((0, 1, 2), (2, 3, 4), (5, 6, 7), (6, 7, 8)))]
    results = [verify_reduction(size, triples) for size, triples in fixtures]
    print(json.dumps({
        "cycle_instances": len(results),
        "exact_cover_yes": sum(yes for yes, _ in results),
        "exact_cover_no": sum(not yes for yes, _ in results),
        "three_zero_edges": sum(padding == 3 for _, padding in results),
        "four_zero_edges": sum(padding == 4 for _, padding in results),
        "rational_three_dimensional_witnesses_checked": len(results),
        "quadratic_product_cases": verify_quadratic_cases(),
    }, indent=2))


if __name__ == "__main__":
    main()
