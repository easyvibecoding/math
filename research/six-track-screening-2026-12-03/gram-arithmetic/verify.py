"""Exact cycle solver for a known Gaussian-prime catalog and finite replay."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path
from random import Random


UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))
ONE = UNITS[0]


def conjugate(z):
    return z[0], -z[1]


def mul(z, w):
    x, y = z
    u, v = w
    return x * u - y * v, x * v + y * u


def canonical_phase(correlation):
    a, d = correlation.numerator, correlation.denominator
    if abs(a) > d:
        raise ValueError("correlation outside [-1, 1]")
    square = d * d - a * a
    b = isqrt(square)
    if b * b != square:
        raise ValueError("rational sine magnitude required")
    return correlation, Fraction(b, d)


def first_generators(size):
    """Canonical finite catalog of (norm, real, imaginary) triples."""
    if size < 0:
        raise ValueError("generator count must be nonnegative")
    catalog = []
    p = 5
    while len(catalog) < size:
        if all(p % divisor for divisor in range(2, isqrt(p) + 1)):
            for a in range(1, isqrt(p) + 1):
                b = isqrt(p - a * a)
                if b * b == p - a * a and b > a:
                    catalog.append((p, a, b))
                    break
            else:
                raise AssertionError(f"cannot split norm {p}")
        p += 4
    return tuple(catalog)


def phase_power(z, exponent):
    if exponent < 0:
        z, exponent = conjugate(z), -exponent
    output = ONE
    while exponent:
        if exponent % 2:
            output = mul(output, z)
        exponent //= 2
        if exponent:
            z = mul(z, z)
    return output


def form_phase(catalog, exponents, torsion=0):
    output = UNITS[torsion % 4]
    for (p, a, b), exponent in zip(catalog, exponents, strict=True):
        generator = (Fraction(a * a - b * b, p), Fraction(2 * a * b, p))
        output = mul(output, phase_power(generator, exponent))
    return output


def gaussian_divides(real, imag, a, b, p):
    return (real * a + imag * b) % p == (imag * a - real * b) % p == 0


def decode(c, catalog):
    """Recover canonical exponents and torsion from the correlation alone."""
    z = canonical_phase(c)
    real, d = c.numerator, c.denominator
    imag = int(z[1] * d)
    remaining = d
    exponents = []
    for p, a, b in catalog:
        magnitude = 0
        while remaining % p == 0:
            remaining //= p
            magnitude += 1
        if not magnitude:
            exponents.append(0)
            continue
        positive = gaussian_divides(real, imag, a, b, p)
        negative = gaussian_divides(real, imag, a, -b, p)
        if positive == negative:
            raise ValueError("phase outside known Gaussian catalog")
        exponents.append(magnitude if positive else -magnitude)
    if remaining != 1:
        raise ValueError("phase has a denominator prime outside the catalog")
    residue = mul(z, conjugate(form_phase(catalog, exponents)))
    if residue not in UNITS:
        raise ValueError("phase outside known Gaussian catalog")
    return tuple(exponents), UNITS.index(residue)


def signed_sum_dp(encoded, dimension):
    """Return signs and frontier sizes under exact integer and mod-four addition."""
    identity = ((0,) * dimension, 0)
    parents = [{identity: None}]
    for exponents, torsion in encoded:
        next_level = {}
        for old in parents[-1]:
            vector, residue = old
            for sign in (-1, 1):
                state = (
                    tuple(a + sign * b for a, b in zip(vector, exponents, strict=True)),
                    (residue + sign * torsion) % 4,
                )
                next_level.setdefault(state, (old, sign))
        parents.append(next_level)
    sizes = tuple(map(len, parents))
    if identity not in parents[-1]:
        return None, sizes
    state, signs = identity, []
    for level in reversed(parents[1:]):
        state, sign = level[state]
        signs.append(sign)
    return tuple(reversed(signs)), sizes


def exact_closes(correlations, signs):
    """Direct arithmetic on the returned sign certificate, with no val decoding."""
    result = ONE
    for c, sign in zip(correlations, signs, strict=True):
        if sign not in (-1, 1):
            raise ValueError("sign must be ±1")
        z = canonical_phase(c)
        result = mul(result, z if sign == 1 else conjugate(z))
    return result == ONE


def solve_cycle(correlations, catalog):
    if len(correlations) < 3:
        raise ValueError("a simple cycle needs at least three edges")
    encoded = [decode(c, catalog) for c in correlations]
    signs, sizes = signed_sum_dp(encoded, len(catalog))
    if signs is not None and not exact_closes(correlations, signs):
        raise AssertionError("signed-vector answer does not close the rational cycle")
    return signs, sizes


def balance(vectors, target):
    balancing = tuple(sum(column) - 2 * total for column, total in
                      zip(zip(*vectors, strict=True), target, strict=True))
    return [*vectors, balancing]


def grouped_integer_totals(encoded, dimension):
    """Enumerate multiplicity choices in small fixtures, as a separate model check."""
    profiles = Counter(encoded)
    for choices in product(*(range(count + 1) for count in profiles.values())):
        signed_counts = [count - 2 * flipped for count, flipped in
                         zip(profiles.values(), choices, strict=True)]
        total = tuple(sum(count * e[j] for count, (e, _) in
                          zip(signed_counts, profiles, strict=True)) for j in range(dimension))
        torsion = sum(count * exponent for count, (_, exponent) in
                      zip(signed_counts, profiles, strict=True)) % 4
        if total == (0,) * dimension and torsion == 0:
            return True
    return False


def signed_oracle(correlations):
    """Independent exhaustive rational-product oracle for small cycles."""
    phases = [canonical_phase(c) for c in correlations]
    squared_gap = Fraction(2, prod(c.denominator for c in correlations))
    for signs in product((-1, 1), repeat=len(phases)):
        real, imag = 1, 0
        for (x, y), sign in zip(phases, signs, strict=True):
            real, imag = real * x - imag * sign * y, real * sign * y + imag * x
        if (real, imag) == ONE:
            return True
        assert 2 * (1 - real) >= squared_gap
    return False


def subset_oracle(vectors, target):
    return any(
        tuple(sum(flag * entry for flag, entry in zip(flags, col, strict=True))
              for col in zip(*vectors, strict=True)) == target
        for flags in product((0, 1), repeat=len(vectors))
    )


def gram_witness_with_return(main_phases):
    """Place the phase path in a plane and return along four zero-dot edges."""
    position = ONE
    points = [(1, 0, 0)]
    for phase in main_phases:
        position = mul(position, phase)
        points.append((*position, 0))
    return points + [(0, 0, 1), (1, 0, 0), (0, 0, 1)]


def verify_subset_reduction(catalog, vectors, target):
    encoded = balance(vectors, target)
    phases = [form_phase(catalog, e) for e in encoded]
    correlations = [Fraction(phase[0]) for phase in phases] + [Fraction(0)] * 4
    witness, _ = solve_cycle(correlations, catalog)
    expected = subset_oracle(vectors, target)
    assert (witness is not None) == expected
    points = gram_witness_with_return(phases)
    assert all(sum(x * x for x in point) == 1 for point in points)
    closed_path = zip(points, points[1:] + points[:1], correlations, strict=True)
    assert all(sum(a * b for a, b in zip(x, y, strict=True)) == c
               for x, y, c in closed_path)
    return expected


def verify():
    rng = Random(773)
    catalog = first_generators(2)
    round_trips = 0
    for e in product(range(-3, 4), repeat=2):
        for torsion in range(4):
            phase = form_phase(catalog, e, torsion)
            expected = (e, torsion)
            if phase[1] < 0:
                expected = tuple(-x for x in e), (-torsion) % 4
            assert decode(Fraction(phase[0]), catalog) == expected
            round_trips += 1

    cycles, cycle_yes, max_frontier = 100, 0, 0
    for _ in range(cycles):
        length = rng.randint(3, 7)
        terms = [
            (tuple(rng.randint(-2, 2) for _ in range(2)), rng.randrange(4))
            for _ in range(length)
        ]
        correlations = [Fraction(form_phase(catalog, e, t)[0]) for e, t in terms]
        witness, sizes = solve_cycle(correlations, catalog)
        expected = signed_oracle(correlations)
        assert (witness is not None) == expected
        assert grouped_integer_totals(terms, 2) == expected
        cycle_yes += expected
        max_frontier = max(max_frontier, max(sizes))

    subset_instances, subset_yes = 69, 0
    for _ in range(subset_instances):
        vectors = [tuple(rng.randrange(4) for _ in range(2))
                   for _ in range(rng.randint(2, 6))]
        if _ % 2:
            target = tuple(rng.randrange(8) for _ in range(2))
        else:
            mask = [rng.randrange(2) for _ in vectors]
            target = tuple(sum(flag * e for flag, e in zip(mask, column, strict=True))
                           for column in zip(*vectors, strict=True))
        subset_yes += verify_subset_reduction(catalog, vectors, target)

    regular_covers = [
        ((0, 1, 2), (0, 1, 3), (0, 1, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)),
        ((0, 1, 2), (0, 1, 3), (0, 4, 5), (1, 4, 5), (2, 3, 4), (2, 3, 5)),
    ]
    delta_one_outcomes = []
    for triples in regular_covers:
        vectors = [tuple(int(i in triple) for i in range(6)) for triple in triples]
        assert all(sum(col) == 3 for col in zip(*vectors, strict=True))
        target = (1,) * 6
        assert all(abs(x) <= 1 for e in balance(vectors, target) for x in e)
        delta_one_outcomes.append(verify_subset_reduction(first_generators(6), vectors, target))
    assert delta_one_outcomes == [True, False]

    # The torsion-free exponent vectors all vanish, but three signed i's cannot close.
    witness, _ = solve_cycle([Fraction(0)] * 3, ())
    assert witness is None

    rejected = 0
    for bad, supplied in [(Fraction(1, 2), catalog), (Fraction(5, 13), catalog[:1]),
                          (Fraction(2), catalog)]:
        try:
            decode(bad, supplied)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("malformed or unsupported correlation was accepted")

    high_exponent = 137
    correlation = form_phase(catalog[:1], (high_exponent,))[0]
    assert correlation.denominator == 5 ** high_exponent

    return {
        "catalog": catalog,
        "cycles_checked_against_two_oracles": cycles,
        "cycles_positive": cycle_yes,
        "delta_one_regular_exact_cover_outcomes": delta_one_outcomes,
        "exponent_137_denominator_bits": correlation.denominator.bit_length(),
        "max_cycle_dp_frontier": max_frontier,
        "nonclosing_products_pass_denominator_gap": True,
        "out_of_scope_or_invalid_rejected": rejected,
        "round_trips": round_trips,
        "seed": 773,
        "subset_sum_instances_checked": subset_instances,
        "subset_sum_positive": subset_yes,
        "subset_sum_rank_at_most_three_witnesses": subset_instances,
        "three_quarter_turns_close": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("correlations", nargs="*", help="ordered edge correlations, as rational strings")
    parser.add_argument("--generators", type=int, help="number of canonical catalog primes for a custom cycle")
    parser.add_argument("--check", type=Path, help="compare the bounded replay to a saved receipt")
    args = parser.parse_args()
    try:
        if args.correlations:
            if args.generators is None or args.check is not None:
                parser.error("custom mode requires --generators and no --check")
            signs, sizes = solve_cycle([Fraction(value) for value in args.correlations],
                                  first_generators(args.generators))
            result = {"positive": signs is not None, "signs": signs, "frontier_sizes": sizes}
        else:
            if args.generators is not None:
                parser.error("--generators requires edge correlations")
            result = verify()
        encoded = json.dumps(result, sort_keys=True, indent=2) + "\n"
        if args.check is not None and args.check.read_text() != encoded:
            raise ValueError("saved receipt differs from exact replay")
        print(encoded, end="")
    except (ArithmeticError, OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
