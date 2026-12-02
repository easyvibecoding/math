#!/usr/bin/env python3
"""Exact scalar and mixed-tree checks for the conditional Craig scale bounds."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


BASE_GAP = Q(9, 40)
GAP = Q(2249, 10000)
CHIRAL_DIMENSION = 30
PARENT_ORBITALS = 4860


def hopping_error(tilt):
    """An upper bound for 4(exp(tilt)-1) in the range used below."""
    assert 0 < tilt < 1
    return 4 * (tilt + tilt**2 / (2 * (1 - tilt / 3)))


def quartic_bound_squared(spatial, thermal, tilt):
    margin = GAP - thermal - hopping_error(tilt)
    rate = tilt - spatial
    assert margin > 0 and rate > 0
    return 27 * GAP * (1 / rate + rate)**4 / (4 * CHIRAL_DIMENSION * margin**3)


def quadratic_bound(spatial, thermal, tilt):
    margin = GAP - thermal - 2 * hopping_error(tilt)
    rate = tilt - spatial
    assert margin > 0 and rate > 0
    return (2 * PARENT_ORBITALS / margin) * ((2 + rate) / rate)**4


def check_row(rate, coupling, tilt4, alpha4, tilt2, alpha2, reserve):
    assert BASE_GAP - 2 * coupling / CHIRAL_DIMENSION > GAP
    assert quartic_bound_squared(rate, rate, tilt4) < alpha4**2
    assert quadratic_bound(rate, rate, tilt2) < alpha2
    quartic_ratio = Q(27, 4) * alpha4 * 4 * 9 * coupling
    coefficient_budget = reserve / (3 * alpha2)
    assert 3 * alpha2 * coefficient_budget == reserve
    assert quartic_ratio + reserve < 1
    print(f"rate={rate} coupling={coupling} q4={quartic_ratio} "
          f"q2<={reserve} total<={quartic_ratio + reserve} w2<={coefficient_budget}")


def falling(available, used):
    if used > available:
        return 0
    return prod(range(available - used + 1, available + 1))


def check_mixed_pruefer():
    """Compare ordered tree assignments with the exact coefficient formula."""
    cases = 0
    for p in range(5):
        for internal in product((1, 3), repeat=p):
            for k_a, k_b in ((2, 2), (3, 5)):
                total = 0
                for word in product(range(p + 2), repeat=p):
                    slots_a = falling(k_a, 1 + word.count(0))
                    slots_b = falling(k_b, 1 + word.count(1))
                    slots_internal = prod(falling(size, word.count(i + 2))
                                          for i, size in enumerate(internal))
                    total += slots_a * slots_b * slots_internal
                exponent = k_a + k_b - 2 + sum(internal)
                assert total == k_a * k_b * factorial(p) * comb(exponent, p)
                cases += 1
    assert cases == 62
    print(f"{cases} exact mixed-degree Prüfer counts agree with the coefficient formula.")


def check_normalized_tail(power, log_power, start):
    first = Q((2 * start + 1)**log_power, 3**(power * start))
    ratio = Q(2 * start + 3, 2 * start + 1)**log_power / 3**power
    assert ratio < Q(1, 4)
    assert first / (1 - ratio) <= Q(4, 3) * first
    print(f"normalized tail p={power}, l={log_power}, n>={start}: "
          f"ratio<1/4 and sum<={Q(4, 3) * first}")


def main():
    check_row(Q(1, 200), Q(71, 200_000_000), Q(41, 1250), 11455,
              Q(227, 10000), 45_400_000_000_000, Q(1, 100))
    check_row(Q(1, 1000), Q(1, 2_000_000), Q(317, 10000), 8158,
              Q(111, 5000), 18_200_000_000_000, Q(1, 200))
    check_mixed_pruefer()
    for power, log_power in ((4, 8), (2, 7)):
        check_normalized_tail(power, log_power, start=12)


if __name__ == "__main__":
    main()
