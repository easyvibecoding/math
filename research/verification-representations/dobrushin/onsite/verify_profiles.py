"""Replay the spatial/thermal constant ledger and small Prüfer counts."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def falling(slots, used):
    if used > slots:
        return 0
    return prod(range(slots - used + 1, slots + 1))


def verify_tree_counts():
    # A Prüfer word uses label v exactly degree(v)-1 times.
    for p in range(5):
        for first, second in [(2, 2), (2, 4), (3, 5)]:
            total = 0
            for word in product(range(p + 2), repeat=p):
                root = falling(first, word.count(0) + 1)
                other_root = falling(second, word.count(1) + 1)
                active = prod(falling(3, word.count(v)) for v in range(2, p + 2))
                total += root * other_root * active
            expected = first * second * comb(3 * p + first + second - 2, p)
            assert Q(total, factorial(p)) == expected
    for p in range(1, 6):
        degree = 4
        total = 0
        for word in product(range(p + 1), repeat=p - 1):
            root = falling(degree, word.count(0) + 1)
            active = prod(falling(3, word.count(v)) for v in range(1, p + 1))
            total += root * active
        assert Q(total, factorial(p)) == Q(degree, p) * comb(3 * p + degree - 1, p - 1)


def verify_profile(m, kappa, alpha, peak, coupling, density_constant):
    g = Q(563, 1250)
    rho = Q(1, 100)
    delta = 4 * (kappa + kappa**2 / (2 * (1 - kappa / 3)))
    margin = g - rho - delta
    h = kappa - m
    assert margin > 0 and h > 0
    integrated_square_bound = (27 * g / (4 * margin**3)) * (1 / h + h) ** 4
    assert integrated_square_bound < alpha**2
    peak_margin = g - rho - 8 * m / (1 - m)
    assert peak_margin > 0 and (g - rho) / peak_margin < peak
    ratio = Q(27, 4) * alpha * coupling
    assert ratio < 1 and 9 * peak / (1 - ratio) < density_constant
    if m == Q(1, 100):
        density_response = (2 / rho) * 3 * Q(27, 2) * peak / (1 - ratio)
        assert density_response < 60000
    print(
        f"m={m}, coupling={coupling}, alpha<{alpha}, K<{peak}, "
        f"q={ratio}, density prefactor<{density_constant}"
    )


if __name__ == "__main__":
    verify_tree_counts()
    print("One- and two-root Prüfer counts: exact small-order checks passed")
    verify_profile(Q(1, 200), Q(3, 50), 6900, Q(9, 8), Q(1, 50000), 148)
    verify_profile(Q(1, 100), Q(13, 200), 8200, Q(5, 4), Q(3, 200000), 67)
    verify_profile(Q(1, 50), Q(3, 50), 13000, Q(8, 5), Q(1, 100000), 118)
