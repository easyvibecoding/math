"""Replay finite transgression constants and the gapped loop example."""

from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def verify_constants():
    g = Fraction(9, 40)
    m = rho = Fraction(1, 200)
    kappa = Fraction(1, 30)
    delta = 4 * (kappa + kappa**2 / (2 * (1 - kappa / 3)))
    margin = g - rho - delta
    weight_margin = g - rho - 8 * m / (1 - m)
    h = kappa - m
    assert margin > 0 and h > 0 and weight_margin > 0
    alpha_squared = 2430 * (1 / h + h) ** 4 * 27 * g / (8 * margin**3)
    alpha_ceil = 2_200_000
    assert alpha_squared < alpha_ceil**2
    assert (g - rho) / weight_margin < Fraction(5, 4)
    lam = Fraction(4, 10**9)
    assert 225 * lam == Fraction(9, 10**7)
    q = Fraction(27, 4) * 15 * alpha_ceil * lam
    assert q == Fraction(891, 1000)
    print(f"Mixed fine/coarse interaction: alpha<{alpha_ceil}, q={q}, rho={rho}")


def falling(slots, degree):
    if degree > slots:
        return 0
    return prod(range(slots - degree + 1, slots + 1))


def verify_multi_root_counts():
    for sizes in [(2, 2, 4), (1, 2, 4, 3)]:
        k = len(sizes)
        for p in range(4):
            count = 0
            length = p + k - 2
            for word in product(range(p + k), repeat=length):
                root_weight = prod(
                    falling(size, word.count(i) + 1) for i, size in enumerate(sizes)
                )
                interaction_weight = prod(
                    falling(3, word.count(i)) for i in range(k, k + p)
                )
                count += root_weight * interaction_weight
            expected = (
                factorial(length)
                * prod(sizes)
                * comb(3 * p + sum(size - 1 for size in sizes), length)
            )
            assert count == expected
            coefficient = Fraction(count, factorial(p))
            assert coefficient == Fraction(expected, factorial(p))
    print("Marked three-root and four-root Prüfer counts: exact checks passed")


def verify_loop():
    cases = [
        (Fraction(0), Fraction(2), Fraction(1), Fraction(1, 2)),
        (Fraction(3, 2), Fraction(5, 2), Fraction(1, 2), Fraction(1, 5)),
    ]
    for r, discriminant_root, expected_gap, expected_density in cases:
        assert discriminant_root**2 == r**2 + 4
        e_minus = (r - discriminant_root) / 2
        e_plus = (r + discriminant_root) / 2
        # The first four states have n_p=0, the remaining four have n_p=1.
        energies = sorted((0, -1, 1, 0, -2, -2 + e_minus, -2 + e_plus, -2 + r))
        assert energies[0] == -2 + e_minus
        assert energies[1] - energies[0] == expected_gap
        # (e_plus I - M)/(e_plus-e_minus) projects onto e_minus.
        density = (e_plus - r) / discriminant_root
        assert density == expected_density
        print(f"Loop at r={r}: gap={expected_gap}, phase/(2pi)={-density}")


if __name__ == "__main__":
    verify_constants()
    verify_multi_root_counts()
    verify_loop()
