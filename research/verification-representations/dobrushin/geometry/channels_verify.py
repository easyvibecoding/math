"""Replay exact inequalities for the type and near-endpoint certificates."""

from fractions import Fraction as Q


def verify_two_types():
    a, b = Q(3, 4), Q(3, 4000)
    x, y = Q(5), Q(103, 100)
    slack = (x - 1 - a * x * y**2, y - 1 - b * y * x**2)
    assert min(slack) > 0
    row_a = a * y**2 + 2 * a * x * y / 50
    row_b = b * x**2 + 2 * b * x * y * 50
    assert max(row_a, row_b) < Q(24, 25)
    assert 3 * Q(1, 5) < 1 and Q(1, 5) > Q(4, 27)
    assert a > Q(4, 27)
    print(f"Two-type slack: {slack}; weighted Jacobian rows: {row_a}, {row_b}")


def verify_endpoint():
    epsilon = Q(1, 100000)
    time_rate = Q(1, 100)
    m, kappa = Q(1, 100), Q(3, 40)
    assert 4 * kappa / (1 - kappa) + 14 * epsilon < Q(13, 40)
    column_kernel = 2 / (1 - time_rate - 2 * Q(13, 40))
    assert column_kernel == Q(100, 17)
    gap = kappa - m
    assert (1 / gap + gap) ** 2 < 240
    assert 14 + 8 * kappa / (1 - kappa) < 15
    alpha = (1 + Q(10, 7) * 240 * column_kernel * 15 * epsilon) / (1 - time_rate)
    assert alpha < Q(33, 25)
    peak = (1 - time_rate) / (1 - time_rate - 2 * (4 * m / (1 - m) + 14 * epsilon))
    assert peak < Q(11, 10)
    ratio = Q(27, 4) * Q(33, 25) * Q(1, 10)
    assert ratio == Q(891, 1000) and 9 * Q(11, 10) / (1 - ratio) < 91
    print(f"Craig near endpoint: alpha <= {alpha}, K <= {peak}, ratio <= {ratio}")


if __name__ == "__main__":
    verify_two_types()
    verify_endpoint()
