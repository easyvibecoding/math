"""Check integer bounds and a complex two-mode Majorana normalization."""

from math import factorial


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def matmul(left, right):
    return [
        [sum(x * y for x, y in zip(row, column)) for column in zip(*right)]
        for row in left
    ]


def adjoint(matrix):
    return [[entry.conjugate() for entry in row] for row in zip(*matrix)]


def annihilator(mode):
    result = [[0] * 4 for _ in range(4)]
    bit = 1 << mode
    for occupation in range(4):
        if occupation & bit:
            sign = (-1) ** ((occupation & (bit - 1)).bit_count())
            result[occupation ^ bit][occupation] = sign
    return result


def check_majorana():
    # Gaussian integer entries stay below the binary64 exact-integer limit.
    # Compare four times each Hamiltonian to avoid denominators.
    H = [[2, 1 + 3j], [1 - 3j, -1]]
    gamma = [
        [
            [sign * c[row][col] + dual * c[col][row] for col in range(4)]
            for row in range(4)
        ]
        for sign, dual in [(1, 1), (-1j, 1j)]
        for c in map(annihilator, range(2))
    ]
    A = [[entry.real for entry in row] for row in H]
    B = [[entry.imag for entry in row] for row in H]
    h = [
        [1j * item for item in (B[row] + A[row])]
        for row in range(2)
    ] + [
        [1j * item for item in ([-value for value in A[row]] + B[row])]
        for row in range(2)
    ]
    require(h == adjoint(h), "Majorana Hermiticity")
    require(all(entry.real == 0 for row in h for entry in row), "pure imaginary")
    creation = [adjoint(annihilator(mode)) for mode in range(2)]
    number_terms = [
        [
            (H[i][j], matmul(creation[i], annihilator(j)))
            for j in range(2)
        ]
        for i in range(2)
    ]
    products = [
        [(h[i][j], matmul(gamma[i], gamma[j])) for j in range(4)]
        for i in range(4)
    ]
    trace = sum(H[i][i] for i in range(2))
    for row in range(4):
        for col in range(4):
            majorana = sum(c * pair[row][col] for group in products for c, pair in group)
            fock = sum(c * pair[row][col] for group in number_terms for c, pair in group)
            require(majorana == 4 * fock - 2 * trace * (row == col), "Fock normalization")


def sqrt_shell_bound(power, inverse_rate):
    return (
        2 ** (power + 1)
        * factorial(2 * power + 1)
        * (1 + inverse_rate) ** (2 * power + 2)
    )


def check_profile(modes, width, correction_exp, coupling_exp, source_exp, local_exp, cov_exp):
    n = 2 * modes
    velocity = 12 * 16 * modes
    inverse_a = 40 * width
    require(2 * velocity < width**2, "early/late split rate")
    require(400 <= 8 * inverse_a, "weight leaves half the distance exponent")
    row_sum = 2**4 * factorial(4) * 401**5
    require(row_sum < 2**54, "normalizer row-sum upper bound")
    normalizer = 200 * n * 2**54
    c0 = 2**80
    require(2 * normalizer < c0, "reference coefficient norm")
    require(4 * 61440000 * 2000000 < 30000000**2, "shell geometric mean")
    correction = 8 * n * normalizer * 30000000 * sqrt_shell_bound(12, 4 * inverse_a)
    require(correction < 2**correction_exp, "weighted correction")
    require(
        (2**correction_exp) * 32 * n * (1 + c0) < 2 ** (coupling_exp // 2),
        "Dobrushin smallness",
    )
    source = 4 * normalizer * 1000000 * sqrt_shell_bound(4, 4 * inverse_a)
    require(source < 2**source_exp, "defect annihilation error")
    require(4 * n * (1 + c0) * 2**source_exp < 2**local_exp, "local expectation")
    require(4 * n * (1 + c0)**2 < 2**cov_exp, "clean covariance")
    print(
        f"r={modes}: coupling <= 2^-{coupling_exp}, "
        f"rate 1/{8 * inverse_a}, LPPL 2^{local_exp}, covariance 2^{cov_exp}"
    )


if __name__ == "__main__":
    check_majorana()
    print("Complex two-mode Majorana and Fock normalization: passed")
    check_profile(324, 400, 623, 1460, 278, 380, 174)
    check_profile(4860, 1400, 683, 1580, 302, 400, 178)
