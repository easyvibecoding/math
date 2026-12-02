"""Check the scale constants and small exact examples in scales.md."""

from fractions import Fraction as Q
from itertools import combinations, product


def area_factor_check():
    g = Q(9, 40)
    kappa = g / 100
    m = kappa / 8
    rho = g / 4
    delta = 4 * kappa / (1 - kappa)
    assert g - rho - 2 * delta > 0
    gap_between_weights = kappa - m
    geometric_sum = ((2 + gap_between_weights) / gap_between_weights) ** 4
    alpha = 2 * 4860 * geometric_sum / (g - rho - 2 * delta)
    # Full centered colors and identical copied parent coefficients.
    dimensions = 30
    coefficient_norm = Q(4, dimensions**2) * 81 * dimensions + Q(2, dimensions)
    assert coefficient_norm < 11
    coupling = Q(1, 10**20)
    assert Q(27, 4) * alpha * 11 * coupling < Q(1, 4)
    assert 3 ** (8 - 4) == 81 and 3 ** (6 - 4) == 9
    print("g=0.225 full-color scalar certificate: lambda*=1e-20 gives q<1/4")


def matched_channel_check():
    coupling = Q(1, 4_000_000)
    quadratic_shift = 2 * coupling / 30
    gap = Q(2249, 10000)
    assert Q(9, 40) - quadratic_shift > gap

    kappa = Q(1, 50)
    spatial_rate = time_rate = Q(1, 200)
    delta = 4 * kappa / (1 - kappa)
    assert kappa > spatial_rate
    assert gap - time_rate - 2 * delta > 0

    quartic_ratio = Q(27, 4) * 11600 * (4 * coupling) * 9
    assert quartic_ratio == Q(7047, 10000)
    combined = quartic_ratio + Q(1, 8)
    assert combined == Q(8297, 10000) < 1
    print(f"Matched chiral channels: lambda*={coupling}, q4={quartic_ratio}, q4+q2 <= {combined}")


def multiply(left, right):
    return [
        [sum(a * b for a, b in zip(row, column)) for column in zip(*right)]
        for row in left
    ]


def conjugate(matrix):
    return [[value.conjugate() for value in row] for row in matrix]


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def diagonal(values):
    return [[value if i == j else 0 for j in range(len(values))] for i, value in enumerate(values)]


def wedge_two(generator):
    pairs = list(combinations(range(5), 2))
    positions = {pair: i for i, pair in enumerate(pairs)}
    result = [[0] * len(pairs) for _ in pairs]
    for col, (i, j) in enumerate(pairs):
        for k in range(5):
            if k != j:
                key = tuple(sorted((k, j)))
                result[positions[key]][col] += generator[k][i] * (1 if k < j else -1)
            if i != k:
                key = tuple(sorted((i, k)))
                result[positions[key]][col] += generator[k][j] * (1 if i < k else -1)
    return result


def R_trace(generators):
    # The representation is wedge^2 fundamental plus the conjugate fundamental.
    wedge = diagonal([1] * 10)
    dual = diagonal([1] * 5)
    for generator in generators:
        wedge = multiply(wedge, wedge_two(generator))
        dual = multiply(dual, conjugate(generator))
    return trace(wedge) + trace(dual)


def mixed_generator(i, j, imaginary=False):
    matrix = diagonal([0] * 5)
    matrix[i][j] = 1j if imaginary else 1
    matrix[j][i] = 1j if imaginary else -1
    return matrix


def color_check():
    # Gaussian integers below the exact integer limit of binary64.
    diagonal_generator = diagonal([1j, 1j, 1j, 1j, -4j])
    basis_sample = [
        diagonal_generator,
        mixed_generator(0, 1),
        mixed_generator(1, 2, imaginary=True),
    ]
    for length in range(5):
        for word in product(basis_sample, repeat=length):
            assert R_trace(word) == R_trace(tuple(map(conjugate, word)))
    fifth = [diagonal_generator] * 5
    assert R_trace(fifth) - R_trace(list(map(conjugate, fifth))) == 480j
    print("Sample ordered color traces agree through degree four; degree five difference=480i")


def flat_berry_check():
    # Twice the projector and derivatives at f=pi/2 and theta=0, f'=1.
    projector = [[1, 1], [1, 1]]
    ds = diagonal([-1, 1])
    dtheta = [[0, -1j], [1j, 0]]
    left, right = multiply(ds, dtheta), multiply(dtheta, ds)
    commutator = [[a - b for a, b in zip(row1, row2)] for row1, row2 in zip(left, right)]
    assert 1j * trace(multiply(projector, commutator)) == -4
    print("Pauli curvature sign agrees with comparison integral -1")


if __name__ == "__main__":
    area_factor_check()
    matched_channel_check()
    color_check()
    flat_berry_check()
