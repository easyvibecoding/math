"""Exact arithmetic for the gauge-invariant color-density profiles."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


GAP = Fraction(9, 40)
TIME_RATE = Fraction(1, 200)
COLOR_DIMENSION = 15


def verify_profile(
    distance_rate,
    integration_tilt,
    coupling,
    alpha_bound,
    peak_bound,
    covariance_bound,
    *,
    gap=GAP,
    channel_dimension=COLOR_DIMENSION,
    response_bound=None,
):
    """Check the spatial, imaginary-time, and rooted-tree margins."""
    kappa = integration_tilt
    delta = 4 * (kappa + kappa**2 / (2 * (1 - kappa / 3)))
    time_margin = gap - TIME_RATE - delta
    space_margin = kappa - distance_rate
    assert time_margin > 0 and space_margin > 0
    alpha_squared = (
        27
        * gap
        / (4 * channel_dimension * time_margin**3)
        * (1 / space_margin + space_margin) ** 4
    )
    assert alpha_squared < alpha_bound**2

    fixed_endpoint_margin = (
        gap - TIME_RATE - 8 * distance_rate / (1 - distance_rate)
    )
    assert fixed_endpoint_margin > 0
    assert (gap - TIME_RATE) / fixed_endpoint_margin < peak_bound

    ratio = Fraction(27, 4) * alpha_bound * coupling
    assert ratio < 1
    assert 9 * peak_bound / (1 - ratio) < covariance_bound
    if response_bound is not None:
        density_response = (
            (2 / TIME_RATE) * 3 * Fraction(27, 2) * peak_bound / (1 - ratio)
        )
        assert density_response < response_bound
    print(
        f"m={distance_rate}, rho={TIME_RATE}, effective lambda={coupling}, "
        f"effective alpha<{alpha_bound}, K<{peak_bound}, q={ratio}, "
        f"density prefactor<{covariance_bound}"
    )


def verify_symmetries():
    """Check the spin lift and a complex-Hermitian CAR fixture."""
    fixtures = run_path(str(Path(__file__).resolve().parents[1] / "verify_constants.py"))
    matmul = fixtures["matmul"]
    adjoint = fixtures["adjoint"]
    annihilator = fixtures["annihilator"]

    def kron(left, right):
        return [[a * b for a in row_left for b in row_right]
                for row_left in left for row_right in right]

    def conjugate(matrix):
        return [[entry.conjugate() for entry in row] for row in matrix]

    def negative(matrix):
        return [[-entry for entry in row] for row in matrix]

    def add(left, right):
        return [[a + b for a, b in zip(row_left, row_right)]
                for row_left, row_right in zip(left, right)]

    identity = [[1, 0], [0, 1]]
    pauli_1 = [[0, 1], [1, 0]]
    pauli_2 = [[0, -1j], [1j, 0]]
    pauli_3 = [[1, 0], [0, -1]]
    gamma = [kron(pauli_1, pauli) for pauli in (pauli_1, pauli_2, pauli_3)]
    gamma.append(kron(pauli_2, identity))
    gamma_5 = matmul(matmul(gamma[0], gamma[1]), matmul(gamma[2], gamma[3]))
    spin_intertwiner = matmul(gamma[1], gamma[3])
    identity_4 = kron(identity, identity)
    assert matmul(spin_intertwiner, conjugate(spin_intertwiner)) == negative(identity_4)
    for gamma_j in [*gamma, gamma_5]:
        assert matmul(matmul(spin_intertwiner, conjugate(gamma_j)),
                      adjoint(spin_intertwiner)) == gamma_j
    for gamma_j in gamma:
        reflection = matmul(gamma_5, gamma_j)
        assert matmul(matmul(reflection, gamma_5), adjoint(reflection)) == negative(gamma_5)

    annihilation = [annihilator(mode) for mode in range(2)]
    creation = [adjoint(matrix) for matrix in annihilation]
    parity = [[(-1) ** row.bit_count() if row == col else 0 for col in range(4)]
              for row in range(4)]
    majoranas = [add(c, c_star) for c, c_star in zip(annihilation, creation)]
    unitary = matmul(parity, matmul(*majoranas))
    for c, c_star in zip(annihilation, creation):
        assert matmul(matmul(unitary, conjugate(c)), adjoint(unitary)) == c_star
    one_body = [[2, 1 + 3j], [1 - 3j, -1]]
    number_terms = [(one_body[i][j], matmul(creation[i], annihilation[j]))
                    for i in range(2) for j in range(2)]
    fock = [[sum(a * term[row][col] for a, term in number_terms) for col in range(4)]
            for row in range(4)]
    # This fixture has trace 1; all small Gaussian-integer computations are exact.
    assert matmul(matmul(unitary, conjugate(fock)), adjoint(unitary)) == add(
        identity_4, negative(fock),
    )
    print("Clifford chiral and two-mode antiunitary particle-hole fixtures passed")


if __name__ == "__main__":
    verify_profile(
        Fraction(1, 400), Fraction(4, 125), Fraction(1, 100000), 13600,
        Fraction(9, 8), 124,
    )
    verify_profile(
        Fraction(1, 200), Fraction(1, 30), Fraction(1, 125000), 16300,
        Fraction(5, 4), 94, response_bound=170000,
    )
    verify_profile(
        Fraction(1, 100), Fraction(7, 200), Fraction(1, 200000), 23700,
        Fraction(8, 5), 72,
    )
    centered_coupling = Fraction(1, 400000)
    centered_dimension = 30
    centered_gap = Fraction(2249, 10000)
    assert GAP - 2 * centered_coupling / centered_dimension > centered_gap
    verify_profile(
        Fraction(1, 200), Fraction(1, 30), 4 * centered_coupling, 11600,
        Fraction(5, 4), 52, gap=centered_gap, channel_dimension=centered_dimension,
    )
    verify_symmetries()
