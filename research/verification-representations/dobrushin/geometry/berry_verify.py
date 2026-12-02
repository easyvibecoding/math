"""Replay the Berry prefactors and the sign of the finite spectator example."""

from fractions import Fraction as Q
from itertools import product


def prefactors(alpha, peak, rho, endpoint):
    branching = Q(27, 4) * alpha
    ratio = branching * endpoint
    assert ratio < 1
    curvature = 2 * peak / (rho**2 * (1 - ratio))
    response = curvature * branching / (1 - ratio)
    return ratio, curvature, response


def pair_spectrum(coupling):
    return sorted(
        (3 * a - 2 * b - 3 * c + coupling * a * b, (a, b, c))
        for a, b, c in product((0, 1), repeat=3)
    )


def example(coupling):
    spectrum = pair_spectrum(coupling)
    energy, occupation = spectrum[0]
    assert occupation == (0, 1, 1)
    assert spectrum[1][0] - energy >= 2

    excited_energy = dict((n, e) for e, n in spectrum)[(1, 1, 0)]
    excitation = excited_energy - energy
    assert excitation == 6 + coupling

    # The σx and σy matrix elements from the occupied mode c to a
    # carry the same real CAR sign. Their product is -i.
    jx_emission = 1
    jy_absorption_imaginary = -1
    return -2 * jx_emission * jy_absorption_imaginary / excitation**2


if __name__ == "__main__":
    ratio, curvature, _ = prefactors(8200, Q(5, 4), Q(1, 100), Q(3, 200000))
    assert ratio == Q(3321, 4000) and curvature == Q(100000000, 679)
    assert curvature < 147276
    print(f"identity fields: q={ratio}, curvature prefactor={curvature} < 147276")

    ratio, curvature, response = prefactors(16300, Q(5, 4), Q(1, 200), Q(1, 125000))
    assert ratio == Q(4401, 5000)
    assert curvature < 834725 and response < 767000000000
    print(f"admissible fields: q={ratio}, curvature prefactor={curvature} < 834725")
    print(f"admissible fields: coupling response prefactor={response} < 767000000000")

    free = example(Q(0))
    interacting = example(Q(1, 2))
    assert free == Q(1, 18) and interacting == Q(8, 169)
    assert free != interacting
    print(f"one cell, same open gap: Berry curvature {free} changes to {interacting}")
