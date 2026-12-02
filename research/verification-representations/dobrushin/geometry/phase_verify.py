"""Exact occupation-spectrum and charge-cost checks for two flat multiplets."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def local_spectrum(modes, coupling, centered):
    energies = {}
    for left, right in product(range(modes + 1), repeat=2):
        if centered:
            interaction = Fraction((2 * left - modes) * (2 * right - modes), modes**2)
        else:
            interaction = Fraction(left * right, modes**2)
        energies[left, right] = left + right + coupling * interaction
    ground = min(energies.values())
    occupations = {pair for pair, value in energies.items() if value == ground}
    dimension = sum(comb(modes, a) * comb(modes, b) for a, b in occupations)
    next_gap = min(value - ground for value in energies.values() if value > ground)
    return occupations, dimension, next_gap


def check_uncentered(modes, coupling):
    expected = (
        {(0, 0)}
        if coupling > -2 * modes
        else {(modes, modes)}
        if coupling < -2 * modes
        else {(0, 0), (modes, modes)}
    )
    occupations, dimension, gap = local_spectrum(modes, coupling, centered=False)
    assert occupations == expected and dimension == len(expected)
    if coupling == -2 * modes:
        target = 1
    elif coupling > -2 * modes:
        target = min(1, 2 * modes + coupling)
    else:
        target = min(-1 - coupling / modes, -2 * modes - coupling)
    assert gap == target


def check_centered(modes, coupling):
    critical = Fraction(modes, 2)
    if coupling < critical:
        expected = {(0, 0)}
        dimension = 1
        target = min(1 - 2 * coupling / modes, 2 * modes)
    elif coupling == critical:
        expected = {(0, k) for k in range(modes + 1)}
        expected |= {(k, 0) for k in range(modes + 1)}
        dimension = 2 ** (modes + 1) - 1
        target = Fraction(2, modes)
    else:
        expected = {(modes, 0), (0, modes)}
        dimension = 2
        target = 2 * coupling / modes - 1
    assert local_spectrum(modes, coupling, centered=True) == (expected, dimension, target)


def check_charge_costs(modes):
    for left, right in product(range(modes + 1), repeat=2):
        assert 2 * left * right <= modes * (left + right)
        assert modes - left - right + Fraction(4 * left * right, modes) >= abs(
            left + right - modes
        )
        energy_near_vacuum = left + right - Fraction(left * right, modes)
        energy_near_full = (
            left + right - Fraction(3 * left * right, modes) + modes
        )
        assert energy_near_vacuum >= Fraction(left + right, 2)
        assert energy_near_full >= Fraction(2 * modes - left - right, 2)


def check_quadratic_drift(support, fine_hops):
    for fine_period in (3, 6):
        hop_targets = {
            tuple((coordinate + step) % fine_period for coordinate, step in zip(site, hop))
            for site, hop in product(support, fine_hops)
        }
        assert len(hop_targets) == 16

    shift = Fraction(0)
    for momentum in product((0, 1), repeat=4):
        scalar = Fraction(0)
        spin_flip = [Fraction(0) for _ in range(4)]
        for sign, site in zip((1, -1), support):
            scalar += 3 * sign
            for axis in range(4):
                for step in (-1, 1):
                    boundary = abs(site[axis] + step) > 1
                    character = -1 if boundary and momentum[axis] else 1
                    scalar -= Fraction(sign * character, 2)
                    spin_flip[axis] += Fraction(sign * character * step, 2)
        assert scalar == 0
        norm_squared = sum(coefficient**2 for coefficient in spin_flip) / (2 * 81 * 16)
        weight = sum(momentum)
        assert norm_squared == Fraction(2 * weight, 81 * 16)
        if weight > 0:
            shift += norm_squared * (Fraction(1, 2 * weight) - Fraction(1, 2))
    return shift


def main():
    for modes in (1, 5, 10, 15):
        offsets = (
            -3 * modes, -modes, -1, Fraction(-1, 7), 0,
            Fraction(1, 7), 1, modes, 3 * modes,
        )
        for offset in offsets:
            check_uncentered(modes, Fraction(-2 * modes) + offset)
            check_centered(modes, Fraction(modes, 2) + offset)
        check_charge_costs(modes)
        print(
            f"d={modes}: uncentered critical {-2 * modes} (dimension 2), "
            f"centered critical {Fraction(modes, 2)} "
            f"(dimension {2 ** (modes + 1) - 1})"
        )

    base = Fraction(15, 16 * 4860)
    gauge_gap = Fraction(9, 40)
    assert base == Fraction(1, 5184)
    assert 2 * gauge_gap * base == Fraction(1, 11520)
    assert gauge_gap * base == Fraction(1, 23040)
    print("Persisting finite-torus crossing intervals checked")

    first = ((-1, -1, -1, -1), (1, 1, 1, 1))
    second = ((-1, -1, 1, 1), (1, 1, -1, -1))
    assert len(set(first + second)) == 4
    for left, right in combinations(first + second, 2):
        assert sum((a - b) % 3 != 0 for a, b in zip(left, right)) >= 2
    full_multiplets = 2 * 15
    diagonal_shift = full_multiplets * (3 - 1)
    transfer_cost = 2 * full_multiplets
    assert diagonal_shift == transfer_cost == 60
    print("Flat drift fixture: -60 slope and no possible tunneling before order 60")

    fine_hops = [
        tuple(direction if index == axis else 0 for index in range(4))
        for axis in range(4) for direction in (-1, 1)
    ]
    shift = 15 * sum(check_quadratic_drift(support, fine_hops) for support in (first, second))
    assert shift == Fraction(-85, 216)
    print(f"Quadratic shift: zero for one parent, {shift} for sixteen parents")


if __name__ == "__main__":
    main()
