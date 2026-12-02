#!/usr/bin/env python3
"""Verify a fixed upper witness for Craig's free interpolation gap.

Source: https://arxiv.org/html/2610.09093v1#A2, equations (176)–(185).
All arithmetic deciding inertia takes place in the real field Q(sqrt(3)).
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
from math import prod


@dataclass(frozen=True)
class Quadratic:
    """An element rational + radical * sqrt(3), using the positive square root."""

    rational: Fraction = Fraction(0)
    radical: Fraction = Fraction(0)

    def __add__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(Fraction(other))
        return Quadratic(self.rational + other.rational, self.radical + other.radical)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.rational, -self.radical)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(Fraction(other))
        return Quadratic(
            self.rational * other.rational + 3 * self.radical * other.radical,
            self.rational * other.radical + self.radical * other.rational,
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(Fraction(other))
        denominator = other.rational**2 - 3 * other.radical**2
        if denominator == 0:
            raise ZeroDivisionError("zero divisor in Q(sqrt(3))")
        return self * Quadratic(other.rational / denominator, -other.radical / denominator)

    def sign(self):
        rational, radical = self.rational, self.radical
        if rational == 0:
            return sign(radical)
        if radical == 0 or sign(rational) == sign(radical):
            return sign(rational)
        return sign(rational) * sign(rational**2 - 3 * radical**2)


def sign(value):
    return (value > 0) - (value < 0)


def square(value):
    return value * value


def squared_norm(vector):
    return sum(square(component) for component in vector)


def multiply_phases(left, right):
    real, imaginary = left
    other_real, other_imaginary = right
    return (
        real * other_real - imaginary * other_imaginary,
        real * other_imaginary + imaginary * other_real,
    )


def fine_momentum_blocks(s):
    """Return the squared inclusion amplitudes and Clifford vectors of L_s."""
    half = Fraction(1, 2)
    imaginary_half = Quadratic(radical=half)
    rotations = ((1, 0), (-half, imaginary_half), (-half, -imaginary_half))
    first_phase = (half, imaginary_half)
    shared_phase = (Fraction(323, 325), Fraction(36, 325))
    first_branches = [multiply_phases(first_phase, rotation) for rotation in rotations]
    shared_branches = [multiply_phases(shared_phase, rotation) for rotation in rotations]
    blocks = []
    for components in product(first_branches, shared_branches, shared_branches, shared_branches):
        cosines, sines = zip(*components)
        weight = prod(square((1 + 2 * cosine) / 3) for cosine in cosines)
        mass = 3 - sum(cosines)
        vector = tuple((1 - s) * sine for sine in sines) + ((1 - s) * mass + s,)
        blocks.append((weight, vector))
    assert sum(weight for weight, _ in blocks) == Quadratic(Fraction(1))
    return blocks


def correction_vector():
    phase = (Fraction(323, 325), Fraction(36, 325))
    cosine, sine = multiply_phases(multiply_phases(phase, phase), phase)
    return (0, sine, sine, sine, 3 - 3 * cosine)


def clifford_inertia(scalar: Quadratic, norm_squared: Quadratic):
    """Inertia (negative, zero, positive) of a I + v·Γ on four spins."""
    determinant_factor = square(scalar) - norm_squared
    determinant_sign = determinant_factor.sign()
    scalar_sign = scalar.sign()
    if determinant_sign < 0:
        return (2, 0, 2)
    if determinant_sign > 0:
        if scalar_sign == 0:
            raise ArithmeticError("a² exceeds a nonnegative squared norm but a is zero")
        return (4, 0, 0) if scalar_sign < 0 else (0, 0, 4)
    if scalar_sign < 0:
        return (2, 2, 0)
    return (0, 2, 2) if scalar_sign > 0 else (0, 4, 0)


def shifted_inertia(s, threshold, blocks, correction):
    """Compute the 324-spin inertia by congruences of a bordered matrix."""
    diagonal_negative = 0
    resolvent_scalar = Quadratic()
    resolvent_vector = [Quadratic() for _ in correction]
    denominator_signs = {"negative": 0, "positive": 0}
    for weight, vector in blocks:
        denominator = squared_norm(vector) - threshold**2
        sign_denominator = denominator.sign()
        if sign_denominator == 0:
            raise ArithmeticError("the fixed witness encounters a diagonal pole")
        if sign_denominator > 0:
            denominator_signs["positive"] += 1
            diagonal_negative += 2
        else:
            denominator_signs["negative"] += 1
            diagonal_negative += 4
        factor = weight / denominator
        resolvent_scalar += factor * threshold
        for index, component in enumerate(vector):
            resolvent_vector[index] += factor * component
    correction_norm = squared_norm(correction)
    assert correction_norm > 0
    border_scalar = -resolvent_scalar
    border_vector = [
        -component / (s * correction_norm) - resolvent_component
        for component, resolvent_component in zip(correction, resolvent_vector)
    ]
    border_squared_norm = squared_norm(border_vector)
    border_negative, border_zero, _ = clifford_inertia(border_scalar, border_squared_norm)
    negative = diagonal_negative + border_negative - 2
    return {
        "threshold": str(threshold),
        "diagonal_denominator_sign_counts": denominator_signs,
        "diagonal_negative": diagonal_negative,
        "border_scalar_sign": border_scalar.sign(),
        "border_determinant_factor_sign": (square(border_scalar) - border_squared_norm).sign(),
        "border_negative": border_negative,
        "shifted_inertia": [negative, border_zero, 324 - negative - border_zero],
    }


def main():
    s = Fraction(31, 64)
    blocks = fine_momentum_blocks(s)
    correction = correction_vector()
    lower = shifted_inertia(s, Fraction("0.45270"), blocks, correction)
    upper = shifted_inertia(s, Fraction("0.45272"), blocks, correction)
    assert lower["shifted_inertia"] == [162, 0, 162]
    assert upper["shifted_inertia"] == [164, 0, 160]
    print(json.dumps({
        "source": "https://arxiv.org/html/2610.09093v1#A2",
        "field": "Q(sqrt(3))",
        "t": "2 arctan(1/18)",
        "coarse_momentum": ["pi", "3t", "3t", "3t"],
        "s": str(s),
        "inertia_order": ["negative", "zero", "positive"],
        "endpoint_checks": [lower, upper],
        "open_eigenvalue_interval": ["0.45270", "0.45272"],
        "eigenvalue_count_in_interval": upper["shifted_inertia"][0] - lower["shifted_inertia"][0],
    }, indent=2))


if __name__ == "__main__":
    main()
