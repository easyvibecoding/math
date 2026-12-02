"""Enclose sin(j*pi/288) by pairs of exact multiples of 2**-52."""

from fractions import Fraction
from functools import cache


def alternating_bounds(prefix, next_term):
    return tuple(sorted((prefix, prefix + next_term)))


def atan_bounds(x, terms):
    prefix = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(terms))
    return alternating_bounds(prefix, (-1)**terms * x**(2*terms + 1) / (2*terms + 1))


def sin_bounds(x, terms):
    term = prefix = x
    for j in range(1, terms):
        term *= -x*x / ((2*j)*(2*j + 1))
        prefix += term
    next_term = term * -x*x / ((2*terms)*(2*terms + 1))
    return alternating_bounds(prefix, next_term)


p_lo, p_hi = atan_bounds(Fraction(1, 5), 30)
q_lo, q_hi = atan_bounds(Fraction(1, 239), 11)
pi_lo, pi_hi = 16*p_lo - 4*q_hi, 16*p_hi - 4*q_lo
assert 3 < pi_lo < pi_hi < Fraction(22, 7)


@cache
def quadrant_sine(j):
    if j in (0, 144):
        return (j // 144,) * 2
    arg_lo, arg_hi = j*pi_lo/288, j*pi_hi/288
    assert 0 < arg_lo < arg_hi < pi_lo/2
    return sin_bounds(arg_lo, 18)[0], sin_bounds(arg_hi, 18)[1]


def sine_bounds(j):
    j %= 576
    sign = -1 if j > 288 else 1
    if j > 288:
        j = 576 - j
    if j > 144:
        j = 288 - j
    lo, hi = quadrant_sine(j)
    return (lo, hi) if sign > 0 else (-hi, -lo)


def dyadic_bounds(j):
    lo, hi = sine_bounds(j)
    scale = 1 << 52
    return (lo*scale) // 1, -((-hi*scale) // 1)


if __name__ == "__main__":
    for j in range(576):
        print(*dyadic_bounds(j))
