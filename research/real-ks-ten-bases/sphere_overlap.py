"""Exact rational bounds for a ten-basis spherical overlap refinement."""

import json
from fractions import Fraction as F
from math import comb, factorial, isqrt


PI_LOW = F(3141592653589793, 10**15)
PI_HIGH = F(3141592653589794, 10**15)
SCALE = 10**14


def check_pi_bounds():
    # The 16-term alternating arctangent series is a lower bound. Use the
    # next term as the width, then apply Machin's identity for pi.
    def arctan_bounds(inverse):
        lower = sum(F((-1)**j, (2*j+1) * inverse**(2*j+1)) for j in range(16))
        return lower, lower + F(1, 33 * inverse**33)

    a, a_up = arctan_bounds(5)
    b, b_up = arctan_bounds(239)
    assert PI_LOW < 16*a - 4*b_up
    assert 16*a_up - 4*b < PI_HIGH


def root_floor(x):
    assert x >= 0
    return F(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def root_ceil(x):
    lower = root_floor(x)
    return lower if lower * lower == x else lower + F(1, SCALE)


def integral_one_minus_square(power):
    return sum(F((-1)**j * comb(power, j), 2*j+1) for j in range(power+1))


def pair_upper(t):
    delta = 1-2*t
    assert 0 < delta < F(1, 3)
    # Set z=sqrt(delta)*v and w=delta*(1-v*v)/(1-delta*v*v).
    # arcsin(w) <= w+w**3/6+w**5/(1-delta*delta).
    # The linear term uses the finite geometric expansion with exact remainder bound.
    def integral_power_times_one_minus_square(k):
        return F(1, 2*k+1)-F(1, 2*k+3)

    linear = delta * (
        sum(delta**k * integral_power_times_one_minus_square(k) for k in range(5))
        + delta**5 * integral_power_times_one_minus_square(5) / (1-delta)
    )
    cube = delta**3 * integral_one_minus_square(3) / (6*(1-delta)**3)
    rest = delta**5 * integral_one_minus_square(5) / ((1-delta)**5*(1-delta**2))
    return 2 * root_ceil(delta) * (linear+cube+rest) / PI_LOW


def shared_axis_lower(t, steps=8192):
    # At height z along the common axis, at most eight arcs, each of length
    # 2*acos(sqrt(t/(1-z*z))), can fail the simultaneous miss condition.
    # Integrate an exact lower staircase using its horizontal layers.
    top = root_floor(t)
    width = F(0)
    for i in range(1, steps+1):
        height = F(i, steps)
        angle = PI_LOW * (1-height) / 8
        assert 0 <= angle < 1
        # An even alternating Taylor cutoff bounds cos from above here.
        cos_up = sum((-1)**j * angle**(2*j) / factorial(2*j) for j in range(5))
        assert cos_up > 0
        start = root_ceil(max(0, 1-t/cos_up**2))
        width += max(0, top-start)
    return width / steps


def cross_axis_lower(t, strips=128, split=24):
    # Let x and y be squared coordinates along the perpendicular anchor rays.
    # In the patch x <= y, the sufficient condition is
    # x >= 1-2*t-2*y+2*sqrt(2*t*y), with x,y <= t.
    # Mirror it to x >= y and use the two antipodal choices of signs.
    bottom = F(11, 25)
    assert bottom < t < F(1, 2) and bottom > t/2
    step = (t-bottom)/strips
    # Round each lower contribution down to a common fixed denominator.
    total = 0
    for i in range(strips):
        y = bottom+i*step
        left = 1-2*t-2*y+2*root_ceil(2*t*y)
        if left >= y:
            continue
        assert left >= F(2, 5)
        dx = (y-left)/split
        for j in range(split):
            x = left+j*dx
            # xy(1-x-y) decreases in both coordinates on x,y >= 2/5.
            # Area density in these squares is 1/(4*sqrt(xy(1-x-y))).
            upper_denom = 4 * PI_HIGH * root_ceil(x*y*(1-x-y))
            z = dx*step / upper_denom * SCALE
            total += z.numerator // z.denominator
    return F(total, SCALE)


def upper_bound(t, budget, shared, cross):
    p = pair_upper(t)
    s = shared_axis_lower(t)
    c = cross_axis_lower(t) if cross else F(0)
    baseline = 10*(3*root_ceil(t)-2)
    return baseline + budget*p - shared*s - cross*c, p, s, c


def decimal_out(value, *, upward, places=9):
    mult = 10**places
    n, d = value.numerator * mult, value.denominator
    units = -(-n // d) if upward else n//d
    return f"{units//mult}.{units%mult:0{places}d}"


def main():
    check_pi_bounds()
    cases = [(F(1893, 4000), 69, 4, 0), (F(951, 2000), 70, 5, 4)]
    output = []
    for t, budget, shared, cross in cases:
        bad, p, s, c = upper_bound(t, budget, shared, cross)
        assert bad < 1
        output.append({
            "t": str(t),
            "budget": budget,
            "shared_axis_edges": shared,
            "cross_axis_edges": cross,
            "pair_probability_upper": decimal_out(p, upward=True),
            "shared_miss_overlap_lower": decimal_out(s, upward=False),
            "cross_miss_overlap_lower": decimal_out(c, upward=False),
            "failure_probability_upper": decimal_out(bad, upward=True),
        })
    print(json.dumps(output, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
