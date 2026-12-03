#!/usr/bin/env python3
"""Directed rational certificate using boxes in squared coordinates."""

from collections import defaultdict
from fractions import Fraction as Q
import json
from math import comb, isqrt

GRID = 10**12
ROOT_SCALE = 10**8
AREA_SCALE = 10**15
PI_UPPER = Q(314160, 100000)


def square_root_bounds(value):
    lower = Q(isqrt(value.numerator * GRID**2 // value.denominator), GRID)
    upper = lower if lower**2 == value else lower + Q(1, GRID)
    assert lower**2 <= value <= upper**2
    return lower, upper


def pi_bounds():
    def arctangent_lower(inverse):
        return sum(Q((-1)**j, (2*j+1) * inverse**(2*j+1)) for j in range(8))

    lower = 16*arctangent_lower(5) - 4*(arctangent_lower(239) + Q(1,17*239**17))
    upper = 16*(arctangent_lower(5)+Q(1,17*5**17))-4*arctangent_lower(239)
    assert Q(314159,100000) < lower <= upper < Q(314160,100000)
    return Q(314159,100000), Q(314160,100000)


def pair_probability_upper(t, pi_lower):
    delta = 1-2*t
    assert 0 < delta < Q(1,3)
    _, root_upper = square_root_bounds(delta)
    # Integrate a geometric expansion of the linear arcsin term, and upper
    # bound the denominator uniformly in the cubic and higher-order terms.
    def integrand_moment(k):
        return Q(1,2*k+1)-Q(1,2*k+3)

    def one_minus_square_moment(k):
        return sum(Q((-1)**j * comb(k,j),2*j+1) for j in range(k+1))

    linear = delta*(sum(delta**k*integrand_moment(k) for k in range(5))
                    +delta**5*integrand_moment(5)/(1-delta))
    cubic = delta**3 * one_minus_square_moment(3)/(6*(1-delta)**3)
    tail = delta**5 * one_minus_square_moment(5)/((1-delta)**5*(1-delta**2))
    return 2 * root_upper * (linear+cubic+tail) / pi_lower


def root(num, den):
    scaled = num * ROOT_SCALE**2
    floor = isqrt(scaled // den)
    return floor, floor + (floor**2 * den < scaled)


def allowed_signs(primary, height, angle_bins, t):
    """Both coordinates miss uniformly on each tangent interval."""
    p_lo, p_hi = primary
    h_lo, h_hi = height
    def certifies(p_lo, p_hi, h_lo, h_hi, left, right):
        denominator = t.denominator
        threshold = t.numerator * ROOT_SCALE**2

        def passes(value, endpoint):
            return value**2 * denominator <= threshold * (angle_bins**2 + endpoint**2)

        # (p+t*h)/sqrt(1+t^2) maximizes at t=h/p or the nearest endpoint.
        if h_hi * angle_bins <= p_hi * left:
            increasing_passes = passes(p_hi * angle_bins + h_hi * left, left)
        elif h_hi * angle_bins >= p_hi * right:
            increasing_passes = passes(p_hi * angle_bins + h_hi * right, right)
        else:
            increasing_passes = (p_hi**2 + h_hi**2) * denominator <= threshold
        if not increasing_passes:
            return False
        # (h-t*p)/sqrt(1+t^2) is decreasing for nonnegative h,p.
        return (passes(max(0, h_hi * angle_bins - left * p_lo), left)
                and passes(min(0, h_lo * angle_bins - right * p_hi), right))

    bounds = []
    for left in range(angle_bins):
        right = left + 1
        plus = certifies(p_lo, p_hi, h_lo, h_hi, left, right)
        minus = certifies(h_lo, h_hi, p_lo, p_hi, left, right)
        bounds.append(int(plus) + int(minus))
    return tuple(bounds)


def cross_area(t, coordinate_bins, angle_bins):
    """Minimum joint-miss lower bound over every pair of tangent bins."""
    denominator = t.denominator * coordinate_bins
    numerator = t.numerator
    coords = [root(numerator * i, denominator) for i in range(coordinate_bins + 1)]
    heights = [root(denominator - numerator * i, denominator)
               for i in range(2 * coordinate_bins + 1)]
    cell_buckets = defaultdict(int)
    nonzero_cells = 0
    for i in range(coordinate_bins):
        for j in range(i, coordinate_bins):
            height = heights[i + j + 2][0], heights[i + j][1]
            first = allowed_signs((coords[i][0], coords[i + 1][1]), height, angle_bins, t)
            if not any(first):
                continue
            second = (first if i == j else
                      allowed_signs((coords[j][0], coords[j + 1][1]), height, angle_bins, t))
            if not any(second):
                continue
            # The all-sign density is 1/(2*pi*sqrt(x*y*(1-x-y))).
            # A pair of acceptable relative signs contributes one quarter.
            xyz_upper_num = numerator**2 * (i + 1) * (j + 1) * (denominator - numerator * (i + j))
            _, xyz_root_upper = root(xyz_upper_num, denominator**3)
            weight = (AREA_SCALE * numerator**2 * PI_UPPER.denominator * ROOT_SCALE
                      // (denominator**2 * 8 * PI_UPPER.numerator * xyz_root_upper))
            cell_buckets[first, second] += weight
            nonzero_cells += 1
            if i != j:
                cell_buckets[second, first] += weight
                nonzero_cells += 1
    entries = [[0] * angle_bins for _ in range(angle_bins)]
    for (first, second), weight in cell_buckets.items():
        for a, count_a in enumerate(first):
            if count_a:
                for b, count_b in enumerate(second):
                    entries[a][b] += weight * count_a * count_b
    assert all(entries[i][j] == entries[j][i]
               for i in range(angle_bins) for j in range(angle_bins))
    worst = min((entries[i][j], i, j)
                for i in range(angle_bins) for j in range(angle_bins))
    return Q(worst[0], AREA_SCALE), worst[1:], nonzero_cells, entries


def suppression_counts(p, h, target, bins, *, complete_signs=False):
    """Relative signs with a mate larger than the putatively selected ray."""
    def larger(a, b, k):
        return (bins * a + k * b)**2 > target**2 * (bins**2 + k**2)

    def sign(a, b, k):
        if larger(a[0], b[0], k) and larger(a[0], b[0], k + 1):
            return True
        if not complete_signs:
            return False
        # The other rotated coordinate is b-k*a. Bound either sign of it
        # from below using the largest possible normalizing denominator.
        lower = max(bins * b[0] - (k + 1) * a[1], k * a[0] - bins * b[1], 0)
        return lower**2 > target**2 * (bins**2 + (k + 1)**2)

    return tuple(int(sign(p, h, k)) + int(sign(h, p, k)) for k in range(bins))


def suppressed_high_pairs(t, coordinates, bins, *, complete_signs=False):
    """Integrate over boxes wholly inside the two-high triangle."""
    denominator = t.denominator * coordinates
    step = t.denominator - 2 * t.numerator
    xs = [t.numerator * coordinates + step * i for i in range(coordinates + 1)]
    coord = [root(x, denominator) for x in xs]
    height = [root(step * (coordinates - i), denominator) for i in range(coordinates + 1)]
    buckets = defaultdict(int)
    for i in range(coordinates):
        for j in range(i, coordinates - i - 1):
            h = height[i + j + 2][0], height[i + j][1]
            first = coord[j][0], coord[j + 1][1]
            second = coord[i][0], coord[i + 1][1]
            a = suppression_counts(first, h, second[1], bins, complete_signs=complete_signs)
            b = a if i == j else suppression_counts(second, h, first[1], bins,
                                                   complete_signs=complete_signs)
            if not any(a) and not any(b):
                continue
            upper_product = xs[i + 1] * xs[j + 1] * step * (coordinates - i - j)
            _, upper_root = root(upper_product, denominator**3)
            weight = (AREA_SCALE * step**2 * PI_UPPER.denominator * ROOT_SCALE //
                      (denominator**2 * 8 * PI_UPPER.numerator * upper_root))
            buckets[a, b] += weight
            if i != j:
                buckets[b, a] += weight
    entries = [[0] * bins for _ in range(bins)]
    for (a, b), weight in buckets.items():
        for i, x in enumerate(a):
            target = entries[i]
            for j, y in enumerate(b):
                target[j] += weight * (4 - (2 - x) * (2 - y))
    return entries


def decimal_up(value):
    scale = 10**8
    units = -((-value.numerator*scale)//value.denominator)
    return f"{units//scale}.{units%scale:08d}"


def certify():
    t = Q(93, 200)
    coordinates, bins = 256, 64
    slope = Q(57, 16000)
    _, _, _, misses = cross_area(t, coordinates, bins)
    conflicts = suppressed_high_pairs(t, coordinates, bins, complete_signs=True)

    squares = [Q(bins**2, bins**2 + i*i) for i in range(bins)]
    factors = [a*a + (1-a)**2 for a in squares]
    intercept, i, j = min(
        (Q(5 * conflicts[i][j] + misses[i][j], 5 * AREA_SCALE)
         - slope * (a + b + a*b - 1), i, j)
        for i, a in enumerate(factors)
        for j, b in enumerate(factors[:i+1])
    )

    pi_lower, _ = pi_bounds()
    q = pair_probability_upper(t, pi_lower)
    p = 3 * square_root_bounds(t)[1] - 2 + 3*q
    # The cross-pair energy is at least 30-2*d and there are 45-d certified pairs.
    zero = 10*p + 45*(q-intercept) - 30*slope
    change = -q + intercept + 2*slope
    nine = 9*p + 36*q
    if zero >= 1 or change >= 0 or nine >= 1:
        raise ValueError("the universal basis certificate did not close")
    return {"threshold": str(t), "angles": bins,
            "coordinates": coordinates, "energy_slope": str(slope),
            "intercept": str(intercept), "lowest_box": [i, j],
            "pair_upper": str(q), "maximum_failure_upper": str(zero),
            "upward_decimal": decimal_up(zero), "defect_coefficient": str(change),
            "at_most_nine_failure_upper": decimal_up(nine)}


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2))
