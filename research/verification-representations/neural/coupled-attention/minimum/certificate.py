"""Rational certificate of a unique minimizer with global quadratic growth."""

from collections import deque
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from bench import DOMAIN, seeded_attention
from bounds import (EXP_ORDER, SCALE, Interval, bisect, exp_interval, exp_point,
                    point, sum_intervals)


SEED = 18
CORE = (Interval(Q(-11, 16), Q(-7, 16)), Interval(Q(3, 16), Q(7, 16)))
TRIAL = (Q(-560541950, 10**9), Q(310911553, 10**9))
VALUE = Interval(Q(557842260433, 10**12), Q(557842260435, 10**12))
STATIONARY_RADIUS = Q(1, 10**8)
CURVATURE = Q(11, 200)
GROWTH = Q(1, 250)
MASS_LOWER = Q(7, 4)
MASS_CORE_UPPER = Q(13, 2)
BARRIER = Q(279, 500)


def hessian(logit):
    result = [[Q(0), Q(0)], [Q(0), Q(0)]]
    for i, j, weight in logit.terms:
        result[i][j] += weight
        result[j][i] += weight
    return result


def grad_interval(logit, box, second):
    center = [(a.lo + a.hi) / 2 for a in box]
    radii = [(a.hi - a.lo) / 2 for a in box]
    result = []
    for derivative, row in zip(logit.gradient(center), second):
        reach = sum(abs(a) * r for a, r in zip(row, radii))
        result.append(Interval(derivative - reach, derivative + reach))
    return result


def components(model, box):
    for logit, value in zip(model.logits, model.values):
        second = hessian(logit)
        yield (exp_interval(logit.enclose(box)), value,
               grad_interval(logit, box, second), second)


def residual_gradient(model, theta, box):
    gradient = [point(0), point(0)]
    for mass, value, first, _ in components(model, box):
        weight = mass.times(Interval(value - theta.hi, value - theta.lo))
        for i in range(2):
            gradient[i] += weight.times(first[i])
    return gradient


def residual_hessian(model, theta, box):
    entries = [point(0), point(0), point(0)]
    for mass, value, first, second in components(model, box):
        weight = mass.times(Interval(value - theta.hi, value - theta.lo))
        for k, (i, j) in enumerate(((0, 0), (0, 1), (1, 1))):
            product = first[i].square() if i == j else first[i].times(first[j])
            entries[k] += weight.times(point(second[i][j]) + product)
    return entries


def mass_interval(model, box):
    return sum_intervals(exp_interval(logit.enclose(box)) for logit in model.logits)


def inverse(interval):
    if interval.lo <= 0:
        raise ArithmeticError("reciprocal requires a strictly positive interval")
    return Interval(1 / interval.hi, 1 / interval.lo)


def second_axis_curvature(model, location):
    """At a point, enclose F_yy by differentiating Z F = sum(v_i exp(l_i))."""
    terms = tuple(components(model, tuple(point(a) for a in location)))
    total = sum_intervals(mass for mass, _, _, _ in terms)
    readout = sum_intervals(mass.scaled(v) for mass, v, _, _ in terms).times(inverse(total))
    z_derivative = point(0)
    gradient = point(0)
    second_term = point(0)
    for mass, value, first, second in terms:
        z_derivative += mass.times(first[1])
        weight = mass.times(Interval(value - readout.hi, value - readout.lo))
        gradient += weight.times(first[1])
        second_term += weight.times(point(second[1][1]) + first[1].square())
    return (second_term.times(inverse(total))
            + gradient.times(z_derivative).times(inverse(total.square())).scaled(-2))


def uniform_boxes(box, depth):
    if depth == 0:
        yield box
    else:
        for half in bisect(box):
            yield from uniform_boxes(half, depth - 1)


def exterior_boxes():
    x, y = CORE
    return (
        (Interval(DOMAIN[0].lo, x.lo), DOMAIN[1]),
        (Interval(x.hi, DOMAIN[0].hi), DOMAIN[1]),
        (x, Interval(DOMAIN[1].lo, y.lo)),
        (x, Interval(y.hi, DOMAIN[1].hi)),
    )


def build_cover(box, lower, limit=8192):
    pending = deque([("", box)])
    leaves = []
    visits = 0
    while pending and visits < limit:
        path, cell = pending.popleft()
        visits += 1
        if lower(cell) >= 0:
            leaves.append(path)
        else:
            left, right = bisect(cell)
            pending.extend(((path + "0", left), (path + "1", right)))
    if pending:
        raise ArithmeticError("cover reached its box limit")
    return {"leaves": leaves, "visits": visits}


def verify_cover(box, lower, cover):
    leaves = set(cover["leaves"])
    prefixes = {leaf[:k] for leaf in leaves for k in range(len(leaf))}
    if (len(leaves) != len(cover["leaves"]) or leaves & prefixes
            or any(set(path) - {"0", "1"} for path in leaves)):
        return False
    pending = [("", box)]
    reached = set()
    while pending:
        path, cell = pending.pop()
        if path in leaves:
            reached.add(path)
            if lower(cell) < 0:
                return False
        elif path in prefixes:
            left, right = bisect(cell)
            pending.extend(((path + "0", left), (path + "1", right)))
        else:
            return False
    return leaves == reached and cover["visits"] == 2 * len(leaves) - 1


def away_distance_squared(box):
    """Upper bound on distance squared from any point of box to the minimizer."""
    return sum((max(abs(c.lo - a), abs(c.hi - a)) + STATIONARY_RADIUS)**2
               for c, a in zip(box, TRIAL))


def curvature_margin(model, box):
    matrix = residual_hessian(model, Interval(Q(5578, 10000), Q(5579, 10000)), box)
    return min(matrix[0].lo, matrix[2].lo) - matrix[1].abs_max()


def checked_exterior(model, threshold):
    def lower(box):
        return model.bounds(threshold(box), box, "taylor")[0].lo

    covers = []
    for box in exterior_boxes():
        witness = build_cover(box, lower)
        assert verify_cover(box, lower, witness)
        covers.append(witness)
    return covers


def certify_minimum(model):
    assert all(axis.lo < p < axis.hi for axis, p in zip(CORE, TRIAL))
    sample = tuple(map(point, TRIAL))
    upper_test = model.point_residual(VALUE.hi, TRIAL)
    assert upper_test.hi < 0 and VALUE.hi < BARRIER
    outside = checked_exterior(model, lambda _: BARRIER)
    reject_incomplete = {**outside[0], "leaves": outside[0]["leaves"][1:]}
    assert not verify_cover(exterior_boxes()[0], lambda _: Q(1), reject_incomplete)

    uniform = tuple(uniform_boxes(CORE, 3))
    hessian_margins = [curvature_margin(model, cell) for cell in uniform]
    assert min(hessian_margins) >= CURVATURE
    assert Q(5578, 10000) <= VALUE.lo <= VALUE.hi <= Q(5579, 10000)

    lower_test = model.point_residual(VALUE.lo, TRIAL)
    slope_at_lower = residual_gradient(model, point(VALUE.lo), sample)
    penalty = sum(a.abs_max()**2 for a in slope_at_lower) / (2 * CURVATURE)
    assert lower_test.lo > penalty

    slope_at_min = residual_gradient(model, VALUE, sample)
    stationary_error_sq = sum(a.abs_max()**2 for a in slope_at_min) / CURVATURE**2
    assert stationary_error_sq < STATIONARY_RADIUS**2
    location_box = [Interval(a - STATIONARY_RADIUS, a + STATIONARY_RADIUS) for a in TRIAL]
    assert all(axis.lo < a.lo <= a.hi < axis.hi for axis, a in zip(CORE, location_box))

    core_mass = mass_interval(model, CORE)
    full_mass = mass_interval(model, DOMAIN)
    assert core_mass.hi <= MASS_CORE_UPPER
    assert full_mass.lo >= MASS_LOWER
    assert CURVATURE / (2 * MASS_CORE_UPPER) >= GROWTH
    growth = checked_exterior(model, lambda box: VALUE.hi + GROWTH * away_distance_squared(box))

    nonconvex_point = (Q(3, 4), Q(3, 4))
    fyy = second_axis_curvature(model, nonconvex_point)
    assert fyy.hi < -Q(1, 50)
    return {
        "core": [a.json() for a in CORE],
        "trial": [str(a) for a in TRIAL],
        "isolating_barrier": str(BARRIER),
        "minimum_value": VALUE.json(),
        "stationary_radius": str(STATIONARY_RADIUS),
        "minimizer_box": [a.json() for a in location_box],
        "stationary_error_sq_upper": str(stationary_error_sq),
        "point_upper_test": upper_test.json(),
        "point_lower_test": lower_test.json(),
        "lower_test_gradient_penalty": str(penalty),
        "exterior_exclusion": outside,
        "curvature_theta": ["2789/5000", "5579/10000"],
        "curvature_cover_depth": 3,
        "curvature_margins": list(map(str, hessian_margins)),
        "curvature_certified": str(CURVATURE),
        "mass_core": core_mass.json(),
        "mass_full": full_mass.json(),
        "coefficient_global_growth": str(GROWTH),
        "exterior_growth": growth,
        "nonconvexity": {"at": list(map(str, nonconvex_point)), "f_yy": fyy.json()},
    }


def exponential_width_bound(bound):
    """Uniform interval width for the existing directed exponential routine."""
    grid = Q(1, SCALE)
    tail = Q(1, 2)**(EXP_ORDER + 1) / factorial(EXP_ORDER + 1) / (
        1 - Q(1, 2 * (EXP_ORDER + 2)))
    width = tail + 2 * grid
    upper = exp_point(Q(1, 2)).hi
    while bound > Q(1, 2):
        bound /= 2
        width = 2 * upper * width + 2 * grid
        upper = upper**2 + grid
    # Width is nondecreasing across sweeps. Reciprocal endpoints for -z
    # have width no larger because both original endpoints are at least one.
    return width


def envelope_constants(model):
    parameter_band = Interval(Q(12, 25), Q(3, 5))
    logit_ranges = [logit.enclose(DOMAIN) for logit in model.logits]
    exp_width = exponential_width_bound(max(a.abs_max() for a in logit_ranges))
    coefficient = Q(0)
    rounding = Q(0)
    for logit, scores, value in zip(model.logits, logit_ranges, model.values):
        upper = exp_point(scores.hi).hi + exp_width
        size = Interval(value - parameter_band.hi, value - parameter_band.lo).abs_max()
        first = sum(part.abs_max() for part in grad_interval(logit, DOMAIN, hessian(logit)))
        quad = sum(abs(q) for _, _, q in logit.terms)
        coefficient += size * upper * (quad + (first + quad)**2 / 2)
        rounding += exp_width * size * (1 + first)
    c, epsilon = Q(40), Q(1, 10**8)
    assert coefficient <= c and rounding <= epsilon
    return parameter_band, c, epsilon, {
        "threshold_band": parameter_band.json(), "C": str(c), "epsilon": str(epsilon),
        "exp_interval_width": str(exp_width),
        "exact_C_bound": str(coefficient), "exact_rounding_bound": str(rounding),
    }
