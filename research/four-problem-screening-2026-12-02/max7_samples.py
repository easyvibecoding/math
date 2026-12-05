"""Exact finite-sample and local-cone controls for integer ReLU networks."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd, lcm
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def scale(c, a):
    return tuple(c * x for x in a)


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def axis(size, i):
    return tuple(int(j == i) for j in range(size))


def primitive_ray(point):
    fractions = tuple(Q(x) for x in point)
    denom = lcm(*(x.denominator for x in fractions))
    integer = tuple(int(denom * x) for x in fractions)
    divisor = gcd(*integer)
    return tuple(x // divisor for x in integer) if divisor else None


def bezout(a, b):
    left, right = (1, 0), (0, 1)
    while b:
        quotient = a // b
        a, b = b, a % b
        left, right = right, subtract(left, scale(quotient, right))
    return a, *left


def ray_axes(ray):
    coeffs = ()
    divisor = 0
    for value in ray:
        divisor, s, t = bezout(divisor, abs(value))
        coeffs = (*scale(s, coeffs), -t if value < 0 else t)
    assert divisor == dot(coeffs, ray) == 1
    pivot = next(j for j, value in enumerate(ray) if value)
    penalties = tuple(
        subtract(scale(ray[pivot], axis(len(ray), j)), scale(ray[j], axis(len(ray), pivot)))
        for j in range(len(ray)) if j != pivot
    )
    return coeffs, penalties


def separating_form(ray, penalties, centers):
    # A nonzero highest digit dominates all lower digits at every center.
    magnitude = max((abs(dot(p, x)) for p in penalties for x in centers), default=0)
    base = magnitude + 2
    return tuple(sum(base**j * p[i] for j, p in enumerate(penalties))
                 for i in range(len(ray)))


@dataclass(frozen=True)
class Gate:
    # These hyperplanes and coefficients are integer. Both biases are zero.
    hyperplanes: tuple
    coefficients: tuple
    weight: int

    def preactivation(self, point):
        return sum(c * max(0, dot(form, point))
                   for form, c in zip(self.hyperplanes, self.coefficients, strict=True))


def evaluate(network, point):
    return sum(g.weight * max(0, g.preactivation(point)) for g in network)


def interpolate(points):
    rays = sorted({primitive_ray(p) for p in points} - {None})
    result = []
    for ray in rays:
        coordinate, penalties = ray_axes(ray)
        coefficient = 1 + max(abs(dot(coordinate, sample)) for sample in rays)
        forms = (coordinate, scale(-1, coordinate))
        forms += tuple(v for p in penalties for v in (p, scale(-1, p)))
        result.append(Gate(forms, (1, -1) + (-coefficient,) * (2 * len(penalties)), max(ray)))
    return result


def planar_support_interpolant(points):
    # Each term is a triangle support minus a segment support in one plane.
    rays = sorted({primitive_ray(p) for p in points} - {None})
    result = []
    for ray in rays:
        coordinate, penalties = ray_axes(ray)
        form = separating_form(ray, penalties, rays)
        cut = scale(1 + max(abs(dot(coordinate, x)) for x in rays), form)
        result.append((max(ray), coordinate, cut))
    return result


def planar_support_value(terms, point):
    return sum(weight * (max(dot(b, point), abs(dot(cut, point))) - abs(dot(cut, point)))
               for weight, b, cut in terms)


def patch_axis_linear_forms(local_forms):
    """Match integer linear forms near distinct oriented primitive rays."""
    if not local_forms:
        return []
    centers = [ray for ray, _ in local_forms]
    dimension = len(centers[0])
    if len(centers) != len(set(centers)) or any(
        len(ray) != dimension or primitive_ray(ray) != ray or len(target) != dimension
        for ray, target in local_forms
    ):
        raise ValueError("centers must be distinct oriented primitive rays of one dimension")
    features = tuple(form for j in range(dimension)
                     for form in (axis(dimension, j), scale(-1, axis(dimension, j))))
    result = []
    for ray, target in local_forms:
        pivot = next(j for j, value in enumerate(ray) if value)
        feature_index = 2 * pivot + int(ray[pivot] < 0)
        orient = -1 if ray[pivot] < 0 else 1
        width = 1 + abs(dot(target, ray))
        _, penalties = ray_axes(ray)
        form = separating_form(ray, penalties, centers)
        scale_factor = 1 + max(
            width * max(0, orient * sample[pivot]) + abs(dot(target, sample))
            for sample in centers
        )
        cut = scale(scale_factor, form)
        for target_scale, output_scale in ((1, 1), (0, -1)):
            linear = [c + target_scale * q for c, q in zip(cut, target, strict=True)]
            for side in (1, -1):
                preactivation = [weight for c in linear for weight in (c, -c)]
                preactivation[feature_index] += side * width
                result.append(Gate(features, tuple(preactivation), side * output_scale))
    return result


def interpolate_rational_labels(labeled_points):
    """Return an integral network or reject an incompatible rational table."""
    targets = {}
    dimension = len(labeled_points[0][0]) if labeled_points else 0
    for point, label in labeled_points:
        if len(point) != dimension:
            raise ValueError("sample dimensions differ")
        ray = primitive_ray(point)
        if ray is None:
            if label != 0:
                raise ValueError("the origin must have label zero")
            continue
        pivot = next(j for j, coordinate in enumerate(ray) if coordinate)
        normalized_label = Q(label) / (Q(point[pivot]) / ray[pivot])
        if normalized_label.denominator != 1:
            raise ValueError("the normalized label must be integral")
        if targets.setdefault(ray, int(normalized_label)) != normalized_label:
            raise ValueError("labels on the same oriented ray disagree after scaling")
    return patch_axis_linear_forms([(ray, scale(label, ray_axes(ray)[0]))
                                    for ray, label in targets.items()])


def patch_cones(local_networks):
    """Combine prescribed integer networks near distinct oriented rational rays."""
    centers = [ray for ray, _ in local_networks]
    if len(centers) != len(set(centers)) or any(primitive_ray(ray) != ray for ray in centers):
        raise ValueError("centers must be distinct oriented primitive rays")
    result = []
    for ray, network in local_networks:
        coordinate, penalties = ray_axes(ray)
        multiplier = 1 + max(abs(dot(coordinate, center)) for center in centers)
        guards = (scale(-1, coordinate),) + tuple(
            subtract(scale(sign * multiplier, p), coordinate)
            for p in penalties for sign in (-1, 1)
        )
        for gate in network:
            penalty = 1 + max([0] + [
                gate.preactivation(other) for other in centers if other != ray
            ])
            result.append(Gate(gate.hyperplanes + guards, gate.coefficients +
                               (-penalty,) * len(guards), gate.weight))
    return result


def derivative(network, center):
    """Integer network for all one-sided directional derivatives at center."""
    result = []
    for gate in network:
        value = gate.preactivation(center)
        if value < 0:
            continue
        forms = []
        coefficients = []
        for form, c in zip(gate.hyperplanes, gate.coefficients, strict=True):
            sign = dot(form, center)
            if sign >= 0:
                forms.append(form)
                coefficients.append(c)
            if sign > 0:
                forms.append(scale(-1, form))
                coefficients.append(-c)
        result.append(Gate(tuple(forms), tuple(coefficients), gate.weight))
        if value > 0:
            result.append(Gate(tuple(forms), scale(-1, coefficients), -gate.weight))
    return result


def local_double_max(ray):
    indices = [i for i, value in enumerate(ray) if value == max(ray)]
    assert 1 <= len(indices) <= 2
    x = axis(len(ray), indices[0])
    network = [Gate((x,), (1,), 2), Gate((scale(-1, x),), (1,), -2)]
    if len(indices) == 2:
        y = axis(len(ray), indices[1])
        network.append(Gate((subtract(y, x),), (1,), 2))
    return network


def check():
    rng = Random(712)
    points = [tuple(Q(rng.randint(-4, 4), rng.randint(1, 5)) for _ in range(7))
              for _ in range(60)]
    points += [tuple(-1 for _ in range(7)), tuple(0 for _ in range(7)),
               scale(2, points[0]), scale(-1, points[0])]
    interpolant = interpolate(points)
    assert all(evaluate(interpolant, point) == max(point) for point in points)
    planar = planar_support_interpolant(points)
    assert all(planar_support_value(planar, point) == max(point) for point in points)
    fixed = interpolate_rational_labels([(p, max(p)) for p in points])
    assert len(fixed) == 4 * len({primitive_ray(p) for p in points} - {None})
    assert all(len(set(gate.hyperplanes)) == 14 for gate in fixed)
    assert all(evaluate(fixed, point) == max(point) for point in points)
    thin = interpolate([(1, 0), (0, 1)])
    assert evaluate(thin, (1, 1)) == 0 and max((1, 1)) == 1

    rays = [
        (2, 1, 0, -1, -2, -3, -4),
        (-2, -1, 0, 1, 2, 3, 4),
        (1, 1, 0, -1, -2, -3, -4),
        (-1, -1, -2, -2, -2, -2, -2),
        (1, 0, 1, 0, 0, 0, 0),
    ]
    local_networks = [(ray, local_double_max(ray)) for ray in rays]
    patched = patch_cones(local_networks)
    linear_cases = [(ray, tuple(rng.randint(-8, 8) for _ in ray)) for ray in rays]
    linear_patched = patch_axis_linear_forms(linear_cases)
    cases = 0
    for ray in rays:
        tangent = derivative(patched, ray)
        best = [i for i, x in enumerate(ray) if x == max(ray)]
        for _ in range(36):
            h = tuple(rng.randint(-10, 10) for _ in ray)
            eps = Q(1, 10**6)
            point = tuple(x + eps * v for x, v in zip(ray, h, strict=True))
            assert evaluate(patched, point) == 2 * max(point)
            exact = 2 * max(h[i] for i in best)
            assert evaluate(tangent, h) == exact
            assert (evaluate(patched, point) - evaluate(patched, ray)) / eps == exact
            cases += 1
    linear_replays = 0
    for ray, target in linear_cases:
        tangent = derivative(linear_patched, ray)
        assert evaluate(linear_patched, ray) == dot(target, ray)
        for _ in range(36):
            h = tuple(rng.randint(-10, 10) for _ in ray)
            eps = Q(1, 10**10)
            point = tuple(x + eps * v for x, v in zip(ray, h, strict=True))
            assert evaluate(linear_patched, point) == dot(target, point)
            assert evaluate(tangent, h) == dot(target, h)
            linear_replays += 1
    print(f"point values: {len(points)}; local values and derivatives: {cases}")
    print(f"fixed first layer: {len(points)} point values and {linear_replays} linear-germ checks")

    labeled = [((2, 3), 7), ((4, 6), 14), ((-2, -3), -5), ((0, 0), 0),
               ((Q(1, 2), Q(1, 3)), Q(2, 3))]
    tables = [labeled, [((1,), 3), ((-1,), -2), ((Q(5, 3),), 5)]]
    for table in tables:
        network = interpolate_rational_labels(table)
        assert all(evaluate(network, p) == y for p, y in table)
    invalid = [[((0, 0), 1)], [((4, 6), 3)], [((2, 3), 7), ((4, 6), 12)]]
    for table in invalid:
        try:
            interpolate_rational_labels(table)
        except ValueError:
            continue
        raise AssertionError(f"accepted incompatible table: {table!r}")
    print(f"rational label criterion: {len(tables)} feasible and {len(invalid)} infeasible tables")


if __name__ == "__main__":
    check()
