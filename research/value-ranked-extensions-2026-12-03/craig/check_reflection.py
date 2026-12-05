"""Exact rational SU(2) checks for periodic completion by reflection."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
import json
import random


@dataclass(frozen=True)
class UnitQuaternion:
    scalar: Q
    i: Q = Q(0)
    j: Q = Q(0)
    k: Q = Q(0)

    def __mul__(self, other):
        a, b, c, d = self.scalar, self.i, self.j, self.k
        w, x, y, z = other.scalar, other.i, other.j, other.k
        return UnitQuaternion(
            a*w - b*x - c*y - d*z,
            a*x + b*w + c*z - d*y,
            a*y - b*z + c*w + d*x,
            a*z + b*y - c*x + d*w,
        )

    def inverse(self):
        return UnitQuaternion(self.scalar, -self.i, -self.j, -self.k)

    def deficit_squared(self):
        return 2 * (1 - self.scalar)


ONE = UnitQuaternion(Q(1))


def phase(parameter, axis=0):
    coordinates = [Q(0), Q(0), Q(0)]
    coordinates[axis] = 2 * parameter / (1 + parameter**2)
    return UnitQuaternion((1 - parameter**2) / (1 + parameter**2), *coordinates)


def power(quaternion, exponent):
    value = ONE
    for _ in range(exponent):
        value = value * quaternion
    return value


@dataclass(frozen=True)
class Axis:
    period: int
    start: int
    arc: int | None

    def __post_init__(self):
        assert self.period >= 3
        assert self.arc is None or 0 <= 2 * self.arc <= self.period

    def fold(self, coordinate):
        if self.arc is None:
            return coordinate
        relative = (coordinate - self.start) % self.period
        return (self.start + min(relative, self.arc, self.period - relative)) % self.period

    def patch_coordinates(self):
        if self.arc is None:
            return range(self.period)
        return [(self.start + offset) % self.period for offset in range(self.arc + 1)]

    def patch_has_outgoing_edge(self, coordinate):
        return self.arc is None or (coordinate - self.start) % self.period < self.arc


def shifted(point, direction, periods):
    return point[:direction] + ((point[direction] + 1) % periods[direction],) + point[direction + 1:]


def faces(periods):
    for point in product(*(range(period) for period in periods)):
        for i, j in combinations(range(len(periods)), 2):
            yield point, i, j


def plaquette(edges, point, i, j, periods):
    along_i = shifted(point, i, periods)
    along_j = shifted(point, j, periods)
    return edges[point, i] * edges[along_i, j] * edges[along_j, i].inverse() * edges[point, j].inverse()


def fold_point(point, axes):
    return tuple(axis.fold(coordinate) for axis, coordinate in zip(axes, point))


def completion(patch, axes):
    periods = tuple(axis.period for axis in axes)
    edges = {}
    for point in product(*(range(period) for period in periods)):
        image = fold_point(point, axes)
        for direction, axis in enumerate(axes):
            target = shifted(point, direction, periods)
            image_target = fold_point(target, axes)
            step = (image_target[direction] - image[direction]) % axis.period
            if step == 0:
                edges[point, direction] = ONE
            elif step == 1:
                edges[point, direction] = patch[image, direction]
            else:
                assert step == axis.period - 1
                edges[point, direction] = patch[image_target, direction].inverse()
    return edges


def run_case(axes, seed, flat=False):
    rng = random.Random(seed)
    alphabet = [ONE] + [phase(Q(parameter, 7), direction) for parameter in (-3, -1, 1, 3) for direction in range(3)]
    periods = tuple(axis.period for axis in axes)
    points = list(product(*(axis.patch_coordinates() for axis in axes)))
    gauges = {point: rng.choice(alphabet) for point in points}
    patch = {}
    for point in points:
        for direction, axis in enumerate(axes):
            if axis.patch_has_outgoing_edge(point[direction]):
                endpoint = shifted(point, direction, periods)
                patch[point, direction] = gauges[point] * gauges[endpoint].inverse() if flat else rng.choice(alphabet)
    edges = completion(patch, axes)
    assert all(edges[address] == value for address, value in patch.items())
    local_face_keys = [
        (point, i, j)
        for point in points
        for i, j in combinations(range(len(periods)), 2)
        if axes[i].patch_has_outgoing_edge(point[i]) and axes[j].patch_has_outgoing_edge(point[j])
    ]
    local_holonomies = {key: plaquette(patch, *key, periods) for key in local_face_keys}
    count = 0
    collapsed_count = 0
    max_deficit_squared = Q(0)
    for point, i, j in faces(periods):
        image = fold_point(point, axes)
        lower_corner = list(image)
        holonomy = plaquette(edges, point, i, j, periods)
        deficit_squared = holonomy.deficit_squared()
        max_deficit_squared = max(max_deficit_squared, deficit_squared)
        for direction in (i, j):
            endpoint = fold_point(shifted(point, direction, periods), axes)
            if endpoint[direction] == image[direction]:
                assert holonomy == ONE
                collapsed_count += 1
                break
            if (endpoint[direction] - image[direction]) % periods[direction] != 1:
                lower_corner[direction] = endpoint[direction]
        else:
            local_holonomy = local_holonomies[tuple(lower_corner), i, j]
            assert deficit_squared == local_holonomy.deficit_squared()
        count += 1
    assert max_deficit_squared == max((p.deficit_squared() for p in local_holonomies.values()), default=Q(0))
    return {
        "periods": periods,
        "arc_lengths": tuple(axis.arc for axis in axes),
        "seed": seed,
        "flat": flat,
        "ambient_plaquettes": count,
        "collapsed_plaquettes": collapsed_count,
        "maximum_deficit_squared": str(max_deficit_squared),
    }


def check_sharp_obstruction():
    # A two-edge strip in a 3 x 3 torus, wrapping the second coordinate.
    # Transverse links are A^x with all longitudinal links equal to 1.
    periods = (3, 3)
    flux = phase(Q(1, 100))
    patch = {((x, y), 1): power(flux, x) for x in range(3) for y in range(3)}
    patch.update({((x, y), 0): ONE for x in range(2) for y in range(3)})
    for x, y in product(range(2), range(3)):
        assert plaquette(patch, (x, y), 0, 1, periods) == flux
    initial_loop = power(patch[(0, 0), 1], 3)
    prescribed_loop = power(patch[(2, 0), 1], 3)
    assert initial_loop == ONE
    assert prescribed_loop == power(flux, 6)
    budget_squared = 9 * flux.deficit_squared()
    required_squared = prescribed_loop.deficit_squared()
    assert required_squared > budget_squared
    return {
        "arc_length": 2,
        "periods": periods,
        "per_plaquette_deficit_squared": str(flux.deficit_squared()),
        "remaining_strip_budget_squared": str(budget_squared),
        "required_wilson_loop_change_squared": str(required_squared),
        "ratio_required_to_budget_squared": str(required_squared / budget_squared),
    }


def main():
    cases = (
        (Axis(4, 0, 2), Axis(4, 0, 2)),
        (Axis(5, 4, 2), Axis(3, 0, None)),
        (Axis(7, 6, 2), Axis(6, 2, 1), Axis(3, 0, None)),
        (Axis(5, 2, 2), Axis(6, 4, 3), Axis(4, 1, None), Axis(3, 2, 1)),
        (Axis(4, 3, 0), Axis(3, 0, None)),
    )
    assert phase(Q(1, 7), 0) * phase(Q(1, 7), 1) != phase(Q(1, 7), 1) * phase(Q(1, 7), 0)
    positive = [run_case(case, index + 20261203) for index, case in enumerate(cases)]
    positive.append(run_case(cases[2], 20261208, flat=True))
    result = {"completion_cases": positive, "sharp_obstruction": check_sharp_obstruction()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
