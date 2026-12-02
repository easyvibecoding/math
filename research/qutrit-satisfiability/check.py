"""Replay the finite layout, exact overlaps, and realness controls."""

from fractions import Fraction as Q
from itertools import combinations, product
import json

from compile import Formula, compile_instance


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def square_overlap(left, right):
    return Q(dot(left, right) ** 2, dot(left, left) * dot(right, right))


def check_rank_template():
    formula = Formula()
    anchor = formula.fresh()
    formula.rank_one(anchor)
    assert (formula.size, len(formula.pairs), len(formula.bases)) == (117, 204, 43)

    # These integers encode a rotation in an ordinary real plane.
    positions = [(1, 0, 0)]
    for _ in range(4):
        x, y, _ = positions[-1]
        positions.append((3 * x - y, x + 3 * y, 0))
    common = (0, 0, 1)
    overlaps = []
    for start, end in zip(positions, positions[1:]):
        side = (-end[1], end[0], 0)
        assert dot(common, start) == dot(common, side) == dot(side, end) == 0
        overlaps.append(square_overlap(start, side))
    overlaps.append(square_overlap(positions[0], positions[-1]))
    assert overlaps == [Q(1, 10)] * 4 + [Q(49, 625)]
    assert all(bound <= Q(1, 9) for bound in overlaps)

    # This is a counterexample to replacing subspaces by integer ranks.
    # Each of the five guards in a cap adds six rank-one private variables.
    fake = [2, 1, 0]
    for root, common in ((2, 1), (1, 0), (0, 2)):
        for _ in range(4):
            fake.extend([3 - root - common, root, *([1] * 6)])
        fake.extend([1] * 6)
    assert len(fake) == formula.size
    assert all(fake[u] + fake[v] <= 3 for u, v in formula.pairs)
    assert all(sum(fake[v] for v in triple) == 3 for triple in formula.bases)
    return {
        "basis_joins": len(formula.bases),
        "negative_pairs": len(formula.pairs),
        "squared_overlaps": [str(q) for q in overlaps],
        "spurious_integer_anchor_rank": fake[0],
        "variables": formula.size,
    }


# A Gaussian rational is stored as (real part, imaginary part).
def c(real=0, imag=0):
    return Q(real), Q(imag)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def multiply(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def conjugate(x):
    return x[0], -x[1]


def cross(x, y):
    return tuple(
        minus(multiply(x[(i + 1) % 3], y[(i + 2) % 3]),
              multiply(x[(i + 2) % 3], y[(i + 1) % 3]))
        for i in range(3)
    )


def orthogonal_ray(x, y):
    ray = tuple(map(conjugate, cross(x, y)))
    assert ray != (c(),) * 3
    return ray


def point(x):
    return x, c(), c(1)


def check_incidence():
    origin, east, north = point(c()), (c(1), c(), c()), (c(), c(1), c())
    height = (c(), c(1), c(1))
    horizontal = orthogonal_ray(height, east)
    diagonal = orthogonal_ray(orthogonal_ray(point(c(1)), height), origin)
    cases = (c(), c(1), c(-1), c(0, 2), c(1, -1), c(Q(1, 2), Q(3, 5)), c(-3, 2))
    for x, y in product(cases, repeat=2):
        direction = orthogonal_ray(orthogonal_ray(height, point(y)), origin)
        add_lift = orthogonal_ray(orthogonal_ray(point(x), north), horizontal)
        mult_lift = orthogonal_ray(orthogonal_ray(point(x), diagonal), east)
        for lift, expected in ((add_lift, plus(x, y)), (mult_lift, multiply(x, y))):
            answer = orthogonal_ray(orthogonal_ray(lift, direction), north)
            assert cross(answer, point(expected)) == (c(),) * 3
    return len(cases) ** 2


def inverse_residual(y, z):
    assert multiply(y, z) == c(-1)
    return plus(c(1), multiply(conjugate(y), z))


def check_realness():
    assert inverse_residual(c(Q(3, 2)), c(Q(-2, 3))) == c()
    assert inverse_residual(c(1, 1), c(Q(-1, 2), Q(1, 2))) == c(1, 1)
    upper_x, s, t = c(Q(33, 16)), c(Q(5, 4)), c(0, Q(1, 4))
    assert upper_x == plus(c(Q(1, 2)), multiply(s, s))
    assert c(2) == plus(upper_x, multiply(t, t))
    lower_x = c(Q(7, 16))
    assert lower_x == plus(c(Q(1, 2)), multiply(t, t))
    assert c(2) == plus(lower_x, multiply(s, s))
    y, z = c(1, Q(1, 4)), c(Q(-16, 17), Q(4, 17))
    residual = inverse_residual(y, z)
    assert residual == c(Q(2, 17), Q(8, 17))
    return {
        "out_of_range_real_inputs": ["7/16", "33/16"],
        "rejected_square_root": "i/4",
        "hermitian_residual": [str(x) for x in residual],
    }


def check_compiler():
    yes = compile_instance(2, [["one", 0], ["add", 0, 0, 1], ["inv", 0, 0]])
    no = compile_instance(1, [["one", 0], ["add", 0, 0, 0]])
    # Compactly declared but unused scalar variables need no ray.
    last = 10**30 - 1
    sparse = compile_instance(last + 1, [["one", last], ["add", last, last, last]])
    assert sparse.as_json() == no.as_json()
    for formula in (yes, no):
        assert all(0 <= a < b < formula.size for a, b in formula.pairs)
        assert all(len(set(triple)) == 3 for triple in formula.bases)
        assert all(tuple(sorted(pair)) in formula.pairs for triple in formula.bases
                   for pair in combinations(triple, 2))
        assert formula.size > 117
    return {
        "feasible_example_variables": yes.size,
        "infeasible_example_variables": no.size,
    }


if __name__ == "__main__":
    print(json.dumps({
        "rank_template": check_rank_template(),
        "gaussian_rational_incidence_pairs": check_incidence(),
        "realness": check_realness(),
        "compiler": check_compiler(),
    }, indent=2, sort_keys=True))
