#!/usr/bin/env python3
"""Cross-check the polyhedral verifier with exhaustive exact activation masks."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_certificate import check_certificate
from exact_lp import minimize
from polyhedral_model import bounded_inputs, evaluate, parse_problem
from verify_polyhedral import solve


MASKS = tuple(product((True, False), repeat=2))
SEED = 2026120206


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def affine_identity(dimension):
    return tuple(
        tuple(Q(i == j) for i in range(dimension)) + (Q(0),)
        for j in range(dimension)
    )


def apply_affine(row, previous):
    """Compose with the current affine formula within a fixed mask."""
    if not previous:
        return (row[-1],)
    coefficients = tuple(dot(row[:-1], column) for column in zip(*previous, strict=True))
    return coefficients[:-1] + (coefficients[-1] + row[-1],)


def square_solution(rows, dimension):
    """Solve one candidate set of active constraints by exact elimination."""
    matrix = [list(row) for row in rows]
    for column in range(dimension):
        pivot_row = next((r for r in range(column, dimension) if matrix[r][column]), None)
        if pivot_row is None:
            return None
        matrix[column], matrix[pivot_row] = matrix[pivot_row], matrix[column]
        pivot = matrix[column][column]
        matrix[column] = [entry / pivot for entry in matrix[column]]
        for r, row in enumerate(matrix):
            if r != column and row[column]:
                multiplier = row[column]
                matrix[r] = [a - multiplier * b for a, b in zip(row, matrix[column], strict=True)]
    return tuple(row[-1] for row in matrix)


def vertex_feasible(rows, dimension):
    """Independent small-case oracle for bounded cells, including degenerate ones."""
    if dimension == 0:
        return () if all(row[-1] >= 0 for row in rows) else None
    for active in combinations(rows, dimension):
        point = square_solution(active, dimension)
        if point is not None and all(dot(row[:-1], point) <= row[-1] for row in rows):
            return point
    return None


def exhaustive(problem, *, use_vertices=False):
    """Enumerate feasible masks with a common input bound and an exact LP at each prune."""
    dimension = problem.dimension
    zero = (Q(0),) * dimension
    zero_affine = zero + (Q(0),)
    lp_calls = masks = leaves = feasible_prefixes = 0

    def feasible(rows):
        nonlocal lp_calls
        lp_calls += 1
        if use_vertices:
            return vertex_feasible(rows, dimension)
        result = minimize(rows, zero)
        if result.status == "infeasible":
            return None
        if result.status != "optimal" or result.point is None:
            raise RuntimeError("exact feasibility LP did not return a bounded witness")
        return result.point

    def visit(depth, rows, state):
        nonlocal masks, leaves, feasible_prefixes
        if depth == len(problem.hidden):
            leaves += 1
            # Target rows contain right sides. Convert them to affine forms
            # with value <= 0 before composing with the current state.
            goals = tuple(
                apply_affine(goal[:-1] + (-goal[-1],), state)
                for goal in problem.target
            )
            return feasible(rows + tuple(row[:-1] + (-row[-1],) for row in goals))
        preactivations = tuple(apply_affine(row, state) for row in problem.hidden[depth])
        for mask in MASKS:
            masks += 1
            signs = tuple(
                tuple(-c for c in row[:-1]) + (row[-1],)
                if active else row[:-1] + (-row[-1],)
                for row, active in zip(preactivations, mask, strict=True)
            )
            child_rows = rows + signs
            if depth + 1 < len(problem.hidden):
                if feasible(child_rows) is None:
                    continue
                feasible_prefixes += 1
            child_state = tuple(
                row if active else zero_affine
                for row, active in zip(preactivations, mask, strict=True)
            )
            witness = visit(depth + 1, child_rows, child_state)
            if witness is not None:
                return witness
        return None

    witness = visit(0, tuple(bounded_inputs(problem)), affine_identity(dimension))
    return witness, {
        "lp_calls": lp_calls if not use_vertices else 0,
        "masks": masks,
        "leaves": leaves,
        "feasible_prefixes": feasible_prefixes,
    }


def instance(dimension, constraints, hidden, target):
    return {"dimension": dimension, "input": constraints, "hidden": hidden, "target": target}


def box(dimension):
    rows = []
    for coordinate in range(dimension):
        normal = [int(i == coordinate) for i in range(dimension)]
        rows.extend((normal + [1], [-x for x in normal] + [0]))
    return rows


def examples():
    identity = [[1, 0, 0], [0, 1, 0]]
    triangle = [[-1, 0, 0], [0, -1, 0], [1, 1, 1]]
    impossible_sum = [[-1, -1, "-3/2"]]
    far = str(2**90 + 17)
    far_negative = str(-int(far))
    gap_layers = [
        [[2, 0], [2, -1]],
        [[1, 0, 0], [1, -2, "-1/2"]],
        [[-1, 1, "3/4"], [1, 1, "-5/4"]],
    ]
    return [
        ("triangle", instance(2, triangle, [identity], impossible_sum), "unsat"),
        ("box invents a hit", instance(2, box(2), [identity], impossible_sum), "sat"),
        ("tie on the domain edge", instance(2, triangle, [identity],
                                            [[-1, -1, -1], [1, 0, "1/3"],
                                             [-1, 0, "-1/3"]]), "sat"),
        ("one-dimensional domain in four dimensions", instance(
            4, [[0, 1, 0, 0, 0], [0, -1, 0, 0, 0], [0, 0, 1, 0, 0],
                [0, 0, -1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, -1, 0]],
            [[[1, 1, 1, 1, 0], [0, 0, 0, 0, -1]]],
            [[1, 0, "7/9"], [-1, 0, "-7/9"]]), "sat"),
        ("empty input", instance(2, [[0, 0, -1]], [identity], []), "unsat"),
        ("all-zero branch rejects", instance(1, box(1), [[[0, -1], [0, -2]]],
                                             [[-1, 0, -1]]), "unsat"),
        ("zero preactivation with collapsed suffix", instance(1, [[1, 0], [-1, 0]],
            [[[1, 0]], [[2, 0], [-1, 0]], [[1, 1, 0]]], [[1, 0], [-1, 0]]), "sat"),
        ("far feasible on unbounded domain", instance(2, [],
            [[[1, -2, 0], [0, 0, -1]], identity], [[1, 0, far], [-1, 0, far_negative]]), "sat"),
        ("signed far witness without a hidden layer", instance(1, [], [],
            [[1, far_negative], [-1, far]]), "sat"),
        ("zero-dimensional constant network", instance(0, [], [[[2], [-1]], [[1, 2, 1]]],
                                                       [[1, 3], [-1, -3]]), "sat"),
        ("zero-dimensional contradictory target", instance(0, [], [], [[-1]]), "unsat"),
        ("impossible unbounded domain", instance(2, [[1, -1, 0], [-1, 1, -1]],
                                                   [identity], []), "unsat"),
        ("joint target constraints", instance(1, box(1), [[[1, 0], [0, -1]], identity],
                                               [[1, 0, "1/4"], [-1, 0, "-3/4"]]), "unsat"),
        ("single-axis exclusion", instance(1, box(1), [[[2, 1], [0, -1]], identity],
                                            [[-1, 0, -4]]), "unsat"),
        ("collinear gap before the suffix", instance(1, box(1), gap_layers,
                                                      [[1, 1, 0]]), "unsat"),
        ("closed endpoint after a gap", instance(1, box(1), gap_layers,
            [[1, 1, "1/4"], [-1, -1, "-1/4"]]), "sat"),
    ]


def random_problem(rng, index):
    dimension = 1 + index % 3
    values = [-2, -1, "-1/3", 0, 0, "1/2", 1, 2]
    constraints = box(dimension)
    if index % 4:
        row = [rng.choice(values) for _ in range(dimension + 1)]
        constraints.append(row)
        if index % 4 == 1:
            constraints.append([str(-Q(coefficient)) for coefficient in row])
    widths = [rng.choice((1, 2)) for _ in range(index % 5)]
    width = dimension
    hidden = []
    for next_width in widths:
        hidden.append([[rng.choice(values) for _ in range(width + 1)]
                       for _ in range(next_width)])
        width = next_width
    target = [[rng.choice(values) for _ in range(width + 1)]
              for _ in range(1 + index % 3)]
    return instance(dimension, constraints, hidden, target)


def witness_valid(problem, point):
    if len(point) != problem.dimension:
        return False
    final = evaluate(problem, point)
    return (all(dot(row[:-1], point) <= row[-1] for row in problem.inputs)
            and all(dot(row[:-1], final) <= row[-1] for row in problem.target))


def compare(data, expected=None, *, also_vertices=False):
    problem = parse_problem(data)
    certificate, _ = solve(problem)
    status = check_certificate(problem, certificate)
    witness, stats = exhaustive(problem)
    assert status == ("sat" if witness is not None else "unsat"), (data, certificate, stats)
    if expected is not None:
        assert status == expected, (data, certificate)
    if status == "sat":
        assert witness_valid(problem, tuple(map(Q, certificate["input"])))
        assert witness_valid(problem, witness)
    if also_vertices:
        independent_witness, _ = exhaustive(problem, use_vertices=True)
        assert (independent_witness is not None) == (status == "sat"), data
        if independent_witness is not None:
            assert witness_valid(problem, independent_witness)
    return problem, certificate


def rejected(problem, certificate):
    try:
        check_certificate(problem, certificate)
    except ValueError:
        return
    raise AssertionError(f"invalid certificate accepted: {certificate!r}")


def check_tampering(records):
    problem, certificate = records["single-axis exclusion"]
    bad = deepcopy(certificate)
    bad["branches"].pop()
    rejected(problem, bad)
    bad = deepcopy(certificate)
    bad["branches"].reverse()
    rejected(problem, bad)
    bad = deepcopy(certificate)
    bad["branches"].append(deepcopy(bad["branches"][0]))
    rejected(problem, bad)
    bad = deepcopy(certificate)
    axis = next(entry for entry in bad["branches"] if entry["kind"] == "axis")
    axis["upper"]["value"] = "0"
    rejected(problem, bad)
    bad = deepcopy(certificate)
    axis = next(entry for entry in bad["branches"] if entry["kind"] == "axis")
    axis["lower"]["weights"][0] = "-1"
    rejected(problem, bad)
    bad = deepcopy(certificate)
    empty = next(entry for entry in bad["branches"] if entry["kind"] == "empty")
    empty["weights"] = ["0"] * len(empty["weights"])
    rejected(problem, bad)

    problem, certificate = records["all-zero branch rejects"]
    bad = deepcopy(certificate)
    point = next(entry for entry in bad["branches"] if entry["kind"] == "point")
    point["point"] = ["10"]
    rejected(problem, bad)
    problem, certificate = records["tie on the domain edge"]
    for bad_value in (["0", "0"], ["0"], ["1/0", "0"], [True, "0"]):
        rejected(problem, {**certificate, "input": bad_value})
    return 11


def main():
    records = {name: compare(data, expected, also_vertices=True)
               for name, data, expected in examples()}
    rng = Random(SEED)
    for case in range(64):
        compare(random_problem(rng, case), also_vertices=case < 24)
    tampering = check_tampering(records)
    print(f"{len(records)} directed cases, 64 seeded cases,"
          f" {len(records) + 24} independent vertex-oracle checks,"
          f" and {tampering} invalid certificates rejected (seed {SEED}).")


if __name__ == "__main__":
    main()
