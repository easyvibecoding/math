"""Compile bounded ETR-INV to the two strong qutrit clause forms."""

import argparse
from itertools import combinations
import json
from pathlib import Path


class Formula:
    def __init__(self):
        self.size = 0
        self.pairs = set()
        self.bases = []

    def fresh(self):
        label = self.size
        self.size += 1
        return label

    def edge(self, a, b):
        if a == b:
            raise ValueError("an orthogonality clause needs distinct labels")
        self.pairs.add(tuple(sorted((a, b))))

    def basis(self, a, b, c):
        for p, q in combinations((a, b, c), 2):
            self.edge(p, q)
        self.bases.append((a, b, c))

    def guard(self, depth, a, b):
        if depth == 0:
            self.edge(a, b)
            return
        normals = []
        for _ in range(2):
            s, t, normal = (self.fresh() for _ in range(3))
            self.basis(s, t, normal)
            self.edge(a, s)
            self.edge(b, t)
            normals.append(normal)
        self.guard(depth - 1, *normals)

    def rank_cap(self, root, common):
        self.edge(root, common)
        current = root
        for _ in range(4):
            side, following = self.fresh(), self.fresh()
            self.basis(common, side, following)
            self.guard(1, current, side)
            current = following
        self.guard(1, root, current)

    def rank_one(self, root):
        b, c = self.fresh(), self.fresh()
        self.basis(root, b, c)
        self.rank_cap(root, b)
        self.rank_cap(b, c)
        self.rank_cap(c, root)

    def as_json(self):
        return {
            "variables": self.size,
            "negative_pairs": sorted(self.pairs),
            "positive_triples": self.bases,
        }


class Arithmetic:
    def __init__(self):
        self.formula = Formula()
        self.rays = []
        self.origin, self.east, self.north = (self.ray() for _ in range(3))
        self.formula.basis(self.origin, self.east, self.north)
        self.one, self.height = self.ray(), self.ray()
        for ray, endpoint, normal in (
            (self.one, self.east, self.north),
            (self.height, self.north, self.east),
        ):
            self.formula.edge(ray, normal)
            self.formula.guard(20, ray, endpoint)
            self.formula.guard(20, ray, self.origin)
        self.horizontal = self.incident(self.height, self.east)
        self.diagonal = self.incident(self.incident(self.one, self.height), self.origin)
        self.one_vertical = self.incident(self.one, self.north)
        self.minus_one = self.scalar()
        self.add(self.one, self.minus_one, self.origin)
        self.formula.edge(self.one, self.minus_one)
        self.two, self.half = self.scalar(), self.scalar()
        self.add(self.one, self.one, self.two)
        self.add(self.half, self.half, self.one)

    def ray(self):
        label = self.formula.fresh()
        self.rays.append(label)
        return label

    def scalar(self):
        label = self.ray()
        self.formula.edge(label, self.north)
        self.formula.guard(40, label, self.east)
        return label

    def incident(self, a, b):
        label = self.ray()
        self.formula.edge(label, a)
        self.formula.edge(label, b)
        return label

    def direction(self, y):
        return self.incident(self.incident(self.height, y), self.origin)

    def add(self, x, y, output):
        lift = self.incident(self.incident(x, self.north), self.horizontal)
        line = self.incident(lift, self.direction(y))
        self.formula.edge(line, output)

    def multiply(self, x, y, output):
        lift = self.incident(self.incident(x, self.diagonal), self.east)
        line = self.incident(lift, self.direction(y))
        self.formula.edge(line, output)

    def require_real(self, scalar):
        shifted, inverse = self.scalar(), self.scalar()
        self.add(scalar, self.one, shifted)
        self.multiply(shifted, inverse, self.minus_one)
        self.formula.edge(shifted, inverse)

    def bounded_input(self):
        x, s, t, s_squared, t_squared = (self.scalar() for _ in range(5))
        self.multiply(s, s, s_squared)
        self.multiply(t, t, t_squared)
        self.add(self.half, s_squared, x)
        self.add(x, t_squared, self.two)
        for scalar in (x, s, t):
            self.require_real(scalar)
        return x

    def finish(self):
        for label in self.rays:
            self.formula.rank_one(label)
        return self.formula


def compile_instance(variables, clauses):
    arity = {"one": 1, "add": 3, "inv": 2}
    if type(variables) is not int or variables < 0:
        raise ValueError("variables must be a nonnegative integer")
    if not isinstance(clauses, list):
        raise ValueError("clauses must be a list")
    for clause in clauses:
        if not isinstance(clause, list) or not clause or not isinstance(clause[0], str):
            raise ValueError(f"invalid ETR-INV clause: {clause!r}")
        op, *indices = clause
        if arity.get(op) != len(indices) or any(
            type(i) is not int or not 0 <= i < variables for i in indices
        ):
            raise ValueError(f"invalid ETR-INV clause: {clause!r}")
    # An explicit clause list suffices even if the declared variable count is
    # huge. Unused variables can be assigned 1 and need no constraints.
    used = sorted({index for clause in clauses for index in clause[1:]})
    arithmetic = Arithmetic()
    labels = {index: arithmetic.bounded_input() for index in used}
    for op, *indices in clauses:
        args = [labels[index] for index in indices]
        if op == "one":
            arithmetic.formula.edge(args[0], arithmetic.one_vertical)
        elif op == "add":
            arithmetic.add(*args)
        else:
            arithmetic.multiply(*args, arithmetic.one)
    return arithmetic.finish()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with variables and clauses")
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        output = compile_instance(data["variables"], data["clauses"]).as_json()
    except (OSError, ValueError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    print(json.dumps(output, separators=(",", ":")))


if __name__ == "__main__":
    main()
