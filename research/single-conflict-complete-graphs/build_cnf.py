"""Emit the two complete residual cases in the proof for seven lists."""

import argparse
from itertools import combinations, product


SIZES = (2, 2, 3, 3, 3, 3)
OMITTED = {"two-binary": (0, 1), "binary-ternary": (0, 2)}


def build_formula(omitted):
    pairs = [pair for pair in combinations(range(len(SIZES)), 2) if pair != omitted]
    variables = {}
    clauses = []
    for i, j in pairs:
        block = []
        for a, b in product(range(SIZES[i]), range(SIZES[j])):
            variable = len(variables) + 1
            variables[i, j, a, b] = variable
            block.append(variable)
        clauses.append(block)
        clauses.extend([-u, -v] for u, v in combinations(block, 2))

    for choice in product(*(range(size) for size in SIZES)):
        clauses.append([variables[i, j, choice[i], choice[j]] for i, j in pairs])

    # Each list next to list 0 can name the endpoint of that single
    # conflict as its value 0, independently of the other lists.
    for j in range(1, len(SIZES)):
        if (0, j) != omitted:
            for a, b in product(range(SIZES[0]), range(1, SIZES[j])):
                clauses.append([-variables[0, j, a, b]])
    return len(variables), clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=[*OMITTED, "positive-control"])
    args = parser.parse_args()
    width, clauses = build_formula(OMITTED.get(args.case))
    print(f"p cnf {width} {len(clauses)}")
    for clause in clauses:
        print(*clause, 0)


if __name__ == "__main__":
    main()
