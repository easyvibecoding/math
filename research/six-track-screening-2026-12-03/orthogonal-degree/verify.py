#!/usr/bin/env python3
"""Exact rational examples for the finite orthogonality stress bounds."""

from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm


ZERO = (0, 0, 0)
PAPPUS_LINES = ("abc", "ABC", "aBx", "bAx", "aCy", "cAy", "bCz", "cBz", "xyz")
POINT_CHANGE = ((1, 1, 1), (1, 1, 4), (1, 0, 0))  # columns
ROTATION_TIMES_25 = ((0, 15, 20), (-15, -16, 12), (20, -12, 9))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b * f - c * e, c * d - a * f, a * e - b * d


def apply(columns, vector):
    return tuple(dot(row, vector) for row in zip(*columns, strict=True))


def edge(x, y):
    return tuple(sorted((x, y)))


def verify_faithful(vectors, edges):
    assert all(v != ZERO for v in vectors.values())
    assert all((dot(x, y) == 0) == (edge(a, b) in edges)
               and cross(x, y) != ZERO
               for (a, x), (b, y) in combinations(vectors.items(), 2))


def assert_connected_and_square_free(vectors, edges):
    neighbors = {name: set() for name in vectors}
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    root = next(iter(vectors))
    colors = {root: 0}
    todo = [root]
    while todo:
        vertex = todo.pop()
        for neighbor in neighbors[vertex]:
            if neighbor in colors:
                assert colors[vertex] != colors[neighbor]
            else:
                colors[neighbor] = 1 - colors[vertex]
                todo.append(neighbor)
    assert len(colors) == len(vectors)
    assert all(len(neighbors[a] & neighbors[b]) <= 1
               for a, b in combinations(vectors, 2))
    return max(map(len, neighbors.values()))


def pappus():
    points = {name: (x, 0, 1) for name, x in zip("abc", (0, 1, 3), strict=True)}
    points.update({name: (x, 1, 1) for name, x in zip("ABC", (2, 5, 9), strict=True)})
    for first, second in zip(PAPPUS_LINES[2:8:2], PAPPUS_LINES[3:8:2], strict=True):
        points[first[2]] = cross(cross(points[first[0]], points[first[1]]),
                                 cross(points[second[0]], points[second[1]]))
    normals = {line: cross(points[line[0]], points[line[1]]) for line in PAPPUS_LINES}
    a, b, c = POINT_CHANGE
    dual_change = (cross(b, c), cross(c, a), cross(a, b))
    assert dot(a, dual_change[0]) != 0
    vectors = {name: apply(POINT_CHANGE, v) for name, v in points.items()}
    vectors.update({name: apply(dual_change, v) for name, v in normals.items()})
    edges = sorted({edge(name, line) for line in PAPPUS_LINES for name in line})
    return vectors, edges


def joined_pappus(vectors, edges):
    # Its orthogonal factor sends the chosen a-ray (1,0,0) into its perpendicular plane.
    assert vectors["a"] == (1, 0, 0)
    assert all(dot(a, b) == 625 * (i == j)
               for i, a in enumerate(ROTATION_TIMES_25)
               for j, b in enumerate(ROTATION_TIMES_25))
    joined = {f"0:{name}": v for name, v in vectors.items()}
    joined.update({f"1:{name}": apply(ROTATION_TIMES_25, v) for name, v in vectors.items()})
    bridge = edge("0:a", "1:a")
    joined_edges = sorted([edge(f"{i}:{x}", f"{i}:{y}") for i in range(2) for x, y in edges]
                          + [bridge])
    return joined, joined_edges, bridge


def jacobian(vectors, edges):
    # Each projective chart freezes one nonzero coordinate of the given representative.
    columns = [(name, coordinate)
               for name, vector in vectors.items()
               for coordinate in range(3)
               if coordinate != next(i for i, value in enumerate(vector) if value)]
    return [[vectors[b][i] if name == a else vectors[a][i] if name == b else 0
             for name, i in columns] for a, b in edges]


def exact_kernel(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivot_columns = []
    for column in range(len(rows[0])):
        rank = len(pivot_columns)
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pivot_value = rows[rank][column]
        rows[rank] = [x / pivot_value for x in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[column]:
                factor = row[column]
                rows[i] = [x - factor * y for x, y in zip(row, rows[rank], strict=True)]
        pivot_columns.append(column)
    kernel = []
    for free in range(len(rows[0])):
        if free in pivot_columns:
            continue
        entries = [Fraction(0)] * len(rows[0])
        entries[free] = Fraction(1)
        for i, pivot in enumerate(pivot_columns):
            entries[pivot] = -rows[i][free]
        scale = lcm(*(entry.denominator for entry in entries))
        integer = [int(entry * scale) for entry in entries]
        divisor = gcd(*integer)
        kernel.append([x // divisor for x in integer])
    return len(pivot_columns), kernel


def verify_stress_example(vectors, edges, max_degree, expected_corank, bridge=None):
    verify_faithful(vectors, set(edges))
    max_observed = assert_connected_and_square_free(vectors, edges)
    assert max_observed == max_degree
    matrix = jacobian(vectors, edges)
    rank, stresses = exact_kernel(list(zip(*matrix, strict=True)))
    assert len(edges) - rank == len(stresses) == expected_corank
    for stress in stresses:
        equilibrium = {name: [0] * 3 for name in vectors}
        for (a, b), coefficient in zip(edges, stress, strict=True):
            for i in range(3):
                equilibrium[a][i] += coefficient * vectors[b][i]
                equilibrium[b][i] += coefficient * vectors[a][i]
        assert all(tuple(v) == ZERO for v in equilibrium.values())
        if bridge is not None:
            assert stress[edges.index(bridge)] == 0
    return {"vectors": vectors, "edges": edges, "jacobian_rank": rank,
            "stress_basis": stresses, "stress_corank": expected_corank}


def verify_subdivision():
    # Subdivide every edge of K4 once.
    base = {f"v{i}": i for i in range(1, 5)}
    vertices = {name: (1, t, t*t) for name, t in base.items()}
    edges = []
    for (u, a), (v, b) in combinations(base.items(), 2):
        vertices[f"{u}{v}"] = (a*b, -a-b, 1)
        edges.extend((edge(u, f"{u}{v}"), edge(v, f"{u}{v}")))
    verify_faithful(vertices, set(edges))
    rank, stresses = exact_kernel(list(zip(*jacobian(vertices, edges), strict=True)))
    assert rank == len(edges) and not stresses
    return {"vertices": len(vertices), "edges": len(edges), "jacobian_rank": rank}


def verify_c4():
    vectors = [(1, 0, 0), (0, 1, 0), (1, 0, 0), (0, 1, 1)]
    assert all(dot(x, y) == 0 if (j-i) % 2 else dot(x, y) != 0
               for (i, x), (j, y) in combinations(enumerate(vectors), 2))
    assert dot(vectors[0], cross(vectors[1], vectors[3])) != 0
    assert cross(vectors[0], vectors[2]) == ZERO


def main():
    vectors, edges = pappus()
    cubic = verify_stress_example(vectors, edges, 3, 1)
    joined, joined_edges, bridge = joined_pappus(vectors, edges)
    bridge_case = verify_stress_example(joined, joined_edges, 4, 2, bridge)
    verify_c4()
    print(json.dumps({"connected_cubic_pappus": cubic, "joined_degree_four": bridge_case,
                      "simple_subdivision_of_K4": verify_subdivision(),
                      "C4_faithful_without_injectivity_exact_rank": 3}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
