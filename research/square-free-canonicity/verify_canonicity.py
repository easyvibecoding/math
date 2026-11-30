"""Check the canonicity reduction and the integer embeddings on small matrices."""

import itertools
import json


def pad_rows(matrix):
    width = len(matrix[0])
    return (*matrix, *((0,) * width for _ in range(max(0, width + 1 - len(matrix)))))


def construct(matrix):
    matrix = pad_rows(matrix)
    m, n = len(matrix), len(matrix[0])
    root, row_hub, column_hub = range(3)
    leaves = list(range(3, 3 + m))
    rows = list(range(3 + m, 3 + 2 * m))
    columns = list(range(3 + 2 * m, 3 + 2 * m + n))
    next_vertex = 3 + 2 * m + n
    edges = [(root, v) for v in [row_hub, column_hub, *leaves]]
    edges.extend((row_hub, v) for v in rows)
    edges.extend((column_hub, v) for v in columns)
    coordinates = [(0, 0, 1), (1, 0, 0), (1, 1, 0)]
    coordinates.extend((k + 2, 1, 0) for k in range(m))
    coordinates.extend((0, 1, i + 1) for i in range(m))
    coordinates.extend((-1, 1, 2 * m + j + 1) for j in range(n))
    for i, row in enumerate(matrix):
        s = i + 1
        for j in sorted(range(n), key=lambda column: (-row[column], column)):
            edges.append((rows[i], next_vertex))
            if row[j]:
                edges.append((columns[j], next_vertex))
            t = 2 * m + j + 1 if row[j] else 2 * m + n + j + 1
            coordinates.append((t - s, -s, 1))
            next_vertex += 1
    neighbors = [set() for _ in coordinates]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return tuple(map(frozenset, neighbors)), coordinates


def graph_word(neighbors, order):
    return tuple(int(u in neighbors[v]) for j, v in enumerate(order) for u in order[:j])


def maximum_graph_word(neighbors):
    """Enumerate all tied maximal next columns, identifying identical neighborhoods."""
    best = ()

    def visit(prefix, remaining, word):
        nonlocal best
        if word < best[:len(word)]:
            return
        if not remaining:
            best = max(best, word)
            return
        columns = {v: tuple(int(u in neighbors[v]) for u in prefix) for v in remaining}
        maximum = max(columns.values())
        neighborhoods = set()
        for v in sorted(remaining):
            if columns[v] == maximum and neighbors[v] not in neighborhoods:
                neighborhoods.add(neighbors[v])
                visit((*prefix, v), remaining - {v}, word + maximum)

    visit((), set(range(len(neighbors))), ())
    return best


def verify_graph(neighbors, coordinates):
    distances = {0: 0}
    frontier = [0]
    while frontier:
        new_frontier = []
        for u in frontier:
            for v in neighbors[u]:
                if v not in distances:
                    distances[v] = distances[u] + 1
                    new_frontier.append(v)
        frontier = new_frontier
    assert len(distances) == len(neighbors) and max(distances.values()) <= 3
    assert all(any(vector) for vector in coordinates)
    for u, v in itertools.combinations(range(len(neighbors)), 2):
        assert len(neighbors[u] & neighbors[v]) <= 1
        if v in neighbors[u]:
            assert (distances[u] - distances[v]) % 2 == 1
        x, y = coordinates[u], coordinates[v]
        assert (sum(a * b for a, b in zip(x, y)) == 0) == (v in neighbors[u])
        assert any(x[i] * y[j] != x[j] * y[i] for i, j in [(0, 1), (0, 2), (1, 2)])


def verify():
    cases = []
    for m, n in itertools.product(range(1, 4), repeat=2):
        row_orders = list(itertools.permutations(range(m)))
        column_orders = list(itertools.permutations(range(n)))
        canonical_count = 0
        for bits in itertools.product((0, 1), repeat=m * n):
            matrix = tuple(bits[i:i + n] for i in range(0, len(bits), n))
            maximum = max(tuple(matrix[i][j] for i in rows for j in columns)
                          for rows in row_orders for columns in column_orders)
            neighbors, coordinates = construct(matrix)
            verify_graph(neighbors, coordinates)
            canonical = graph_word(neighbors, tuple(range(len(neighbors)))) == maximum_graph_word(neighbors)
            assert canonical == (bits == maximum), matrix
            canonical_count += canonical
        cases.append({"shape": [m, n], "matrices": 2 ** (m * n), "canonical": canonical_count})
    return {"cases": cases, "total_matrices": sum(case["matrices"] for case in cases)}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
