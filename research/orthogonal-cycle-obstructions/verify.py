"""Exact integer witnesses for every broken inner cycle."""

import argparse
import json
from itertools import combinations
from math import gcd
from pathlib import Path


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return (y * c - z * b, z * a - x * c, x * b - y * a)


def ray(vector):
    """A signed primitive representative, used only for exact comparison."""
    divisor = gcd(*vector)
    if divisor == 0:
        raise ValueError("zero ray")
    if next(x for x in vector if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in vector)


def directions_in_plane(normal, limit):
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    direction = next(cross(normal, axis) for axis in axes if any(cross(normal, axis)))
    transverse = cross(normal, direction)
    u, v = ray(direction), ray(transverse)
    for t in range(limit):
        yield ray(tuple(x + t * y for x, y in zip(u, v)))


def caps(outer, *, closed):
    successors = outer[1:] + ([outer[0]] if closed else [])
    return [ray(cross(u, v)) for u, v in zip(outer, successors)]


def is_rail(outer, *, closed):
    # Check the outer path/cycle and all of its triangle vertices.
    n = len(outer)
    for i, j in combinations(range(n), 2):
        adjacent = j == i + 1 or (closed and (i, j) == (0, n - 1))
        if (dot(outer[i], outer[j]) == 0) != adjacent:
            return False
    normal = caps(outer, closed=closed)
    return len(set(outer + normal)) == len(outer) + len(normal)


def outer_rail(n):
    """Build a rational cycle by closing a freely constructed path."""
    outer = [(1, 0, 0)]
    for _ in range(n - 3):
        for x in directions_in_plane(outer[-1], 32 * n):
            if is_rail(outer + [x], closed=False):
                outer.append(x)
                break
        else:
            raise ArithmeticError("could not extend the rail")
    first, last = outer[0], outer[-1]
    for x in directions_in_plane(last, 32 * n):
        y = ray(cross(x, first))
        if is_rail(outer + [x, y], closed=True):
            outer = outer + [x, y]
            normal = caps(outer, closed=True)
            for i in range(n):
                if dot(normal[i], normal[(i + 1) % n]) == 0:
                    raise ArithmeticError("singular inner transfer")
            return outer, normal
    raise ArithmeticError("could not close the rail")


def edge(u, v):
    return (min(u, v), max(u, v))


def graph_edges(n):
    edges = set()
    for i in range(n):
        j = (i + 1) % n
        edges.update([edge(i, j), edge(n + i, n + j), edge(2 * n + i, i),
                      edge(2 * n + i, j), edge(2 * n + i, n + i)])
    return edges


def opened_edges(n, cut):
    j = (cut + 1) % n
    return graph_edges(n) - {edge(n + cut, n + j)}


def verify_embedding(n, cut, vectors):
    if type(n) is not int or type(cut) is not int or n < 5 or not 0 <= cut < n:
        raise ValueError("invalid cycle length or omitted edge")
    if not isinstance(vectors, list) or len(vectors) != 3 * n:
        raise ValueError("invalid opened graph or vertex count")
    if any(not isinstance(v, (list, tuple)) or len(v) != 3
           or any(type(x) is not int for x in v) for v in vectors):
        raise ValueError("expected integer triples")
    if len({ray(v) for v in vectors}) != 3 * n:
        raise ValueError("coincident rays")
    for i, j in opened_edges(n, cut):
        if dot(vectors[i], vectors[j]) != 0:
            raise ValueError(f"edge {(i, j)} is not orthogonal")


def broken_inner_cycle(outer, normal, cut):
    n = len(outer)
    start = (cut + 1) % n
    u, v = outer[start], outer[(start + 1) % n]
    fixed = set(outer + normal)
    for t in range(3 * n * n + 1):
        first = ray(tuple(a + t * b for a, b in zip(u, v)))
        if first in fixed:
            continue
        seen = fixed | {first}
        inner = {start: first}
        for offset in range(1, n):
            i = (start + offset) % n
            previous = inner[(i - 1) % n]
            nxt = ray(cross(normal[i], previous))
            if nxt in seen:
                break
            inner[i] = nxt
            seen.add(nxt)
        else:
            vectors = outer + [inner[i] for i in range(n)] + normal
            verify_embedding(n, cut, vectors)
            return vectors
    raise ArithmeticError("could not avoid the finitely many coincident rays")


def check_graph(n):
    edges = graph_edges(n)
    neighbors = [set() for _ in range(3 * n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert len(edges) == 5 * n
    assert min(map(len, neighbors)) == 3
    assert max(map(len, neighbors)) == 4
    assert all(len(x & y) <= 1 for x, y in combinations(neighbors, 2))

    # The first 2n vertices follow the same proper cycle colouring.
    cycle_colour = [i % 2 for i in range(n)]
    if n % 2:
        cycle_colour[-1] = 2
    triangle_colour = [
        ({0, 1, 2} - {cycle_colour[i], cycle_colour[(i + 1) % n]}).pop()
        for i in range(n)
    ]
    colour = cycle_colour + cycle_colour + triangle_colour
    assert all(colour[u] != colour[v] for u, v in edges)

    # Carry the first vertex in each cycle through the two-bag construction.
    bags = []
    for i in range(n):
        j = (i + 1) % n
        bags.extend([{0, n, i, j, n + i, 2 * n + i}, {0, n, j, n + i, n + j}])
    assert max(map(len, bags)) <= 6
    assert all(any({u, v} <= bag for bag in bags) for u, v in edges)
    for v in range(3 * n):
        indices = [i for i, bag in enumerate(bags) if v in bag]
        assert indices == list(range(indices[0], indices[-1] + 1))


def self_check(n):
    check_graph(n)
    outer, normal = outer_rail(n)
    bits = 0
    faithful = 0
    for cut in range(n):
        vectors = broken_inner_cycle(outer, normal, cut)
        bits = max(bits, max(abs(c).bit_length() for v in vectors for c in v))
        orthogonal_pairs = {
            (i, j) for i, j in combinations(range(len(vectors)), 2)
            if dot(vectors[i], vectors[j]) == 0
        }
        faithful += orthogonal_pairs == opened_edges(n, cut)
    return {
        "inner_cycle_length": n,
        "vertices": 3 * n,
        "edges": 5 * n,
        "verified_edge_deletions": n,
        "faithful_witnesses": faithful,
        "largest_coordinate_bits": bits,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sizes", type=int, nargs="+", default=[5, 6, 7, 8, 11, 17, 31, 64])
    mode.add_argument("--witness", type=int, nargs=2, metavar=("LENGTH", "CUT"))
    mode.add_argument("--check-witness", type=Path, metavar="JSON")
    args = parser.parse_args()
    if args.check_witness is not None:
        try:
            data = json.loads(args.check_witness.read_text())
            verify_embedding(data["length"], data["cut"], data["rays"])
        except (OSError, KeyError, ValueError, TypeError) as err:
            parser.error(str(err))
        print("Verified every required edge and all ray directions.")
        return
    if args.witness is not None:
        n, cut = args.witness
        if n < 5 or not 0 <= cut < n:
            parser.error("require LENGTH >= 5 and 0 <= CUT < LENGTH")
        outer, normal = outer_rail(n)
        print(json.dumps({"length": n, "cut": cut, "rays": broken_inner_cycle(outer, normal, cut)}))
        return
    if any(n < 5 for n in args.sizes):
        parser.error("each size must be at least 5")
    print(json.dumps([self_check(n) for n in args.sizes], indent=2))


if __name__ == "__main__":
    main()
