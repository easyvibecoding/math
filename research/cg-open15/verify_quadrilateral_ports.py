"""Replay rank-five attachments and a family blocking generic abscissa pinning."""

from fractions import Fraction
from itertools import combinations, product
import json
from random import Random

from verify_abscissa_rank import determinant, row
from verify_five_cut import columns, null_basis, rank, tensor_row
from verify_four_cut import adjacency, has_four_cycle, pieces, primitive
from verify_open15 import BASIS, change_frame, cross, dot, membership


PORTS = tuple(combinations(range(4), 2))
LINES = dict(enumerate((*BASIS, (1, 1, 1))))
POINTS = {pair: primitive(cross(*(LINES[i] for i in pair))) for pair in PORTS}
TRIPLES = [tuple(j for j, pair in enumerate(PORTS) if i in pair) for i in LINES]


def point(block, pair):
    return (block, *pair)


def inner_edges(block):
    return {(point(block, pair), (block, i)) for pair in PORTS for i in pair}


def contact_rows(targets):
    return [tensor_row(target, p) for target, p in zip(targets, POINTS.values(), strict=True)]


def contact_frame(targets, free):
    space = tuple(null_basis(contact_rows(targets)))
    if len(space) != 3:
        return None
    frame = columns(tuple(dot(free, v) for v in zip(*space, strict=True)))
    return frame if dot(frame[0], cross(*frame[1:])) else None


def placed(block, frame):
    points, lines = change_frame(POINTS, LINES, BASIS, frame)
    return ({point(block, pair): primitive(v) for pair, v in points.items()},
            {(block, i): primitive(v) for i, v in lines.items()})


def reciprocal_targets(diagonal):
    vectors = [tuple(a * entry for entry in e) for a, e in zip(diagonal, BASIS, strict=True)]
    vectors.append((-1, -1, -1))
    targets = [tuple(a - b for a, b in zip(vectors[i], vectors[j], strict=True)) for i, j in PORTS]
    corners = []
    for i in LINES:
        a, b, c = [v for pair, v in zip(PORTS, targets, strict=True) if i not in pair]
        p = primitive(cross(a, b))
        assert any(p) and dot(p, c) == 0
        corners.append(p)
    assert rank(contact_rows(targets)) == 5
    return targets, corners


def classify_exterior(points, lines, edges):
    graph = adjacency(points, lines, edges)
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    assert len(list(pieces(graph))) == 1 and not has_four_cycle(graph)
    core = {v for v in graph if v[1][0] != 0 and not (v[0] == 1 and v[1][0] == -1)}
    reduced = {v: graph[v] & core for v in core}
    return sorted(sum(len(graph[v] - part) for v in part) for part in pieces(reduced))


def stressed_controls():
    targets, corners = reciprocal_targets((1, 2, 3))
    collapsed, coincident = reciprocal_targets((-3, -3, -3))
    assert len(set(corners)) == 4 and len(set(coincident)) == 1
    assert len({primitive(v) for v in collapsed}) == 6
    assert all(dot(v, p) == 0 if i == j else dot(v, p) != 0
               for (i, v), (j, p) in product(enumerate(collapsed), enumerate(POINTS.values())))

    # A full-rank contact system can still force every candidate matrix to be singular.
    fan = [(1, z, 0) for z in (0, 1, 2, 4, 8, 16)]
    fan_kernel = tuple(null_basis(contact_rows(fan)))
    assert len(fan_kernel) == 3
    assert all(col[0] == col[1] == 0 for v in fan_kernel for col in columns(v))

    root_p, root_l = placed(0, BASIS)
    root_edges = inner_edges(0) | {(point(0, pair), (-1, *pair)) for pair in PORTS}
    corner_edges = {((-1, i), (-1, *pair)) for i in LINES for pair in PORTS if i not in pair}
    desargues_p = root_p | {(-1, i): p for i, p in enumerate(corners)}
    connectors = {(-1, *pair): v for pair, v in zip(PORTS, targets, strict=True)}
    assert membership(desargues_p, root_l | connectors, root_edges | corner_edges)
    assert classify_exterior(desargues_p, root_l | connectors, root_edges | corner_edges) == [3] * 4

    # Two named concurrence points, and a third exterior component with six contacts.
    assignments = ((1, 3), (0, 1), (0, 3), (0, 2), (0, 1), (1, 2))
    selected = [targets[PORTS.index(pair)] for pair in assignments]
    edges = (root_edges | inner_edges(1)
             | {(point(1, p), (-1, *q)) for p, q in zip(PORTS, assignments, strict=True)}
             | {e for e in corner_edges if e[0][1] < 2})
    cases = {}
    for t in (Fraction(0), Fraction(1, 97)):
        moved = list(targets)
        x, y, z = moved[0]
        moved[0] = (x, y + t, z)
        frame = contact_frame([moved[PORTS.index(pair)] for pair in assignments], (51, 94, 48))
        assert frame is not None
        other_p, other_l = placed(1, frame)
        p = desargues_p | other_p
        del p[-1, 2], p[-1, 3]
        l = root_l | other_l | {(-1, *pair): v for pair, v in zip(PORTS, moved, strict=True)}
        assert membership(p, l, edges)
        core_cuts = classify_exterior(p, l, edges)
        placement_rank = rank(contact_rows(moved))
        assert core_cuts == [3, 3, 6] and placement_rank == (6 if t else 5)
        cases[str(t)] = {"points": len(p), "rank": placement_rank, "core_boundaries": core_cuts}
    return {"all_six_concurrent_rank": 5,
            "rank_six_fan": {"rank": 6, "invertible_attachment": False},
            "four_named_corners_rank": 5,
            "four_named_corners_points": len(desargues_p), "two_named_corners": cases}


def check_block_cut_rounding():
    for line_sides in product((0, 1), repeat=4):
        for port_sides in product((0, 1), repeat=6):
            majority = sum(line_sides)
            if majority == 2:
                side = int(sum(port_sides) > 3)
            else:
                side = int(majority > 2)
            cost = sum(line_sides[i] != bit for pair, bit in zip(PORTS, port_sides, strict=True)
                       for i in pair)
            moved_ports = sum(bit != side for bit in port_sides)
            assert cost >= moved_ports
            minority = sum(bit != side for bit in line_sides)
            assert minority <= 2 and cost >= minority * (4 - minority)


def cyclic_family(m):
    steps = (1, 2, 3, 4, 5, 9)
    assert m > 18 and all(m % i for i in range(2, m))
    connectors = {(kind, i): tuple((i + x) % m for x in shifts)
                  for kind, shifts in enumerate(((0, 1, 3), (0, 4, 9))) for i in range(m)}
    pair_counts = {frozenset(pair) for blocks in connectors.values() for pair in combinations(blocks, 2)}
    assert len(pair_counts) == 6 * m
    assert pair_counts == {frozenset((i, (i + d) % m)) for d in steps for i in range(m)}
    incident = [[key for key, bs in connectors.items() if b in bs] for b in range(m)]
    assert all(len(keys) == 6 for keys in incident)
    edges = {e for b in range(m) for e in inner_edges(b)}
    edges |= {(point(b, pair), (-1, *key)) for b, keys in enumerate(incident)
              for pair, key in zip(PORTS, keys, strict=True)}

    rng = Random(20261205 + m)
    for trial in range(1, 101):
        normals = {key: tuple(rng.randint(-1000, 1000) for _ in range(3)) for key in connectors}
        frames = [contact_frame([normals[key] for key in keys],
                                tuple(rng.randint(-1000, 1000) for _ in range(3))) for keys in incident]
        if any(frame is None for frame in frames):
            continue
        points = {}
        lines = {(-1, *key): v for key, v in normals.items()}
        for b, frame in enumerate(frames):
            p, l = placed(b, frame)
            points.update(p)
            lines.update(l)
        if membership(points, lines, edges):
            break
    else:
        raise AssertionError("the fixed replay did not find a faithful rational placement")

    graph = adjacency(points, lines, edges)
    assert len(list(pieces(graph))) == 1 and not has_four_cycle(graph)
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    block = {v for v in graph if v[1][0] == 0}
    assert sum(len(graph[v] - block) for v in block) == 6
    assert sum(len(graph[v] & block) for v in block) >= 2 * len(block)
    other = {v for v in graph if v[1][0] == 1}
    assert other.isdisjoint(block) and sum(len(graph[v] & other) for v in other) >= 2 * len(other)
    return {"blocks": m, "points": len(points), "edges": len(edges), "attempts": trial,
            "generic_free_coordinate_lower_bound": m}


def main():
    x = (0, 1, 2, 4, 8, 16)
    minor = determinant([row(x, triple)[:4] for triple in TRIPLES])
    assert minor == 192 and rank([row(x, triple) for triple in TRIPLES]) == 4
    check_block_cut_rounding()
    print(json.dumps({"pinned_quadrilateral_minor": int(minor), "block_cut_rounding_cases": 1024,
                      "attachments": stressed_controls(),
                      "family": [cyclic_family(m) for m in (19, 23)]}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
