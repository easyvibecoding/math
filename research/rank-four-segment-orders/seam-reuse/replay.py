"""Verify the five-, nine-, and sixteen-support seam checks over the rationals."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDERS = HERE.parent
for directory in (ORDERS / "eight-line-cuts", ORDERS / "three-contact-cuts",
                  ORDERS / "nine-line-cuts", ORDERS / "nine-line-cuts" / "joint-ports"):
    sys.path.insert(0, str(directory))

from carriers import blocks_for_digit, neighbors
from verify import line_coordinate, literal_hypergraph, require, verify_intersections


FIXTURE = ORDERS / "nine-line-cuts" / "joint-ports" / "fixture.json"
SEAM = "YEFPR"
BOUNDARY = SEAM + "QSZG"
MATCHED = "EGPQRS"
ADD_ON_LINES = {
    "Y": (1, 0, 0), "Z": (0, 1, 0), "X": (1, 1, -1), "W": (45, 10, -12),
    "P": (25, -15, 3), "Q": (4, -4, -1), "R": (495, -25, 3), "S": (405, -10, -84),
    "A": (27, -1, -6), "B": (36, 3, -25), "C": (330, 15, -32), "D": (100, -10, -17),
    "E": (120, -20, 1), "F": (170, -10, 9), "G": (20, -1, -1), "H": (155, 5, -124),
}


def read_fixture():
    data = json.loads(FIXTURE.read_text())
    labels = data["labels"]
    edges = frozenset(tuple(sorted(edge)) for edge in data["marked_edges"])
    adjacency = neighbors(edges, labels)
    splits = {
        v: blocks_for_digit(adjacency[v], int(d))
        for v, d in zip(labels, data["grouped_witness"]["code"], strict=True)
    }
    require(set(splits["Y"]) == {frozenset("ER"), frozenset("FP")},
            "the original seam changed")
    require(adjacency["R"] == tuple("SWY") and adjacency["P"] == tuple("QXY"),
            "the old seam contacts changed")
    for v in "RP":
        require(len(adjacency[v]) == 3 and
                set(adjacency["Y"]).isdisjoint(adjacency[v]),
                "incorrect old common-neighbor bound")
    return labels, edges, adjacency, splits


def retain_and_extend(old_edges, old_adjacency, old_splits, labels, new_edges):
    """Extend a singleton block at each used spare mark, then restrict the graph."""
    new_adj = neighbors(new_edges, old_adjacency)
    available = set(labels)
    splits = {}
    for v in labels:
        blocks = old_splits[v]
        incident = new_adj[v]
        if incident:
            require(len(old_adjacency[v]) == 3 and len(incident) == 1,
                    f"no single spare contact on {v}")
            blocks = tuple(block | set(incident) if len(block) == 1 else block
                           for block in blocks)
        splits[v] = tuple(block & available for block in blocks)
    edges = {e for e in old_edges if set(e) <= available} | set(new_edges)
    require(all(set(e) <= available for e in edges) and old_edges.isdisjoint(new_edges),
            "invalid new contact")
    return frozenset(edges), splits


def split_code(labels, edges, splits):
    adjacency = neighbors(edges, labels)
    code = []
    for v in labels:
        options = [d for d in range(3) if set(blocks_for_digit(adjacency[v], d))
                   == {frozenset(block) for block in splits[v]}]
        require(len(options) == 1, f"incorrect split on {v}")
        code.append(options[0])
    return tuple(code)


def order_on(lines, points, support, neighbors_, first_block):
    keys = ["".join(sorted((support, v))) for v in neighbors_]
    keys.sort(key=lambda p: line_coordinate(lines, support, points[p]))
    lowest = {"".join(sorted((support, v))) for v in first_block}
    if set(keys[:len(lowest)]) != lowest:
        keys.reverse()
    require(set(keys[:len(lowest)]) == lowest, f"cannot orient the blocks on {support}")
    return keys


def geometry(labels, edges, splits, lines, size):
    code = split_code(labels, edges, splits)
    points, segments = literal_hypergraph(lines, sorted(edges), code, labels)
    require((len(points), len(segments)) == size, "wrong number of points or segments")
    marked = neighbors(edges, labels)
    incidences = {
        v + str(i): sorted([v + "0", v + "1"] + ["".join(sorted((v, w))) for w in block])
        for v, digit in zip(labels, code)
        for i, block in enumerate(blocks_for_digit(marked[v], digit))
    }
    record = {
        "supports": lines,
        "marked_edges": ["".join(e) for e in sorted(edges)],
        "splits": {v: ["".join(sorted(block)) for block in blocks] for v, blocks in splits.items()},
        "points": {p: list(map(str, xy)) for p, xy in sorted(points.items())},
        "segments": {e: {"vertices": incidences[e],
                         "endpoints": [list(map(str, p)) for p in ends]}
                     for e, ends in sorted(segments.items())},
        "rank": max(map(len, incidences.values())),
        "max_point_degree": 2,
    }
    return points, record


def split_embedding(labels, edges, splits):
    """Check oriented facial walks for comparator A's connected split graph."""
    blocks = {(v, w): v+str(i) for v in labels
              for i, block in enumerate(splits[v]) for w in block}
    split_edges = [(v+"0", v+"1") for v in labels]
    split_edges.extend((blocks[v, w], blocks[w, v]) for v, w in edges)
    faces = [face.split() for face in ("00 01 40 21 20", "00 20 31 30 01",
             "01 30 41 40", "10 11 41 30 31", "10 31 20 21 11", "11 21 40 41")]
    darts = Counter((u, v) for face in faces for u, v in zip(face, face[1:]+face[:1]))
    require(darts == Counter(dart for edge in split_edges for dart in (edge, edge[::-1])),
            "the split embedding does not use each oriented edge once")
    rotations = {v+str(i): {} for v in labels for i in range(2)}
    for face in faces:
        for i, v in enumerate(face):
            rotations[v][face[i-1]] = face[(i+1) % len(face)]
    for rotation in rotations.values():
        start = next(iter(rotation))
        current = rotation[start]
        size = 1
        while current != start and size < len(rotation):
            current = rotation[current]
            size += 1
        require(current == start and size == len(rotation), "a split vertex has a disconnected link")
    require(len(rotations)-len(split_edges)+len(faces) == 2, "the split embedding is not spherical")
    return faces


def comparator(old_edges, old_adjacency):
    labels = "01234"
    edges = set(combinations(labels, 2)) - {tuple("01")}
    blocks = [("2", "34"), ("3", "24"), ("03", "14"), ("04", "12"), ("02", "13")]
    splits = {v: tuple(map(frozenset, group)) for v, group in zip(labels, blocks)}
    lines = {"0": (15, 12, -10), "1": (6, 1, -2), "2": (1, 1, -1),
             "3": (1, 0, 0), "4": (0, 1, 0)}
    points, result = geometry(labels, edges, splits, lines, (19, 10))
    order = order_on(lines, points, "4", "0123", "13")
    mapping = dict(zip(labels, "PRFEY"))
    mapped = {tuple(sorted((mapping[u], mapping[v]))) for u, v in edges}
    fresh = mapped - old_edges
    after = neighbors(old_edges | fresh, old_adjacency)
    require(order == ["34", "14", "04", "24"] and
            fresh == {tuple(e) for e in ("EP", "ER", "FP", "FR")},
            "the selected comparator or overlay changed")
    require(all(len(after[v]) == 5 for v in "EFPR"), "missing contact-budget failure")
    local_adj = neighbors(edges, labels)
    require(min(len(set(local_adj[u]) & set(local_adj[v])) for u, v in edges) == 2,
            "incorrect adjacent-edge triangle count in the comparator")
    return {**result, "order_on_4": order, "support_mapping": mapping,
            "split_graph_faces": split_embedding(labels, edges, splits),
            "reused_contacts": ["".join(e) for e in sorted(mapped & old_edges)],
            "new_contacts": ["".join(e) for e in sorted(fresh)],
            "unused_reserved_contacts": ["RS", "RW"],
            "degrees_before_and_after": {v: [len(old_adjacency[v]), len(after[v])] for v in SEAM}}


def possible_small_cores(labels, adjacency):
    """Degree test used after peeling, with anonymous names for new supports."""
    pool = sorted(set(labels) - set(SEAM)) + list("0123")
    bound = {v: 4-len(adjacency[v]) for v in labels}
    survivors = []
    tested = 0
    for count in range(5):
        for outside in combinations(pool, count):
            tested += 1
            core = set(SEAM) | set(outside)
            if all(len(set(adjacency[v]) & core) + bound[v] >= 3 for v in core & set(labels)):
                survivors.append("".join(sorted(core)))
    require(survivors == ["".join(sorted(BOUNDARY))], "unexpected candidate small core")
    return {"subsets_tested": tested, "support_sets": survivors}


def perfect_matchings(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for i, b in enumerate(vertices[1:], 1):
        for tail in perfect_matchings(vertices[1:i] + vertices[i+1:]):
            yield ((a, b), *tail)


def nine_support_witnesses(old_edges, adjacency, old_splits):
    certificates = json.loads((HERE / "boundary-certificates.json").read_text())
    expected = {m for m in perfect_matchings(MATCHED) if old_edges.isdisjoint(m)}
    results = {}
    for certificate in certificates:
        matching = tuple(tuple(e) for e in certificate["new_contacts"])
        require(matching in expected, "unexpected, missing or duplicate matching")
        expected.remove(matching)
        edges, splits = retain_and_extend(old_edges, adjacency, old_splits, BOUNDARY, matching)
        lines = certificate["supports"]
        cross = verify_intersections(lines)
        contacts = {"".join(sorted(("Y", v))): cross["Y"][v] for v in "EFPR"}
        order = order_on(lines, contacts, "Y", "EFPR", "ER")
        require(order == ["EY", "RY", "FY", "PY"], "lost the second-block reversal")
        points, segments = literal_hypergraph(lines, sorted(edges), split_code(BOUNDARY, edges, splits),
                                              BOUNDARY)
        require((len(points), len(segments)) == (32, 18), "incorrect boundary lift counts")
        results[" ".join("".join(e) for e in matching)] = {
            "order": order,
            "coordinates_on_Y": {p: str(line_coordinate(lines, "Y", points[p])) for p in order},
        }
    require(not expected and len(results) == 10, "incomplete boundary certificates")
    return results


def parameters(points, poles, common, low, high):
    alpha, beta = poles
    a, d = (points["".join(sorted((common, v)))][0] / beta for v in (low, high))
    b = 1 - points[low+"Y"][1] / alpha
    c = points[high+"Z"][0] / beta
    require(0 < a < d < 1 and 0 < b < 1 and 0 < c < 1, "invalid local parameters")
    return a, d, b, c, b*(d-c)/(1-c)


def full_witnesses(labels, old_edges, adjacency, old_splits):
    edges, splits = retain_and_extend(old_edges, adjacency, old_splits, labels, [tuple("PR")])
    variants = {"full_orders_with_reversed_ratio": ADD_ON_LINES,
                "second_group_reversed": {**ADD_ON_LINES, "F": (250, -50, 9)}}
    orders = (["EY", "RY", "PY", "FY"], ["EY", "RY", "FY", "PY"])
    result = {}
    for (name, lines), expected in zip(variants.items(), orders):
        points, record = geometry(labels, edges, splits, lines, (59, 32))
        order_y = order_on(lines, points, "Y", "EFPR", "ER")
        order_z = order_on(lines, points, "Z", "GHQS", "GS")
        require(order_y == expected and order_z == ["GZ", "SZ", "QZ", "HZ"],
                "unexpected full seam order")
        require(set(edges) - old_edges == {("P", "R")} and {"RS", "RW", "RY"} <=
                {"".join(edge) for edge in edges}, "missing a reserved contact")
        require(max(map(len, neighbors(edges, labels).values())) == 4,
                "the witness exceeds the support cap")
        cross = verify_intersections(lines)
        poles = {i: (cross["Y"][i][1], cross["Z"][i][0]) for i in ("X", "W")}
        a_l, d_l, b_l, c_l, xi_l = parameters(points, poles["X"], "X", "P", "Q")
        a_r, d_r, b_r, c_r, xi_r = parameters(points, poles["W"], "W", "R", "S")
        f = Fraction
        anchors = tuple(points[p][0] / poles[i][1] for p, i in
                        (("AX", "X"), ("BX", "X"), ("CW", "W"), ("DW", "W")))
        left_low, left_high, right_low, right_high = anchors
        require(anchors == (f(1, 4), f(2, 3), f(1, 5), f(3, 4))
                and left_low < a_l < d_l < left_high and a_r < right_low < right_high < d_r
                and b_l < b_r and d_l < d_r,
                "the local anchor assumptions did not survive")
        require(poles == {"X": (1, 1), "W": (f(6, 5), f(4, 15))}
                and xi_l == f(2, 5) and xi_r == f(9, 100)
                and xi_l > a_l > a_r > xi_r and c_l < c_r,
                "the fixed-frame comparison did not reverse")
        result[name] = {**record, "Y_order": order_y, "Z_order": order_z,
                        "poles": {i: list(map(str, value)) for i, value in poles.items()},
                        "anchors": dict(zip(("AX", "BX", "CW", "DW"), map(str, anchors))),
                        "local_parameters": {
                            "columns": ["a", "d", "b", "c", "Xi"],
                            "left": list(map(str, (a_l, d_l, b_l, c_l, xi_l))),
                            "right": list(map(str, (a_r, d_r, b_r, c_r, xi_r)))},
                        "new_contact": "PR"}
    return result


def main():
    labels, edges, adjacency, splits = read_fixture()
    results = {
        "five_support_comparator": comparator(edges, adjacency),
        "degree_test_after_peeling": possible_small_cores(labels, adjacency),
        "nine_support_boundary": nine_support_witnesses(edges, adjacency, splits),
        "sixteen_support_augmentation": full_witnesses(labels, edges, adjacency, splits),
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
