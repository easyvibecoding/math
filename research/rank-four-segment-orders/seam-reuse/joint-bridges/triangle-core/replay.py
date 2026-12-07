"""Exact certificates for the triangle attachments and the projective chart test."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from replay import (geometry, line_coordinate, neighbors, read_fixture, require,
                    retain_and_extend, verify_intersections)
from verify import split_options
from carriers import blocks_for_digit


PORTS = "EFGH"
NEW = "UVT"
EXAMPLE_ALLOCATION = "EG"
EXAMPLE_CODE = (0, 1, 1)
ORDERS = (("EY", "RY", "PY", "FY"), ("GZ", "SZ", "QZ", "HZ"))
BRIDGES = (("P", "R"), ("Q", "S"))
TRIANGLE = frozenset(combinations(sorted(NEW), 2))
BRANCH_PATHS = ("ABCD", "AH", "AXP", "YED", "YFGH", "YP", "RWD", "RSZH", "RP")
REFERENCES = ("XY", "XZ", "WY", "WZ", "QY", "SY")


def load(path):
    return json.loads(path.read_text())


def base():
    labels, edges, adjacency, splits = read_fixture()
    edges, splits = retain_and_extend(edges, adjacency, splits, labels, BRIDGES)
    return labels, edges, splits


def cases(old):
    labels, edges, splits = old
    result = {}
    for subset in combinations(PORTS, 2):
        double = "".join(subset)
        singles = [v for v in PORTS if v not in double]
        assignment = dict(zip((*double, *singles), "UUVT"))
        graft = {tuple(sorted((u, v))) for u, v in assignment.items()} | TRIANGLE
        augmented = edges | graft
        rows = {**splits}
        for v, w in assignment.items():
            rows[v] = tuple(block | {w} if len(block) == 1 else block for block in rows[v])
            require({block - {w} for block in rows[v]} == set(splits[v]), "changed an old split")
        adjacency = neighbors(augmented, labels+NEW)
        degree = {v: len(row) for v, row in adjacency.items()}
        require((len(augmented), degree["U"], degree["V"], degree["T"]) == (35, 4, 3, 3),
                "the triangle's contact counts changed")
        require(max(degree.values()) == 4 and all(degree[v] == 4 for v in PORTS),
                "old port capacity changed")
        result[double] = (assignment, augmented, rows, adjacency)
    return result


def bare_isomorphisms(source, target):
    """Refine degrees jointly, then check all color-preserving bijections."""
    graph = {(side, v): [(side, w) for w in row]
             for side, adjacency in enumerate((source, target)) for v, row in adjacency.items()}
    colors = {v: len(row) for v, row in graph.items()}
    while True:
        signatures = {v: (colors[v], tuple(sorted(colors[w] for w in row)))
                      for v, row in graph.items()}
        palette = {s: i for i, s in enumerate(sorted(set(signatures.values())))}
        refined = {v: palette[s] for v, s in signatures.items()}
        stable = len(palette) == len(set(colors.values()))
        colors = refined
        if stable:
            break
    left = {v: colors[0, v] for v in source}
    right = {v: colors[1, v] for v in target}
    if Counter(left.values()) != Counter(right.values()):
        return
    groups = [(tuple(v for v in sorted(left) if left[v] == c),
               tuple(v for v in sorted(right) if right[v] == c)) for c in sorted(set(left.values()))]
    for images in product(*(permutations(group) for _, group in groups)):
        mapping = {v: w for (part, _), image in zip(groups, images) for v, w in zip(part, image)}
        if all({mapping[w] for w in source[v]} == set(target[mapping[v]]) for v in source):
            yield mapping


def symmetry_audit(models):
    failures = []
    for i, j in combinations_with_replacement(models, 2):
        _, _, old_i, adj_i = models[i]
        _, _, old_j, adj_j = models[j]
        for mapping in bare_isomorphisms(adj_i, adj_j):
            if i == j and all(u == v for u, v in mapping.items()):
                continue
            require({mapping[v] for v in NEW} == set(NEW), "an isomorphism mixes old and new labels")
            differences = [v for v in sorted(old_i) if
                           {frozenset(mapping[w] for w in b) for b in old_i[v]} !=
                           set(old_j[mapping[v]])]
            require(differences, "two different canonical carriers share their old splits")
            failures.append({"from": i, "to": j, "permutation": mapping,
                             "old_split_mismatches": differences})
    require({(r["from"], r["to"]) for r in failures} ==
            {("EF", "GH"), ("EG", "FH"), ("EH", "EH"), ("FG", "FG")} and len(failures) == 4,
            "unexpected bare symmetry classes")
    return failures


def point_table(payload):
    return {key: tuple(map(Fraction, xy)) for key, xy in payload.items()}


def incidence_table(literal):
    return {name: frozenset(row["vertices"]) for name, row in literal["segments"].items()}


def endpoints(lines, points, incidence):
    return {name: (ordered[0], ordered[-1]) for name, marks in incidence.items()
            for ordered in [sorted((points[v] for v in marks),
                                   key=lambda p: line_coordinate(lines, name[0], p))]}


def check_literal(points, segment_endpoints, incidence, expected):
    """Test exact closed-segment membership independently of the old lift."""
    require((len(points), len(segment_endpoints)) == expected and
            len(set(points.values())) == len(points), "wrong point or segment count")
    require(len({tuple(sorted(ext)) for ext in segment_endpoints.values()}) == len(incidence),
            "coincident segments")
    degrees = Counter()
    for name, ((x0, y0), (x1, y1)) in segment_endpoints.items():
        dx, dy = x1-x0, y1-y0
        d2 = dx*dx+dy*dy
        require(d2 > 0, "degenerate segment")
        found = {p for p, (x, y) in points.items() if
                 dx*(y-y0) == dy*(x-x0) and 0 <= dx*(x-x0)+dy*(y-y0) <= d2}
        require(found == incidence[name] and 2 <= len(found) <= 4,
                f"incorrect literal incidence on {name}")
        degrees.update(found)
    require(degrees == dict.fromkeys(points, 2) and max(map(len, incidence.values())) == 4,
            "the hypergraph rank or point degrees changed")


def packed(points, seg, marks, lines=None):
    result = {"points": {p: list(map(str, xy)) for p, xy in points.items()},
              "segments": {name: {"vertices": sorted(marks[name]),
                                  "endpoints": [list(map(str, xy)) for xy in ends]}
                           for name, ends in seg.items()}}
    if lines is not None:
        result["supports"] = lines
    return result


def preserve_old_labels(incidence, original, new_supports=NEW):
    """Identify each extended old segment by its original incident vertex set."""
    old_vertices = set(original["points"])
    old_names = {verts: name for name, verts in incidence_table(original).items()}
    result = {}
    for name, marks in incidence.items():
        target = name if name[0] in new_supports else old_names[marks & old_vertices]
        require(target not in result, "an old segment was identified twice")
        result[target] = marks
    require(set(old_names.values()) <= set(result), "an old segment was lost")
    return result


def keep_original_points(old, original, model, lines, code, new_supports=NEW):
    _, edges, blocks, adjacency = model
    partitions = {**blocks,
                  **{v: blocks_for_digit(adjacency[v], d) for v, d in zip(new_supports, code, strict=True)}}
    labels = old[0]+new_supports
    segments = 2*len(labels)
    points, record = geometry(labels, edges, partitions, lines, (len(edges)+segments, segments))
    for p, xy in point_table(original["points"]).items():
        require(p[-1] in "01" or xy == points[p], "moved an old designated intersection")
        points[p] = xy
    return points, preserve_old_labels(incidence_table(record), original, new_supports), partitions


def release(points, incidence, free):
    points = dict(points)
    incidence = dict(incidence)
    for v in free:
        gaps = {v+"0", v+"1"}
        incidence[v] = (incidence.pop(v+"0") | incidence.pop(v+"1")) - gaps
        for p in gaps:
            del points[p]
    return points, incidence


def triangle_witnesses(old, models, original):
    certificates = load(HERE / "triangle-certificates.json")
    require(set(certificates) == set(models), "an attachment allocation is missing")
    coverage, example = {}, None
    for double, rows in certificates.items():
        model = models[double]
        valid_rows = {}
        for coefficients in rows:
            require(len(coefficients) == 3, "wrong number of new supports")
            require(all(len(row) == 3 and any(row[:2]) and all(type(n) is int for n in row)
                        for row in coefficients), "invalid integer coefficients")
            lines = {**original["supports"], **dict(zip(NEW, coefficients))}
            allowed = split_options(lines, verify_intersections(lines), model[3], labels=NEW)
            for code in product(*allowed):
                valid_rows.setdefault(code, lines)
        require(set(valid_rows) == set(product(range(3), repeat=3)), "a full split lacks a witness")
        full = {code: keep_original_points(old, original, model, lines, code)
                for code, lines in valid_rows.items()}
        by_free = Counter()
        for requested in product(range(4), repeat=3):
            free = [v for v, digit in zip(NEW, requested) if digit == 3]
            code = tuple(default if digit == 3 else digit for digit, default in zip(requested, EXAMPLE_CODE))
            points, membership, partitions = full[code]
            if free:
                points, membership = release(points, membership, free)
            lines = valid_rows[code]
            seg = endpoints(lines, points, membership)
            k = len(free)
            check_literal(points, seg, membership, (73-2*k, 38-k))
            by_free[k] += 1
            if double == EXAMPLE_ALLOCATION and requested in {EXAMPLE_CODE, (3, 3, 3)}:
                detail = {"allocation": double, "code": requested, "ports": model[0],
                          "marks_per_line": {v: len(ns) for v, ns in model[3].items()},
                          "partition": {v: ["".join(sorted(b)) for b in partitions[v]]
                                        for v in partitions if v not in free},
                          "unsplit": free, **packed(points, seg, membership, lines)}
                if example is None:
                    example = {}
                example["all_split" if not free else "triangle_unsplit"] = detail
        coverage[double] = {"layouts": len(rows), "by_number_of_unsplit_rows": dict(sorted(by_free.items()))}
    require(example is not None and len(example) == 2, "the original incidence examples are missing")
    return coverage, example


def seam_state(points, refs=None, slope=None):
    r, p, s, q = points["RY"][1], points["PY"][1], points["SZ"][0], points["QZ"][0]
    px, qx = points["PX"], points["QX"]
    t, w = points["PQ"][0], points["RS"][0]
    state = {"Y_full_order": sorted(ORDERS[0], key=lambda key: points[key][1]),
             "Z_full_order": sorted(ORDERS[1], key=lambda key: points[key][0]),
             "p_r_q_s": list(map(str, (p, r, q, s))), "both_lower_marks_positive": r > 0 and s > 0,
             "left_sign_tests": [px[0] > 0, px[0] < qx[0], qx[1] > 0, qx[1] < px[1]],
             "positive_left_window": 0 < px[0] < qx[0] and 0 < qx[1] < px[1],
             "right_coordinates": list(map(str, (points["RW"][0], points["SW"][1]))),
             "joint_crossing_order": t < w < 0,
             "x_PQ_x_RS": list(map(str, (t, w))),
             "opposite_side_products": [px[0]*points["RW"][0] < 0, qx[1]*points["SW"][1] < 0]}
    if refs is not None:
        state.update({"S_slope": str(slope), "R_at_0_minus_S_at_0": str(r-refs["SY"][1])})
    return state


def rechart_control(old):
    case = load(HERE.parent / "marker-blockers" / "guard-certificates.json")["left_QX_height_negative"]
    points, record = geometry(*old, case, (60, 32))
    marks = incidence_table(record)
    old_seg = {name: tuple(tuple(map(Fraction, xy)) for xy in row["endpoints"])
               for name, row in record["segments"].items()}
    crossing = verify_intersections(case)
    refs = {word: crossing[word[0]][word[1]] for word in REFERENCES}
    h = lambda xy: 40*(xy[0]+xy[1])-1
    require(h((0, 0)) == -1 and min(map(h, (*points.values(), *refs.values()))) == 1,
            "the chart separation is not an exact certificate")
    require(all(h(point) >= 1 for ends in old_seg.values() for point in ends), "an endpoint crosses infinity")
    transform = lambda xy: tuple(-z/h(xy) for z in xy)
    changed = {p: transform(xy) for p, xy in points.items()}
    segments = {name: tuple(map(transform, ends)) for name, ends in old_seg.items()}
    projected_lines = {v: (a+40*c, b+40*c, c) for v, (a, b, c) in case.items()}
    projected_refs = {word: transform(xy) for word, xy in refs.items()}
    for word, (x, y) in projected_refs.items():
        require(all(a*x+b*y+c == 0 for a, b, c in (projected_lines[v] for v in word)),
                "lost a protected intersection")
    check_literal(changed, segments, marks, (60, 32))
    before, after = (seam_state(at, reference, Fraction(-lines["S"][0], lines["S"][1]))
                     for at, reference, lines in ((points, refs, case), (changed, projected_refs, projected_lines)))
    require(all(before[k] == after[k] == list(v) for k, v in zip(("Y_full_order", "Z_full_order"), ORDERS)),
            "rechart lost a directed within-block order")
    require(before["both_lower_marks_positive"] and not after["both_lower_marks_positive"]
            and changed["RY"][1] < 0 and changed["SZ"][0] < 0, "both axis signs did not flip")
    require(before["right_coordinates"] == ["-1/50", "1/20"] and
            after["right_coordinates"] == ["1/70", "-1/100"]
            and before["opposite_side_products"] == after["opposite_side_products"] == [True, True]
            and not before["positive_left_window"] and not after["positive_left_window"],
            "orientation or the joint guards changed unexpectedly")
    return {"denominator": [40, 40, -1], "h_at_O": -1, "minimum_h": 1,
            "reference_h": {key: str(h(xy)) for key, xy in refs.items()},
            "before": before, "after": after,
            "transformed": packed(changed, segments, marks, projected_lines)}


def no_rechart(points):
    weights = dict(zip(("PQ", "PY", "QZ"), (Fraction(10, 63), Fraction(35, 63), Fraction(18, 63))))
    require(sum(weights.values()) == 1 and min(weights.values()) > 0 and
            all(sum(weights[p]*points[p][i] for p in weights) == 0 for i in range(2)),
            "incorrect convex combination for O")
    return {"convex_weights": {p: str(w) for p, w in weights.items()},
            "three_marked_points": {p: list(map(str, points[p])) for p in weights},
            "affine_separator_exists": False}


def main():
    old = base()
    models = cases(old)
    original = load(HERE.parent / "results.json")["both_bridges_with_positive_left"]
    original_points = point_table(original["points"])
    coverage, example = triangle_witnesses(old, models, original)
    require(all(tuple(sorted((u, v))) in old[1] for path in BRANCH_PATHS
                for u, v in zip(path, path[1:])), "a nonplanarity edge is missing")
    print(json.dumps({"coverage": coverage, "examples": example, "bare_symmetry_audit": symmetry_audit(models),
                      "planarity": {"split_planar": False, "subdivision_paths": BRANCH_PATHS},
                      "chart_with_separator": rechart_control(old),
                      "chart_without_separator": no_rechart(original_points),
                      "common_old_chart": seam_state(original_points)}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
