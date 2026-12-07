"""Independently verify positive integer-line certificates and coverage."""

import argparse
import json
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

from carriers import (EDGES, FRAME, LABELS, LEFT_PRIVATE, RIGHT_PRIVATE, apply_action,
                      blocks_for_digit, isomorphisms, neighbors, orbit_actions)

CERTIFICATES = Path(__file__).with_name("certificates.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def full_lines(payload):
    require(len(payload) == 5, "a certificate needs five private lines")
    for row in payload:
        require(len(row) == 3 and all(type(x) is int for x in row) and any(row[:2]),
                "invalid integer line")
    return {**FRAME, **dict(zip(LEFT_PRIVATE+RIGHT_PRIVATE, map(tuple, payload)))}


def verify_intersections(lines):
    by_line = {i: {} for i in lines}
    for i, j in combinations(lines, 2):
        a, b, c = lines[i]
        d, e, f = lines[j]
        denominator = a*e-b*d
        require(denominator, f"parallel supports {i},{j}")
        point = (Fraction(b*f-c*e, denominator), Fraction(c*d-a*f, denominator))
        by_line[i][j] = by_line[j][i] = point
    for label, crossings in by_line.items():
        require(len(set(crossings.values())) == len(crossings),
                f"concurrent triple on {label}")
    return by_line


def line_coordinate(lines, support, point):
    return point[0] if lines[support][1] else point[1]


def point_at(line, value):
    a, b, c = line
    if b:
        return value, (-a*value-c)/b
    return Fraction(-c, a), value


def split_options(lines, by_line, adjacency, labels=LABELS):
    options = []
    for i in labels:
        adjacent = adjacency[i]
        order = sorted(adjacent, key=lambda j: line_coordinate(lines, i, by_line[i][j]))
        local = []
        for digit in range(3):
            first, second = blocks_for_digit(adjacent, digit)
            if set(order[:len(first)]) == first or set(order[:len(second)]) == second:
                local.append(digit)
        require(len(local) == (2 if len(adjacent) == 3 else 1), "incorrect split coverage")
        options.append(local)
    return options


def literal_hypergraph(lines, edges, code, labels=LABELS):
    """Build a witness in the original point-on-segment model."""
    require(len(code) == len(labels) and set(lines) == set(labels), "incorrect support set")
    adjacent = neighbors(edges, labels)
    crossing = verify_intersections(lines)
    points = {a+b: crossing[a][b] for a, b in edges}
    segments, intended = {}, {}
    for i, digit in zip(labels, code):
        groups = [tuple("".join(sorted((i, j))) for j in block)
                  for block in blocks_for_digit(adjacent[i], digit)]
        coords = [sorted(line_coordinate(lines, i, points[p]) for p in group)
                  for group in groups]
        if coords[0][0] > coords[1][0]:
            coords = coords[::-1]
        lower, upper = coords[0][-1], coords[1][0]
        require(lower < upper, f"nonseparated blocks on {i}")
        values = {line_coordinate(lines, i, p) for p in crossing[i].values()}
        aux = []
        offset = (upper-lower)/2
        while len(aux) < 2:
            if lower + offset not in values:
                aux.append(lower + offset)
            offset /= 2
        fresh = (i+"0", i+"1")
        points.update({name: point_at(lines[i], t) for name, t in zip(fresh, aux)})
        for block, group in enumerate(groups):
            address = i+str(block)
            marks = set(group) | set(fresh)
            locations = [line_coordinate(lines, i, points[p]) for p in marks]
            a, b = point_at(lines[i], min(locations)), point_at(lines[i], max(locations))
            require(a != b, "degenerate encoded segment")
            segments[address] = tuple(sorted((a, b)))
            intended[address] = marks

    require(len(set(points.values())) == len(points), "coincident encoded points")
    require(len(set(segments.values())) == len(segments), "coincident encoded segments")
    degrees = {p: 0 for p in points}
    for key, (a, b) in segments.items():
        dx, dy = b[0]-a[0], b[1]-a[1]
        actual = {label for label, (x, y) in points.items()
                  if dx*(y-a[1]) == dy*(x-a[0])
                  and min(a[0], b[0]) <= x <= max(a[0], b[0])
                  and min(a[1], b[1]) <= y <= max(a[1], b[1])}
        require(actual == intended[key], f"incorrect literal incidence at {key}")
        require(2 <= len(actual) <= 4, f"invalid segment rank at {key}")
        for p in actual:
            degrees[p] += 1
    require(set(degrees.values()) == {2}, "invalid point degree")
    return points, segments


def verify_case(case, record, all_literal=False):
    edges = EDGES[case]
    adjacent = neighbors(edges)
    actions = orbit_actions(edges)
    all_codes = set(product(range(3), repeat=len(LABELS)))
    orbit_reps = {min(apply_action(code, act) for _, act in actions) for code in all_codes}
    proofs = {}
    source_layouts = []
    literal_layouts = 0
    for index, payload in enumerate(record["layouts"]):
        lines = full_lines(payload)
        source_layouts.append(lines)
        intersections = verify_intersections(lines)
        choices = split_options(lines, intersections, adjacent)
        for code in product(*choices):
            for rename, action in actions:
                image = apply_action(code, action)
                proofs.setdefault(image, (index, rename))
        # Test the original encoding once per distinct geometry as well.
        if not all_literal:
            probe_code = tuple(options[0] for options in choices)
            points, segments = literal_hypergraph(lines, edges, probe_code)
            require((len(points), len(segments)) == (30, 16), "incorrect lifting counts")
            literal_layouts += 1

    missing = all_codes - proofs.keys()
    require(not missing, f"{case}: missing {len(missing)} labelled prescriptions")

    if all_literal:
        for code in sorted(orbit_reps):
            i, rename = proofs[code]
            lines = {v: source_layouts[i][u] for u, v in rename.items()}
            points, segments = literal_hypergraph(lines, edges, code)
            require((len(points), len(segments)) == (30, 16), "incorrect lifting counts")
            literal_layouts += 1

    def same_block(i, a, b, code):
        return any({a, b} <= block for block in blocks_for_digit(adjacent[i], code[LABELS.index(i)]))

    obstruct_flatten = [code for code in sorted(all_codes) if not same_block("Y", "X", "P", code)
                        and not same_block("Z", "U", "S", code)]
    require(len(obstruct_flatten) == 2916, "wrong flattening boundary count")
    summary = {"automorphisms": len(actions), "labelled_prescriptions": len(all_codes),
               "orbits": len(orbit_reps), "exact_geometry_certificates": len(source_layouts),
               "literal_hypergraph_checks": literal_layouts,
               "two_unchanged_corner_conditions_fail": len(obstruct_flatten),
               "example_with_both_failures": "".join(map(str, obstruct_flatten[0]))}
    return summary, proofs, source_layouts


def chosen_geometry(case, code, proofs, layouts):
    require(len(code) == len(LABELS) and all(c in "012" for c in code), "invalid prescription")
    digits = tuple(map(int, code))
    index, move = proofs[digits]
    lines = {v: layouts[index][i] for i, v in move.items()}
    points, segments = literal_hypergraph(lines, EDGES[case], digits)
    return {"case": case, "prescription": code, "lines": lines,
            "points": {p: list(map(str, row)) for p, row in points.items()},
            "segments": {e: [list(map(str, a)), list(map(str, b))] for e, (a, b) in segments.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=list(EDGES))
    parser.add_argument("--witness", metavar="DIGITS")
    parser.add_argument("--all-literal", action="store_true")
    parser.add_argument("--certificates", type=Path, default=CERTIFICATES)
    args = parser.parse_args()
    raw = args.certificates.read_bytes()
    data = json.loads(raw)
    require(set(data) == set(EDGES), "certificate carrier set mismatch")
    require(not isomorphisms(EDGES["XZ"], EDGES["YZ"]), "the carriers must differ")
    if args.witness is not None:
        require(args.case is not None, "specify --case with --witness")
        _, proofs, layouts = verify_case(args.case, data[args.case])
        print(json.dumps(chosen_geometry(args.case, args.witness, proofs, layouts), indent=2))
        return
    out = {"certificate_sha256": sha256(raw).hexdigest()}
    for case in (args.case,) if args.case else EDGES:
        out[case], _, _ = verify_case(case, data[case], args.all_literal)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
