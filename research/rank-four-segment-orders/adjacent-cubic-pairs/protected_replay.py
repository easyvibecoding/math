"""A fixed retained layout with a protected polygon and a realizable full carrier."""

from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
pair = runpy.run_path(str(HERE / "replay.py"))
literal, line = pair["literal"], pair["line"]
orientation = pair["cubic"]["orientation"]
FRAME, SPOKES, RIM_ANCHORS = "JKLM", "EFGH", "bcef"
CORNERS = ((-8, -7), (7, -5), (6, 8), (-6, 6))
SIDES = tuple(zip(CORNERS, CORNERS[1:]+CORNERS[:1], strict=True))
ATTACHMENT_PARAMETERS = (-1, 2, -1, 2)


def extra_incidence():
    edge = pair["edge"]
    edges, blocks, _ = pair["structure"]()
    for k, (frame, spoke, neighbour) in enumerate(zip(FRAME, SPOKES, RIM_ANCHORS, strict=True)):
        left = FRAME[(k-1)%4]
        right = FRAME[(k+1)%4]
        following_spoke = SPOKES[(k+1)%4]
        edges.update((edge(frame, right), edge(frame, spoke), edge(spoke, following_spoke), edge(spoke, neighbour)))
        blocks[frame] = (left+right, spoke)
        blocks[spoke] = (frame+SPOKES[(k-1)%4]+following_spoke+neighbour,)
        (row,) = blocks[neighbour]
        blocks[neighbour] = (tuple(row)+(spoke,),)
    adjacency = pair["neighbors"](edges, pair["LABELS"]+FRAME+SPOKES)
    if any(len(row) not in (3, 4) for row in adjacency.values()):
        raise ValueError("degree budget changed")
    if any({edge(a, b), edge(a, c), edge(b, c)} <= edges for a, b, c in combinations(adjacency, 3)):
        raise ValueError("the extended carrier must be triangle-free")
    for size in range(3):
        for cut in combinations(adjacency, size):
            seen = set(cut)
            todo = [min(set(adjacency)-seen)]
            while todo:
                k = todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(set(adjacency[k])-seen)
            if len(seen) != len(adjacency):
                raise ValueError(f"carrier disconnected under {cut}")
    return edges, blocks, {k: len(row) for k, row in adjacency.items()}


def extend_frame(record, edges, blocks, full):
    supports = record["supports"].copy()
    if full:
        supports.update(record["new_supports"])
    old = {j: tuple(map(F, row)) for j, row in supports.items()}
    lines = old | {tag: line(a, b) for tag, (a, b) in zip(FRAME, SIDES, strict=True)}
    pair["verify_intersections"](lines)
    for tag, (a, b), t in zip(SPOKES, SIDES, ATTACHMENT_PARAMETERS, strict=True):
        point = pair["plus_scaled"](a, t, pair["diff"](b, a))
        for slope in range(1, 200):
            new = line(point, pair["plus_scaled"](point, 1, (1, F(slope, 11))))
            try:
                pair["verify_intersections"](lines | {tag: new})
            except ValueError:
                continue
            lines[tag] = new
            break
        else:
            raise ValueError("unable to choose a generic free spoke")
    allowed = set(lines)
    retained = {e for e in edges if set(e) <= allowed}
    kept_blocks = {j: tuple(set(row) & allowed for row in rows) for j, rows in blocks.items() if j in allowed}
    geometry = literal(lines, retained, kept_blocks)
    expect = record["full" if full else "reduced"]
    for i, j in retained:
        mark = i+j
        if mark in expect["points"] and geometry["points"][mark] != expect["points"][mark]:
            raise ValueError("the frame moved an old marked contact")
    return geometry


def check_barrier(drawing):
    points = {j: tuple(map(F, xy)) for j, xy in drawing["points"].items()}
    roots, paired = pair["ROOTS"], pair["ATTACH"]
    marked = [root+paired[i] for k, root in enumerate(roots) for i in (2*k, 2*k+1)]
    for p in CORNERS:
        index = CORNERS.index(p)
        if orientation(p, CORNERS[(index+1)%4], CORNERS[(index+2)%4]) <= 0:
            raise ValueError("the frame is not strictly convex in the named order")
    minimum = min(orientation(a, b, points[p]) for a, b in SIDES for p in marked)
    if minimum <= 0:
        raise ValueError("a direction mark lies outside the strict frame interior")
    for i, (a, b) in enumerate(SIDES):
        tag = FRAME[i]
        row = drawing["segments"][tag+"0"]["vertices"]
        left, right = FRAME[(i-1)%4], FRAME[(i+1)%4]
        left_mark, right_mark = sorted((tag, left)), sorted((tag, right))
        protected = {points["".join(left_mark)], points["".join(right_mark)]}
        if protected != {a,b} or not {"".join(left_mark), "".join(right_mark)} <= set(row):
            raise ValueError("incorrect shared corner or protected block in the literal lift")
    return {"inside_marks": marked, "least_oriented_side_value": str(minimum)}


def main():
    records = json.loads((HERE / "results.json").read_text())
    edges, blocks, degrees = extra_incidence()
    reduced = extend_frame(records["fixed_negative"], edges, blocks, False)
    full = extend_frame(records["positive"], edges, blocks, True)
    checked = pair["read_back"](reduced, full)
    output = {"degrees": degrees, "edges": sorted(map("".join, edges)),
              "blocks": {i: ["".join(sorted(g)) for g in row] for i, row in blocks.items()},
              "corners": CORNERS, "outside_parameters": ATTACHMENT_PARAMETERS, **check_barrier(reduced),
              "fixed_negative": reduced, "moved_full": full, "point_segment_pairs": checked}
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
