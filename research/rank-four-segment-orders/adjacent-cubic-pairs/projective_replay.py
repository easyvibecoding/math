"""Separate preserving the old affine segments from preserving their incidence."""

from fractions import Fraction as F
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
pair = runpy.run_path(str(HERE / "replay.py"))
edges, blocks, _ = pair["structure"]()
removed = set("PQ")
reduced_edges = {edge for edge in edges if not set(edge) & removed}
old_blocks = {i: tuple(set(g)-removed for g in row) for i, row in blocks.items() if i not in removed}


def run(original, u, v, expected):
    old = {i: tuple(map(F, row)) for i, row in original["supports"].items()}
    points = {name: tuple(map(F, point)) for name, point in original["reduced"]["points"].items()}

    def denom(point):
        return 1+u*point[0]+v*point[1]

    if any(not denom(p) for p in points.values()):
        raise ValueError("the chart sends an old mark to infinity")
    new = {i: (a-u*c, b-v*c, c) for i, (a, b, c) in old.items()}
    crossings = pair["verify_intersections"](new)
    for i, j in reduced_edges:
        xy = points[i+j]
        if crossings[i][j] != tuple(x/denom(xy) for x in xy):
            raise ValueError("a true old contact does not transform projectively")
    cut_segments = []
    for name, data in original["reduced"]["segments"].items():
        a, b = (tuple(map(F, xy)) for xy in data["endpoints"])
        if denom(a)*denom(b) < 0:
            cut_segments.append(name)

    roots = pair["ROOTS"]
    ports = pair["ATTACH"]
    starts = [crossings[root][ports[2*k]] for k, root in enumerate(roots)]
    seconds = [crossings[root][ports[2*k+1]] for k, root in enumerate(roots)]
    directions = [pair["diff"](b, a) for a, b in zip(starts, seconds, strict=True)]

    def spec(index):
        origin = crossings[roots[index]][roots[index+1]]

        def window(j):
            return pair["Window"](lower=next((p-o)/d for p, o, d in zip(
                starts[j], origin, directions[j], strict=True) if d))

        return pair["specification"](origin, *directions[index:index+2],
                                     window(index), window(index+1), "mutual")

    answer = pair["solve"](new, spec(0), spec(2))
    if (answer["point"] is not None) != expected:
        raise ValueError("the exact chart check disagrees with its declared outcome")
    reduced = pair["literal"](new, reduced_edges, old_blocks)
    record = {
        "denominator_coefficients": list(map(str, (1, u, v))),
        "positive_old_marks": sum(denom(p)>0 for p in points.values()),
        "negative_old_marks": sum(denom(p)<0 for p in points.values()),
        "old_segments_crossed_by_pole": sorted(cut_segments),
        "supports": {tag: list(map(str, h)) for tag, h in new.items()},
        "branches_checked": answer["branches_checked"],
        "reduced": reduced,
    }
    if expected:
        full = pair["literal"](new | answer["lines"], edges, blocks)
        if any(full["points"][i+j] != reduced["points"][i+j] for i, j in reduced_edges):
            raise ValueError("a retained true contact moved during insertion")
        record["full"] = full
        record["mutual_mark"] = list(map(str, answer["point"]))
        record["new_supports"] = {i: list(map(str, h)) for i, h in answer["lines"].items()}
        record["point_segment_pairs_read_back"] = pair["read_back"](reduced, full)
    else:
        record["point_segment_pairs_read_back"] = pair["read_back"](reduced)
    return record


def main():
    raw = json.loads((HERE / "results.json").read_text())["fixed_negative"]
    L = max(abs(F(x))+abs(F(y)) for x, y in raw["reduced"]["points"].values())
    small = 1/(2*(1+L))
    safe = [run(raw, sign*small, -sign*small, False) for sign in (1, -1)]
    if any(r["negative_old_marks"] or r["old_segments_crossed_by_pole"] for r in safe):
        raise ValueError("a positive denominator control crossed the pole")
    moved = run(raw, F(0), F(8, 3), True)
    if not moved["positive_old_marks"] or not moved["negative_old_marks"] or not moved["old_segments_crossed_by_pole"]:
        raise ValueError("the positive incidence-only example must cut old segments")
    print(json.dumps({"incidence_only": moved, "positive_chart_controls": safe}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
