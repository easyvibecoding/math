"""Compile finite point-line incidences into a bipartite orthogonality graph."""

import argparse
import json
from collections import deque
from pathlib import Path


def incidence_data(source):
    if not isinstance(source, dict) or set(source) != {"points", "lines"}:
        raise ValueError("expected a points list and a lines object")
    points, lines = source["points"], source["lines"]
    if not isinstance(points, list) or not all(isinstance(p, str) for p in points):
        raise ValueError("points must be a list of string labels")
    if len(set(points)) != len(points):
        raise ValueError("point labels must be unique")
    if not isinstance(lines, dict) or not all(isinstance(l, str) for l in lines):
        raise ValueError("lines must map string labels to point lists")
    point_labels = set(points)
    for line, support in lines.items():
        if (not isinstance(support, list)
                or not all(isinstance(p, str) and p in point_labels for p in support)):
            raise ValueError(f"line {line!r} must list known point labels")
        if len(set(support)) != len(support):
            raise ValueError(f"line {line!r} contains a repeated incidence")
    return sorted(points), {line: sorted(lines[line]) for line in sorted(lines)}


def augment_matching(root, residual, row_match, column_match):
    queue = deque([root])
    seen_rows = {root}
    previous = {}
    while queue:
        point = queue.popleft()
        for line in residual[point]:
            if line in previous or row_match.get(point) == line:
                continue
            previous[line] = point
            if line not in column_match:
                # Walk back along the alternating path and flip its edges.
                while line is not None:
                    point = previous[line]
                    old_line = row_match.get(point)
                    row_match[point] = line
                    column_match[line] = point
                    line = old_line
                return
            matched_point = column_match[line]
            if matched_point not in seen_rows:
                seen_rows.add(matched_point)
                queue.append(matched_point)


def matching_and_cover(residual):
    row_match, column_match = {}, {}
    for point in residual:
        augment_matching(point, residual, row_match, column_match)

    # Kőnig's construction takes the complement of the reached points and
    # the reached lines under alternating reachability from unmatched points.
    reached_points = set(residual) - row_match.keys()
    reached_lines = set()
    queue = deque(sorted(reached_points))
    while queue:
        point = queue.popleft()
        for line in residual[point]:
            if line in reached_lines or row_match.get(point) == line:
                continue
            reached_lines.add(line)
            matched_point = column_match[line]
            if matched_point not in reached_points:
                reached_points.add(matched_point)
                queue.append(matched_point)
    return row_match, set(residual) - reached_points, reached_lines


def compile_incidence(source):
    points, lines = incidence_data(source)
    point_lines = {p: [] for p in points}
    for line, support in lines.items():
        for p in support:
            point_lines[p].append(line)
    residual = {}
    for p in points:
        reached = set(point_lines[p])
        for middle_line in point_lines[p]:
            for middle_point in lines[middle_line]:
                reached.update(point_lines[middle_point])
        residual[p] = sorted(lines.keys() - reached)

    matching, rows, columns = matching_and_cover(residual)
    out_points = [("original", p) for p in points]
    out_lines = [("original", l) for l in lines]
    edges = [(("original", p), ("original", l)) for l, support in lines.items() for p in support]
    for p in sorted(rows):
        center = ("row_center", p)
        out_lines.append(center)
        edges.append((("original", p), center))
    for l in sorted(columns):
        center = ("column_center", l)
        out_points.append(center)
        edges.append((center, ("original", l)))

    pairs = [(p, l) for p in points for l in residual[p]]
    for p, l in pairs:
        if p in rows:
            leaf = ("row_leaf", p, l)
            out_points.append(leaf)
            edges.extend(((leaf, ("row_center", p)), (leaf, ("original", l))))
        else:
            leaf = ("column_leaf", p, l)
            out_lines.append(leaf)
            edges.extend(((("column_center", l), leaf), (("original", p), leaf)))

    return {
        "missing_pairs": len(points) * len(lines) - sum(map(len, lines.values())),
        "residual_pairs": pairs,
        "cover": {"points": sorted(rows), "lines": sorted(columns)},
        "matching": sorted(matching.items()),
        "graph": {"points": out_points, "lines": out_lines, "edges": edges},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("incidences", type=Path, help="JSON containing points and lines")
    args = parser.parse_args()
    try:
        source = json.loads(args.incidences.read_text(encoding="utf-8"))
        data = compile_incidence(source)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
