"""Read back compiled graphs and check minimum-cover certificates."""

import json
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

from compile_incidence import compile_incidence


def input_from_lines(points, lines):
    return {"points": list(points), "lines": {f"L{i}": list(l) for i, l in enumerate(lines)}}


def four_cycle_free(line_points):
    pairs = set()
    for support in line_points.values():
        for pair in combinations(sorted(support), 2):
            if pair in pairs:
                return False
            pairs.add(pair)
    return True


def check_graph(source):
    compiled = compile_incidence(source)
    points, lines = source["points"], source["lines"]
    graph = compiled["graph"]
    edges = set(graph["edges"])
    out_points, out_lines = set(graph["points"]), set(graph["lines"])
    assert len(edges) == len(graph["edges"])
    assert len(out_points) == len(graph["points"]) and len(out_lines) == len(graph["lines"])
    line_points = {l: set() for l in out_lines}
    for p, l in edges:
        assert p in out_points and l in out_lines
        line_points[l].add(p)

    missing, expected_residual = 0, set()
    old_support = {l: set(support) for l, support in lines.items()}
    for p, l in product(points, lines):
        present = p in old_support[l]
        assert ((("original", p), ("original", l)) in edges) == present
        if not present:
            missing += 1
            if not any(p in support and old_support[l] & support for support in old_support.values()):
                expected_residual.add((p, l))
            assert any(
                ("original", p) in support and line_points["original", l] & support
                for support in line_points.values()
            )

    residual = set(compiled["residual_pairs"])
    assert compiled["missing_pairs"] == missing and residual == expected_residual
    assert len(residual) == len(compiled["residual_pairs"])
    cover_points, cover_lines = map(set, (compiled["cover"]["points"], compiled["cover"]["lines"]))
    matching = compiled["matching"]
    assert cover_points <= set(points) and cover_lines <= lines.keys()
    assert all(p in cover_points or l in cover_lines for p, l in residual)
    assert set(matching) <= residual
    assert len({p for p, _ in matching}) == len(matching) == len({l for _, l in matching})
    assert len(matching) == len(cover_points) + len(cover_lines)

    r, tau = len(residual), len(matching)
    vertices = len(out_points) + len(out_lines)
    assert vertices == len(points) + len(lines) + r + tau
    assert len(edges) == sum(map(len, lines.values())) + 2 * r + tau
    assert not four_cycle_free(old_support) or four_cycle_free(line_points)
    if points and lines:
        assert all(line_points.values())
        reached = {("original", points[0])}
        while True:
            next_reached = reached.union(*(support for support in line_points.values() if reached & support))
            if reached == next_reached:
                break
            reached = next_reached
        assert reached == out_points
    return {
        "original_vertices": len(points) + len(lines),
        "original_edges": sum(map(len, lines.values())),
        "missing_pairs": missing,
        "residual_pairs": r,
        "centers": tau,
        "added_vertices": r + tau,
        "added_edges": 2 * r + tau,
    }


def matching_incidence(n):
    return {"points": [f"p{i}" for i in range(n)], "lines": {f"L{i}": [f"p{i}"] for i in range(n)}}


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def check_integer_lift():
    source = {
        "points": ["A", "B", "C", "D"],
        "lines": {"l1": ["A"], "l2": ["A"], "M": ["B", "C"], "N": ["B", "D"]},
    }
    checked = check_graph(source)
    compiled = compile_incidence(source)
    graph = compiled["graph"]
    assert compiled["cover"] == {"points": ["A"], "lines": ["l1", "l2"]}
    point = {
        ("original", "A"): (0, 0, 1), ("original", "B"): (1, 1, 1),
        ("original", "C"): (2, 1, 1), ("original", "D"): (1, 2, 1),
        ("column_center", "l1"): (0, -4, 1), ("column_center", "l2"): (-4, 0, 1),
    }
    normal = {
        ("original", "l1"): (1, 0, 0), ("original", "l2"): (0, 1, 0),
        ("original", "M"): (0, 1, -1), ("original", "N"): (1, 0, -1),
        ("row_center", "A"): (1, -4, 0),
    }
    for leaf in graph["points"]:
        if leaf[0] == "row_leaf":
            _, p, l = leaf
            point[leaf] = cross(normal["row_center", p], normal["original", l])
    for leaf in graph["lines"]:
        if leaf[0] == "column_leaf":
            _, p, l = leaf
            normal[leaf] = cross(point["original", p], point["column_center", l])
    # Certify exact point-line incidence before taking the faithful shear.
    assert set(point) == set(graph["points"]) and set(normal) == set(graph["lines"])
    for vectors in (point, normal):
        assert all(any(v) for v in vectors.values())
        assert all(any(cross(u, v)) for u, v in combinations(vectors.values(), 2))
    edges = set(graph["edges"])
    for p, l in product(point, normal):
        assert (sum(a * b for a, b in zip(point[p], normal[l])) == 0) == ((p, l) in edges)
    return checked


def main():
    research = Path(__file__).resolve().parents[1]
    quadratic = json.loads((research / "orthogonal-realization-spaces/quadratic-field-graph.json").read_text())
    field_examples = run_path(str(research / "hermitian-orthogonality/verify_field_examples.py"))
    cases = {
        "quadratic_field": input_from_lines(quadratic["point_labels"], quadratic["lines"]),
        "mobius_kantor": input_from_lines(field_examples["MACLANE_POINTS"], field_examples["MACLANE_LINES"]),
        "open_fano": input_from_lines(field_examples["FANO_POINTS"], field_examples["FANO_OPEN_LINES"]),
        "isolated_incidences_20": matching_incidence(20),
    }
    report = {name: check_graph(source) for name, source in cases.items()}
    for name, expected in [
        ("quadratic_field", (76, 0, 0)), ("mobius_kantor", (40, 0, 0)),
        ("open_fano", (29, 1, 1)), ("isolated_incidences_20", (380, 380, 20)),
    ]:
        assert tuple(report[name][key] for key in ("missing_pairs", "residual_pairs", "centers")) == expected
    report["mixed_integer_lift"] = check_integer_lift()
    pairs = list(product(("a", "b", "c"), ("x", "y", "z")))
    for mask in range(1 << len(pairs)):
        source = {"points": ["a", "b", "c"], "lines": {"x": [], "y": [], "z": []}}
        for i, (p, l) in enumerate(pairs):
            if mask & (1 << i):
                source["lines"][l].append(p)
        check_graph(source)
    report["exhaustive_incidence_tables_3_by_3"] = 1 << len(pairs)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
