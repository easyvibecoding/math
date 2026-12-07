"""Literal closed-segment incidence, with exact rational read-back and QF_NRA."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations


def validate_incidence(edges):
    if not edges:
        raise ValueError("the incidence table is empty")
    rows = tuple(frozenset(row) for row in edges.values())
    if len(set(rows)) != len(rows):
        raise ValueError("two hyperedges have the same mark set")
    degrees = Counter(v for row in rows for v in row)
    if max(map(len, rows)) > 4 or max(degrees.values(), default=0) > 2:
        raise ValueError("rank four or point-degree two exceeded")
    return set(degrees)


def audit_drawing(edges, points, segments):
    """Verify every required and forbidden incidence without using Z3."""
    required = validate_incidence(edges)
    if set(points) != required or set(segments) != set(edges):
        raise ValueError("geometry and incidence labels disagree")
    if len(set(points.values())) != len(points):
        raise ValueError("two point labels coincide")
    if len({frozenset(line) for line in segments.values()}) != len(segments):
        raise ValueError("two segment labels coincide")
    for edge, (a, b) in segments.items():
        ax, ay = a
        bx, by = b
        inside = {v for v, (x, y) in points.items()
                  if (bx-ax)*(y-ay) == (by-ay)*(x-ax)
                  and min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by)}
        if inside != set(edges[edge]):
            raise ValueError(f"literal incidence mismatch for {edge}: {sorted(inside ^ set(edges[edge]))}")
    return {"points": len(points), "segments": len(segments), "point_segment_pairs": len(points)*len(segments)}


def coordinates(record):
    points = {v: tuple(map(F, p)) for v, p in record["points"].items()}
    segments = {e: tuple(tuple(map(F, p)) for p in data["endpoints"])
                for e, data in record["segments"].items()}
    edges = {e: tuple(data["vertices"]) for e, data in record["segments"].items()}
    return edges, points, segments


def pack(edges, points, segments):
    counts = audit_drawing(edges, points, segments)
    return {"counts": counts, "points": {v: list(map(str, p)) for v, p in points.items()},
            "segments": {e: {"endpoints": [list(map(str, p)) for p in segments[e]],
                             "vertices": sorted(marks)} for e, marks in edges.items()}}


def formula(edges, fixed_points=None, fixed_segments=None, *, timeout_ms=6000, hull=False):
    """All reals are existential, with optional fixed vertices and segments.

    With hull=True, eliminate endpoints on free hyperedges of size at least two.
    Their collinear incident points define the hull. A forbidden point is outside
    that hull exactly when it belongs to none of the incident-point pair segments.
    """
    import z3

    vertices = validate_incidence(edges)
    fixed_points = {} if fixed_points is None else fixed_points
    fixed_segments = {} if fixed_segments is None else fixed_segments
    if not (fixed_points.keys() <= vertices and fixed_segments.keys() <= edges.keys()):
        raise ValueError("fixed geometry refers to an unknown label")
    if timeout_ms <= 0:
        raise ValueError("a positive per-case timeout is required")
    solver = z3.SolverFor("QF_NRA")
    solver.set(timeout=timeout_ms, random_seed=0)

    def point(name, fixed=None):
        if fixed is None:
            return z3.Real(f"{name}_x"), z3.Real(f"{name}_y")
        return tuple(z3.RealVal(str(F(x))) for x in fixed)

    def same(a, b):
        return z3.And(a[0] == b[0], a[1] == b[1])

    def cross(p, a, b):
        return (p[0]-a[0])*(b[1]-a[1]) - (p[1]-a[1])*(b[0]-a[0])

    def on(p, a, b):
        dot = (p[0]-a[0])*(p[0]-b[0]) + (p[1]-a[1])*(p[1]-b[1])
        return z3.And(cross(p, a, b) == 0, dot <= 0)

    points = {v: point(f"p{i}", fixed_points.get(v)) for i, v in enumerate(sorted(vertices))}
    for p, q in combinations(points.values(), 2):
        solver.add(z3.Not(same(p, q)))
    segments = {}
    for i, (e, row) in enumerate(sorted(edges.items())):
        marks = tuple(sorted(row))
        if hull and len(marks) >= 2 and e not in fixed_segments:
            first, second = (points[v] for v in marks[:2])
            for v in marks[2:]:
                solver.add(cross(points[v], first, second) == 0)
            for v in sorted(vertices - set(marks)):
                for a, b in combinations(marks, 2):
                    solver.add(z3.Not(on(points[v], points[a], points[b])))
            continue
        fixed = fixed_segments.get(e, (None, None))
        a, b = segments[e] = point(f"e{i}a", fixed[0]), point(f"e{i}b", fixed[1])
        for v, p in points.items():
            solver.add(on(p, a, b) if v in marks else z3.Not(on(p, a, b)))
    for (a, b), (c, d) in combinations(segments.values(), 2):
        solver.add(z3.Not(z3.Or(z3.And(same(a, c), same(b, d)), z3.And(same(a, d), same(b, c)))))
    # Distinct incidence sets prevent any two solved hulls, or a hull and a
    # solved segment, from coinciding, because their labelled memberships differ.
    return solver, points, segments
