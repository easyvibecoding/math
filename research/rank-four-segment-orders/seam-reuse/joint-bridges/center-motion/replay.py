"""Certify literal segment incidences throughout a rational family."""

import importlib.util
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, zip_longest
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "triangle_geometry", HERE.parent / "triangle-core" / "replay.py"
)
tri = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tri)

MOVING = "PQRSX"
LEFT = ("EY", "RY", "PY", "FY")
RIGHT = ("GZ", "SZ", "QZ", "HZ")
CROSSING = F(20, 21)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def constant(value):
    return (F(value),)


def add(a, b):
    coefficients = [x + y for x, y in zip_longest(a, b, fillvalue=F(0))]
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def scale(a, factor):
    return constant(0) if factor == 0 else tuple(factor * x for x in a)


def multiply(a, b):
    result = constant(0)
    for i, coefficient in enumerate(a):
        result = add(result, (F(0),) * i + scale(b, coefficient))
    return result


def subtract(a, b):
    return add(a, scale(b, -1))


def evaluate(poly, t):
    value = F(0)
    for coefficient in reversed(poly):
        value = value * t + coefficient
    return value


def bernstein(poly):
    degree = len(poly) - 1
    return tuple(
        sum(poly[k] * F(comb(i, k), comb(degree, k)) for k in range(i + 1))
        for i in range(degree + 1)
    )


def bisect(row):
    """Return the Bernstein coefficients on the two closed halves."""
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((a + b) / 2 for a, b in zip(row, row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


class IntervalChecks:
    def __init__(self):
        self.leaves_by_depth = Counter()
        self.checks_by_kind = Counter()
        self.maximum_degree = 0
        self.minimum_bernstein = None

    def cover(self, polynomials, label):
        """Prove that some listed polynomial is positive at each parameter."""
        self.checks_by_kind[label[0]] += 1
        self.maximum_degree = max(self.maximum_degree, *(len(p) - 1 for p in polynomials))
        pending = [(tuple(bernstein(p) for p in polynomials), 0)]
        while pending:
            rows, depth = pending.pop()
            lower = max(min(row) for row in rows)
            if lower > 0:
                self.leaves_by_depth[depth] += 1
                if self.minimum_bernstein is None or lower < self.minimum_bernstein:
                    self.minimum_bernstein = lower
                continue
            require(depth < 12 and max(row[0] for row in rows) > 0
                    and max(row[-1] for row in rows) > 0,
                    f"cannot certify {label} at depth {depth}")
            halves = [bisect(row) for row in rows]
            pending.extend((tuple(branch), depth + 1) for branch in zip(*halves))

    def report(self):
        return {
            "checks": dict(self.checks_by_kind),
            "positive_leaves_by_depth": dict(sorted(self.leaves_by_depth.items())),
            "maximum_polynomial_degree": self.maximum_degree,
            "minimum_selected_bernstein_coefficient": str(self.minimum_bernstein),
        }


def moving_lines(original):
    slopes_and_intercepts = {
        "P": ((F(2),), (F(1, 5), -F(1, 50))),
        "Q": ((F(1), F(4, 5)), (-F(1, 4), -F(23, 160))),
        "R": ((F(3),), (F(1, 10), -F(1, 50))),
        "S": ((F(1, 2),), (-F(1, 10), F(1, 200))),
        "X": ((-F(1), F(21, 20)), (F(1), -F(3, 10))),
    }
    lines = {v: tuple(map(constant, row)) for v, row in original.items()}
    for v, (slope, intercept) in slopes_and_intercepts.items():
        lines[v] = slope, constant(-1), intercept
    return lines


def cross(first, second):
    a, b, c = first
    d, e, f = second
    return (
        subtract(multiply(b, f), multiply(c, e)),
        subtract(multiply(c, d), multiply(a, f)),
        subtract(multiply(a, e), multiply(b, d)),
    )


def point_on_line(line, point):
    value = constant(0)
    for coefficient, coordinate in zip(line, point, strict=True):
        value = add(value, multiply(coefficient, coordinate))
    return value


def difference(a, b, axis):
    """Positive-denominator numerator of coordinate(a)-coordinate(b)."""
    return subtract(multiply(a[axis], b[2]), multiply(b[axis], a[2]))


def affine_mix(a, b, weight):
    return (
        *(add(scale(multiply(a[i], b[2]), 1 - weight),
              scale(multiply(b[i], a[2]), weight)) for i in range(2)),
        multiply(a[2], b[2]),
    )


def support_axis(support):
    return int(support == "Y")


def parameterize(original, lines, membership, checks):
    base = tri.point_table(original["points"])
    marks = {v for v in base if v[-1] not in "01"}
    points = {}
    for v in sorted(marks):
        homogeneous = cross(*(lines[support] for support in v))
        if evaluate(homogeneous[2], F(0)) < 0:
            homogeneous = tuple(scale(value, -1) for value in homogeneous)
        checks.cover((homogeneous[2],), ("marked_denominator", v))
        points[v] = homogeneous

    for support in lines:
        axis = support_axis(support)
        blocks = [membership[support + i] & marks for i in "01"]
        earlier, later = sorted(blocks, key=lambda block: min(base[p][axis] for p in block))
        a = max(earlier, key=lambda p: base[p][axis])
        b = min(later, key=lambda p: base[p][axis])
        lo, hi = base[a][axis], base[b][axis]
        for label in (support + "0", support + "1"):
            weight = (base[label][axis] - lo) / (hi - lo)
            require(0 < weight < 1, f"{label} is outside its original gap")
            points[label] = affine_mix(points[a], points[b], weight)
    require(set(points) == set(base), "point labels changed")
    return points, marks


def verify_all_incidences(original, lines, points, marks, membership, checks):
    base = tri.point_table(original["points"])
    orders = {}
    for v in lines:
        axis = support_axis(v)
        coefficient = lines[v][1-axis]
        if evaluate(coefficient, F(0)) < 0:
            coefficient = scale(coefficient, -1)
        checks.cover((coefficient,), ("line_projection", v))
        labels = {p for p in marks if v in p} | {v + "0", v + "1"}
        ordering = sorted(labels, key=lambda p: base[p][axis])
        orders[v] = ordering
        for a, b in zip(ordering, ordering[1:]):
            checks.cover((difference(points[b], points[a], axis),), ("order", v, a, b))

    for a, b in combinations(points, 2):
        dx = difference(points[a], points[b], 0)
        dy = difference(points[a], points[b], 1)
        checks.cover((dx, scale(dx, -1), dy, scale(dy, -1)), ("separation", a, b))

    for name, allowed in membership.items():
        support = name[0]
        axis = support_axis(support)
        ordered = [v for v in orders[support] if v in allowed]
        require(set(ordered) == allowed and len(ordered) >= 2, f"invalid block on {name}")
        lo, hi = points[ordered[0]], points[ordered[-1]]
        for v, point in points.items():
            side = point_on_line(lines[support], point)
            if v in allowed:
                require(side == (0,), f"{v} does not remain on {name}")
                continue
            checks.cover((
                side, scale(side, -1), difference(lo, point, axis), difference(point, hi, axis),
            ), ("nonincidence", name, v))
    degrees = Counter(v for allowed in membership.values() for v in allowed)
    require(len(set(membership.values())) == len(membership)
            and max(map(len, membership.values())) == 4
            and degrees == dict.fromkeys(points, 2), "invalid rank or vertex degrees")
    return orders


def point_at(coordinates, t):
    x, y, d = (evaluate(poly, t) for poly in coordinates)
    require(d > 0, "nonpositive point denominator")
    return x/d, y/d


def verify_boundary(points, checks):
    guard = {
        "p_positive": points["PY"][1],
        "q_positive": points["QZ"][0],
        "x_PX_positive": points["PX"][0],
        "x_QX_above_x_PX": difference(points["QX"], points["PX"], 0),
        "y_QX_positive": points["QX"][1],
        "r_positive": points["RY"][1],
        "s_positive": points["SZ"][0],
        "x_PQ_below_x_RS": difference(points["RS"], points["PQ"], 0),
        "x_RS_negative": scale(points["RS"][0], -1),
        "x_RW_negative": scale(points["RW"][0], -1),
        "y_SW_negative": scale(points["SW"][1], -1),
    }
    for name, polynomial in guard.items():
        checks.cover((polynomial,), ("guard", name))
    p, q = points["PX"], points["QX"]
    gap_denominator = multiply(p[2], q[2])
    require(difference(p, q, 1) == multiply(gap_denominator, (F(43, 120), -F(301, 800))),
            "unexpected height gap")
    require(point_at(points["RW"], F(0)) != point_at(points["RW"], F(1)),
            "the proposed path fixes RW")
    for t, expected_gap in ((F(0), F(43, 120)), (CROSSING, F(0)), (F(1), -F(43, 2400))):
        px, qx = point_at(p, t), point_at(q, t)
        require((px[0], qx[0], px[1] - qx[1]) == (F(4, 15), F(5, 8), expected_gap),
                f"wrong height boundary at {t}")


def determinant(a, b, c):
    x, y = a
    return (b[0] - x) * (c[1] - y) - (b[1] - y) * (c[0] - x)


def verify_old_endpoints(positive, negative, get_layout):
    a, b = tri.point_table(positive["points"]), tri.point_table(negative["points"])
    original_incidence = tri.incidence_table(positive)
    require(set(a) == set(b) and tri.incidence_table(negative) == original_incidence,
            "different labelled hypergraphs")
    values = []
    for item, points in ((positive, a), (negative, b)):
        hulls = tri.endpoints(item["supports"], points, original_incidence)
        for label, endpoints in hulls.items():
            stored = {tuple(map(F, xy)) for xy in item["segments"][label]["endpoints"]}
            require(set(endpoints) == stored, f"the archived endpoint {label} is not its contact hull")
        tri.check_literal(points, hulls, original_incidence, (76, 40))
        px, qx = points["PX"], points["QX"]
        require(points["PY"][1] > 0 and points["QZ"][0] > 0 and 0 < px[0] < qx[0]
                and qx[1] < px[1] and (qx[1] > 0 if item is positive else qx[1] < 0),
                "the archived strong left test changed")
        for ids in (LEFT, RIGHT):
            axis = int(ids == LEFT)
            coords = [points[v][axis] for v in ids]
            require(all(x < y for x, y in zip(coords, coords[1:])), "shared order changed")
        for first, second, third in (("QZ", "SZ", "QS"), ("GZ", "HZ", "GH")):
            require(determinant(points[first], points[second], points[third]) != 0,
                    "an endpoint contact triangle is flat")
        for contact, supports in (("QS", {"Q", "S"}), ("SZ", {"S", "Z"}),
                                  ("QZ", {"Q", "Z"}), ("QX", {"Q", "X"}), ("GH", {"G", "H"}),
                                  ("GZ", {"G", "Z"}), ("HZ", {"H", "Z"})):
            observed = {name[0] for name, row in original_incidence.items() if contact in row}
            require(observed == supports, f"incorrect contact-triangle hypothesis for {contact}")
        area_qx = determinant(points["GZ"], points["HZ"], points["QX"])
        area_gh = determinant(points["GZ"], points["HZ"], points["GH"])
        values.append({"QX": str(area_qx), "GH": str(area_gh), "product": str(area_qx*area_gh)})
    require(F(values[0]["product"]) > 0 > F(values[1]["product"]), "the endpoints have the same side relation")
    require(a == get_layout(F(0))[0], "the path changed its starting point coordinates")
    return {
        "determinants": values,
        "same_support_equations": [v for v in positive["supports"]
                                   if positive["supports"][v] == negative["supports"][v]],
        "same_point_coordinates": [v for v in a if a[v] == b[v]],
        "same_endpoint_segments": [v for v in positive["segments"]
                                   if positive["segments"][v] == negative["segments"][v]],
    }


def verify_pivot(positive, old_pivot):
    points = tri.point_table(positive["points"])
    a, b = points["RW"]
    intercept = -F(1, 40)
    slope = (b - intercept) / a
    p_slope = F(2)
    pr = (points["PY"][1] - intercept) / (slope - p_slope)
    require(slope == F(old_pivot["new_slope"]) == -F(19, 2)
            and pr == F(old_pivot["x_PR"]) == -F(9, 460)
            and points["PX"][0] > points["PY"][0] == 0,
            "the fixed-anchor negative control changed")
    return {"R_slope": str(slope), "x_PR": str(pr), "violated_requirement": "x(PR) > x(PY) = 0"}


def verify_fixed_neighbors(positive):
    def x_position(label):
        a, b, c = positive["supports"][label]
        return -F(c, a), -F(b, a)

    first_gap = subtract(x_position("P"), x_position("A"))
    last_gap = subtract(x_position("B"), x_position("Q"))
    centre_gap = subtract(x_position("Q"), x_position("P"))
    require(first_gap[1] > 0 and last_gap[1] < 0 and centre_gap[1] > 0,
            "the horizontal-section comparison changed")
    lower = -first_gap[0] / first_gap[1]
    upper = -last_gap[0] / last_gap[1]
    reversed_upper = -centre_gap[0] / centre_gap[1]
    require((lower, upper, reversed_upper) == (F(276, 395), F(409, 984), -F(7, 10))
            and lower > upper > reversed_upper, "fixed-neighbor obstruction changed")
    return {"forward_height_gt": str(lower), "forward_height_lt": str(upper),
            "reverse_height_gt": str(upper), "reverse_height_lt": str(reversed_upper)}


def main():
    previous = tri.load(HERE.parent / "four-cycle" / "results.json")
    positive = previous["scenarios"]["positive"]["examples"]["all_split"]
    negative = previous["scenarios"]["lower_qx"]["examples"]["all_split"]
    for scenario in ("positive", "lower_qx"):
        counts = previous["scenarios"][scenario]["by_number_of_unsplit_rows"]
        require(counts == {"0": 81, "1": 108, "2": 54, "3": 12, "4": 1},
                f"unexpected archived coverage for {scenario}")
    membership = tri.incidence_table(positive)
    lines = moving_lines(positive["supports"])
    checks = IntervalChecks()
    points, marks = parameterize(positive, lines, membership, checks)
    orders = verify_all_incidences(positive, lines, points, marks, membership, checks)
    verify_boundary(points, checks)

    def get_layout(t):
        numeric_points = {v: point_at(p, t) for v, p in points.items()}
        numeric_lines = {v: [evaluate(poly, t) for poly in row] for v, row in lines.items()}
        hulls = tri.endpoints(numeric_lines, numeric_points, membership)
        return numeric_points, numeric_lines, hulls

    endpoint_controls = verify_old_endpoints(positive, negative, get_layout)
    pivot = verify_pivot(positive, previous["pivot_audit"]["R_pivot_about_RW"])
    examples, central_points = {}, {}
    for t in (F(0), CROSSING, F(1)):
        numeric_points, numeric_lines, hulls = get_layout(t)
        tri.check_literal(numeric_points, hulls, membership, (76, 40))
        central_points[str(t)] = {v: list(map(str, numeric_points[v])) for v in (
            "PX", "QX", "PY", "RY", "QZ", "SZ", "PQ", "RS", "RW", "SW"
        )}
        if t:
            record = tri.packed(numeric_points, hulls, membership)
            record["supports"] = {v: list(map(str, row)) for v, row in numeric_lines.items()}
            examples[str(t)] = record

    numeric_points, _, _ = get_layout(F(1, 3))
    require(numeric_points["FY"][0] == 0 and numeric_points["FY"][1] == F(9, 10)
            and point_on_line(lines["X"], points["FY"]) != (0,)
            and evaluate(point_on_line(lines["X"], points["FY"]), F(1, 3)) == 0
            and numeric_points["AX"][0] > 0,
            "an unmarked collinearity control changed")
    print(json.dumps({
        "parameter_interval": ["0", "1"],
        "crossing_parameter": str(CROSSING),
        "moving_supports": list(MOVING),
        "fixed_supports": sorted(set(lines) - set(MOVING)),
        "preserved_orders": orders,
        "path_checks": checks.report(),
        "central_points": central_points,
        "old_endpoint_controls": endpoint_controls,
        "fixed_pivot_control": pivot,
        "fixed_neighbor_control": verify_fixed_neighbors(positive),
        "unmarked_incidence_control": {"parameter": "1/3", "point": "FY", "support": "X",
                                       "location": "before AX and outside both X segments"},
        "rational_witnesses": examples,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
