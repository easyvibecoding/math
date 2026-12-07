"""Exact fixed-anchor linear peeling and point--segment replay."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import json
import runpy

previous = runpy.run_path(str(Path(__file__).with_name("multi-smoothing-replay.py")))
side = previous["side"]
line = previous["line"]
canonical = previous["canonical"]
complete_literal = previous["complete_literal"]
find_paths = previous["find_paths"]
path_rows = previous["path_rows"]
require = previous["require"]


def reduce_rows(rows):
    """Return pivot rows and their exact combinations of the input rows."""
    n_rows, n_cols = len(rows), len(rows[0])
    matrix = [list(row) + [F(i == j) for j in range(n_rows)]
              for i, row in enumerate(rows)]
    pivots = {}
    rank = 0
    for col in range(n_cols):
        pivot = next((i for i in range(rank, n_rows) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = matrix[rank][col]
        matrix[rank] = [value / scale for value in matrix[rank]]
        for i, row in enumerate(matrix):
            if i != rank and row[col]:
                matrix[i] = [a - row[col] * b for a, b in zip(row, matrix[rank])]
        pivots[col] = rank
        rank += 1
    return {col: (matrix[i][:n_cols], matrix[i][n_cols:])
            for col, i in pivots.items()}


def row_expansion(row, pivots, n_rows):
    """Expand a row in the original rows, or return None outside their span."""
    rest = list(row)
    result = [F(0)] * n_rows
    for col, (pivot, weights) in pivots.items():
        scale = rest[col]
        rest = [a - scale * b for a, b in zip(rest, pivot)]
        result = [a + scale * b for a, b in zip(result, weights)]
    return None if any(rest) else result


def kernel_direction(pivots, rows_to_separate, n_cols):
    free_columns = sorted(set(range(n_cols)) - pivots.keys())
    count = len(free_columns)
    require(count > 0, "a nonempty release step needs a null vector")
    for parameter in range(1, 2 + len(rows_to_separate) * (count - 1)):
        vector = [F(0)] * n_cols
        for power, index in enumerate(free_columns):
            vector[index] = F(parameter ** power)
        for column, (row, _) in pivots.items():
            vector[column] = -sum(a * b for a, b in zip(row, vector))
        if all(sum(a * b for a, b in zip(row, vector)) for row in rows_to_separate):
            return vector
    raise ValueError("finite polynomial avoidance failed")


def peel(class_supports, fixed, edge_positions):
    """A sequence of affine perturbations or an exact row-span obstruction."""
    index = {v: 2 * i for i, v in enumerate(class_supports)}
    n_cols = 2 * len(index)
    slopes, anchors = {}, {}
    for edge, position in edge_positions.items():
        slope = [F(0)] * n_cols
        anchor = [F(0)] * n_cols
        for v, sign in zip(edge, (1, -1)):
            if v == fixed:
                continue
            k = index[v]
            slope[k] = F(sign)
            anchor[k] = sign * position
            anchor[k + 1] = F(sign)
        slopes[edge], anchors[edge] = slope, anchor
    active = sorted(edge_positions)
    steps = []
    while active:
        rows = [anchors[edge] for edge in active]
        pivots = reduce_rows(rows)
        weights = {edge: row_expansion(slopes[edge], pivots, len(active))
                   for edge in active}
        release = [edge for edge in active if weights[edge] is None]
        if not release:
            for edge in active:
                rebuilt = [sum(a * b for a, b in zip(weights[edge], col))
                           for col in zip(*rows)]
                require(rebuilt == slopes[edge], "false row-span certificate")
            norm_bound = max(sum(map(abs, vector)) for vector in weights.values())
            return steps, (active, weights, 1 / norm_bound)
        vector = kernel_direction(pivots, [slopes[edge] for edge in release], n_cols)
        require(all(not sum(a * b for a, b in zip(row, vector)) for row in rows),
                "an exposed edge did not pass through the shared anchor")
        steps.append((release, {v: tuple(vector[k:k+2]) for v, k in index.items()}))
        active = [edge for edge in active if edge not in release]
    return steps, None


def intersections(lines):
    cuts = [side.crossing(lines, *edge) for edge in combinations(lines, 2)]
    require(len(cuts) == len(set(cuts)), "support lines are concurrent in triples")


def point_contacts(lines, edges):
    return {"".join(edge): side.crossing(lines, *edge) for edge in edges}


def prepare(rows, deleted, old):
    old_rows, retained, virtual, _, paths, contacts = find_paths(rows, deleted)
    require(set(old_rows) == set(old), "retained lines do not match reduced carrier")
    intersections(old)
    anchors = {i: side.crossing(old, *edge) for edge, i in virtual.items()}
    complete_literal(old_rows, old, point_contacts(old, retained | virtual.keys()))
    return paths, contacts, retained, anchors


def analyze(paths, contacts, anchors, old):
    by_line = defaultdict(list)
    for v, (p, q) in paths.items():
        by_line[canonical(line(anchors[p], anchors[q]))].append(v)
    old_by_line = {canonical(eq): v for v, eq in old.items()}
    coefficients, records = {}, []
    for eq, supports in sorted(by_line.items()):
        axis = int(eq[1] == 0)
        fixed = old_by_line.get(eq)
        members = set(supports) | {fixed}
        positions = {edge: anchors[p][axis] for edge, p in contacts.items()
                     if set(edge) <= members}
        steps, obstruction = peel(supports, fixed, positions)
        for v in supports:
            coefficients[v] = (eq, axis, [layer[v] for _, layer in steps])
        if not steps and not obstruction:
            continue
        report = {"fixed_support": fixed, "projected_axis": axis,
                  "deleted_supports": supports,
                  "released": [["".join(edge) for edge in edges] for edges, _ in steps]}
        if obstruction:
            remaining, weights, bound = obstruction
            report["obstruction"] = {
                "projected_radius_lower_bound": str(bound),
                "anchors": {"".join(edge): str(positions[edge]) for edge in remaining},
                "slope_rows": {"".join(edge): {"".join(other): str(c)
                                              for other, c in zip(remaining, weights[edge]) if c}
                               for edge in remaining},
            }
        records.append(report)
    return coefficients, records


def literal_replay(rows, lines, old, contacts, retained, anchors):
    intersections(lines)
    witness = complete_literal(rows, lines, point_contacts(lines, retained | contacts.keys()))
    require(all(lines[v] == eq for v, eq in old.items()), "a retained line moved")
    require(all(side.crossing(old, *edge) == side.crossing(lines, *edge) for edge in retained),
            "a retained real contact moved")
    deviations = {edge: tuple(a - b for a, b in zip(side.crossing(lines, *edge), anchors[p]))
                  for edge, p in contacts.items()}
    return max(abs(x) for x, _ in deviations.values()), max(
        abs(d) for xy in deviations.values() for d in xy), {
        "lines": {v: list(map(str, eq)) for v, eq in lines.items()},
        "marks": {p: list(coords) for p, coords in witness["points"].items()},
        "literal_pairs_checked": witness["point_count"] * witness["segment_count"],
    }


def realize_layers(rows, deleted, old, radii, seed):
    paths, contacts, retained, anchors = prepare(rows, deleted, old)
    coefficients, records = analyze(paths, contacts, anchors, old)
    require(not any("obstruction" in report for report in records), "expected a successful peel")
    rng = Random(seed)
    n_layers = max(len(series) for _, _, series in coefficients.values())
    witnesses = []
    for radius in radii:
        for bits in range(3, 50):
            t = F(1, 2**bits)
            lines = {}
            for v, (base, axis, series) in coefficients.items():
                eq = list(base)
                for j, (slope, intercept) in enumerate(series, 1):
                    eq[axis] -= t**j * slope
                    eq[2] -= t**j * intercept
                lines[v] = tuple(eq)
            jitter = t**(n_layers + 2)
            perturbed = {v: tuple(a + rng.randint(-5, 5) * jitter for a in eq)
                         for v, eq in lines.items()}
            try:
                _, displacement, evidence = literal_replay(
                    rows, old | perturbed, old, contacts, retained, anchors)
                require(displacement < radius, "a full path did not approach its anchor")
            except ValueError:
                continue
            witnesses.append({"target_radius": str(radius), "parameter": str(t),
                              "max_coordinate_displacement": str(displacement), **evidence})
            break
        else:
            raise ValueError("a finite local positive control failed to converge")
    return {"peeling": records, "local_witnesses": witnesses}


def certify_sharp_triangle():
    rows = path_rows(("AXYB", "AYZC", "AZXD"), ("BC", "CD"))
    rows["A"] = [("X", "Y"), ("Z",)]
    rows["B"] = [("Y", "C")]
    rows["C"] = [("B", "Z"), ("D",)]
    rows["D"] = [("X", "C")]
    # y = m*x + b. The three virtual marks on A have abscissas 0, 1, 2.
    equations = {
        "A": (0, 0), "B": (F(10, 3), 0), "C": (F(-20, 3), F(20, 3)),
        "D": (F(-25, 3), F(50, 3)), "X": (1, F(1, 3)),
        "Y": (-2, F(4, 3)), "Z": (4, F(-20, 3)),
    }
    lines = {v: (F(m), F(-1), F(b)) for v, (m, b) in equations.items()}
    old = {v: lines[v] for v in "ABCD"}
    paths, contacts, retained, anchors = prepare(rows, set("XYZ"), old)
    _, records = analyze(paths, contacts, anchors, old)
    require(len(records) == 1 and not records[0]["released"]
            and len(records[0]["obstruction"]["anchors"]) == 6,
            "expected a pinned six-contact core with no releases")
    radius, _, witness = literal_replay(rows, lines, old, contacts, retained, anchors)
    require(radius == F(1, 3), "a supplied extremizer does not reach the sharp projected radius")
    return {"peeling": records, "sharp_projected_radius": str(radius), "extremizer": witness}


def multi_layer_control():
    rows = path_rows(("AWXB", "AVWC", "AKVD", "EXF", "GKH"),
                     ("BC", "DG", "EH", "FH"))
    for v in "ABCDEFGH":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    points = {"A": (0, 0, 0), "B": (3, 0, 0), "C": (-2, 2, 0),
              "D": (1, 4, 0), "E": (2, 3, 1), "F": (4, 3, 1),
              "G": (-4, -2, 2), "H": (5, -2, 2)}
    old = {v: (F(m), F(-1), F(y - m*x)) for v, (m, x, y) in points.items()}
    report = realize_layers(rows, set("VWXK"), old, (F(1, 8), F(1, 1024)), 902)
    pinned = [case for case in report["peeling"] if case["fixed_support"] == "A"]
    require(len(pinned) == 1 and pinned[0]["released"] == [["AV", "VW"], ["AW"]],
            "the anchored class should free its second support one layer later")
    return report


def two_colored_blockage():
    rows = previous["joined_retained"](("AWXYZB", "CYWZXD"))
    old = previous["axis_lines"]((("A", "B", 0, 0), ("C", "D", 1, 0)), 912)
    paths, contacts, _, anchors = prepare(rows, set("WXYZ"), old)
    _, records = analyze(paths, contacts, anchors, old)
    require(len(records) == 1 and not records[0]["released"]
            and records[0]["fixed_support"] is None and "obstruction" in records[0],
            "the two unpinned colors should both be blocked")
    return records[0]


def shared_receiver_marked_shortcut():
    rows = path_rows(("AJWXYZKB", "AYWZXD", "EJKF"), ("BE", "DF", "AE"))
    for v in "ABDEF":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    old = {"A": (F(0), F(-1), F(0)), "B": (F(3), F(-1), F(0)),
           "D": (F(-2), F(-1), F(4)), "E": (F(1), F(-1), F(-3)),
           "F": (F(4), F(-1), F(-15))}
    paths, contacts, retained, anchors = prepare(rows, set("JKWXYZ"), old)
    _, records = analyze(paths, contacts, anchors, old)
    require(any(report["fixed_support"] == "A" and "obstruction" in report
                for report in records), "the shared receiver must block localization")
    p, q, r = (side.crossing(old, *edge) for edge in ("AB", "AD", "EF"))
    eta = F(1, 2**15)
    half_a = (p[0] + eta, p[1])
    half_b = (p[0] + eta, p[1] + 3 * eta)
    middle = old | {"J": line(half_a, (r[0], r[1] - eta**2)),
                    "K": line(half_b, (r[0], r[1] + eta**2))}
    mark = side.crossing(middle, "J", "K")
    witnesses = previous["four_port_return"](
        rows, middle, {"W": "J", "X": "D", "Y": "A", "Z": "K"},
        {"W": half_a, "X": q, "Y": q, "Z": half_b}, 762, first_bits=18)
    full = {v: tuple(map(F, eq)) for v, eq in witnesses["rebuild"].items()}
    _, _, report = literal_replay(rows, full, old, contacts, retained, anchors)
    require(side.crossing(full, "J", "K") == mark, "the real shortcut mark moved")
    boundary_shift = max(abs(point - target) for edge, i in contacts.items()
                         if set(edge) & old.keys()
                         for point, target in zip(side.crossing(full, *edge), anchors[i]))
    require(boundary_shift < F(1, 1024), "retained slots were not approached")
    return {**report, "unchanged_shortcut_JK": list(map(str, mark)), "peeling": records,
            "max_boundary_shift": str(boundary_shift)}


def three_paths(rows, walks, old, radius, seed):
    deleted = set(rows) - old.keys()
    paths, contacts, retained, anchors = prepare(rows, deleted, old)
    color = {contacts[tuple(sorted(("A", walk[1])))]: walk for walk in walks}
    order = sorted(color, key=lambda p: anchors[p][0])
    first_group = {p: paths[color[p][1]] for p in order}
    require(len(set(first_group.values())) == 3, "first supports must have different pairs")
    # Follow the cyclic orientation of the first pair. Reverse the x chart
    # when the cycle traverses the three anchors in the opposite order.
    p = order[0]
    r = next(q for q in first_group[p] if q != p)
    q = next(i for i in order if i not in {p, r})
    sign = 1 if anchors[q][0] < anchors[r][0] else -1
    if sign < 0:
        p, q, r = q, r, p
    require(all(first_group[i] == tuple(sorted((i, j)))
                for i, j in ((p, r), (q, p), (r, q))), "bad cyclic normalization")
    a, b, c = (sign * anchors[i][0] for i in (p, q, r))
    require(a < b < c, "the chart must place the anchors in cyclic order")
    nominal = {p: (a + b) / 2, q: (b + 2*c) / 3, r: 2*c - a}
    templates = {first_group[p]: (F(1), -a), first_group[q]: (F(-1), b),
                 first_group[r]: (F(2), -2*c)}
    bundles = defaultdict(list)
    for v, path_pair in paths.items():
        bundles[path_pair].append(v)
    digits = previous["digit_refinement"](bundles, contacts)
    series = {}
    for v, (i, j) in paths.items():
        series[v] = [templates[i, j]]
        for height_i, height_j in digits[v]:
            slope = F(height_j - height_i) / (nominal[j] - nominal[i])
            series[v].append((slope, height_i - slope * nominal[i]))
    return flatten_boundary(rows, old, contacts, retained, anchors, series, sign, radius, seed,
                            [anchors[i][0] for i in color])


def flatten_boundary(rows, old, contacts, retained, anchors, series, sign, radius, seed,
                     axis_marks):
    rng = Random(seed)
    depth = max(map(len, series.values())) - 1
    highest_power = 3 + depth
    boundary = {e: i for e, i in contacts.items() if not set(e) <= series.keys()}
    failure = ""
    for exponent in range(3, 52):
        t = F(1, 2**exponent)
        lines = {}
        for v, coefficients in series.items():
            scaled = [sum(t**j * x for j, x in enumerate(column, 1))
                      for column in zip(*coefficients)]
            raw = (sign * scaled[0], F(-1), scaled[1])
            lines[v] = tuple(x + rng.randint(-9, 9) * t**highest_power for x in raw)
        full = old | lines
        try:
            _, _, witness = literal_replay(rows, full, old, contacts, retained, anchors)
            shift = max(abs(point - target) for edge, i in boundary.items()
                        for point, target in zip(side.crossing(full, *edge), anchors[i]))
            require(shift < radius, "the two ends of a path did not approach their virtual slot")
        except ValueError as exc:
            failure = str(exc)
            continue
        return {**witness, "target_boundary_radius": str(radius),
                "max_boundary_shift": str(shift), "refinement_depth": depth,
                "anchors_on_A": list(map(str, axis_marks))}
    raise ValueError(f"boundary lift with virtual marks {axis_marks} did not converge: {failure}")


def cyclic_three_path_controls():
    # The first pair types traverse the three paths cyclically.
    small = ("AXYB", "AYZC", "AZXD")
    large = ("AXUYVWMB", "AYZVQMRC", "AZXQURWD")
    cases = []
    for idx, positions in enumerate(permutations((0, 1, 3))):
        walks = small if idx < 3 else large
        rows = path_rows(walks, ("BC", "CD"))
        for v in "ABCD":
            rows[v] = [tuple(w for block in rows[v] for w in block)]
        old = {"A": (F(0), F(-1), F(0))}
        old |= {v: (F(m), F(-1), F(-m*x))
                for v, m, x in zip("BCD", (1, -2, 5), positions)}
        witness = three_paths(rows, walks, old, F(1, 1024), 951 + idx)
        cases.append(witness)
    return cases


def repeated_first_controls():
    rows = path_rows(("AXYB", "AYZXC", "AZD"), ("BC", "CD"))
    for v in "ABCD":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    cases = []
    for index, c in enumerate((F(-2), F(1, 2), F(3))):
        old = {"A": (F(0), F(-1), F(0)), "B": (F(1), F(-1), F(0)),
               "C": (F(-2), F(-1), F(2)), "D": (F(5), F(-1), -5*c)}
        _, contacts, retained, anchors = prepare(rows, set("XYZ"), old)
        if c < 0:
            mx, my, mz = F(2), F(1), F(1, 2)
        elif c < 1:
            mx, my, mz = F(1), F(-1), 1 + c/2
        else:
            mx, my, mz = F(2), F(1), F(-1)
        templates = {"X": [(mx, F(0))], "Y": [(my, -my)], "Z": [(mz, -mz*c)]}
        cases.append(flatten_boundary(rows, old, contacts, retained, anchors, templates,
                                      1, F(1, 1024), 670 + index, [0, 1, c]))
    return cases


def cyclic_doubly_connected_control():
    rows = path_rows(("AJWXYZB", "AYWZXKC", "AKJD"), ("BC", "CD"))
    for v in "ABCD":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    old = {"A": (F(0), F(-1), F(0)), "B": (F(1), F(-1), F(0)),
           "C": (F(-2), F(-1), F(2)), "D": (F(5), F(-1), F(-15))}
    paths, contacts, retained, anchors = prepare(rows, set("JKWXYZ"), old)
    group = set("WXYZ")
    pair_types = {paths[v] for v in group}
    require(len(pair_types) == 1, "a doubly connected group must have one pair type")
    for color in next(iter(pair_types)):
        edges = [edge for edge, label in contacts.items() if label == color]
        require(len(previous["components"](group, edges)) == 1,
                "both induced path colors must be connected")
    t = F(1, 2**16)
    middle = old | {"J": (t, F(-1), t**2), "K": (2*t, F(-1), -6*t + 3*t**2)}
    kept = point_contacts(middle, (("A", "J"), ("A", "K"), ("J", "K"),
                                    ("C", "K"), ("D", "J")))
    lifted = previous["four_port_return"](
        rows, middle, {"W": "J", "X": "K", "Y": "A", "Z": "B"},
        {"W": (F(1, 2), t/2 + t**2), "X": (F(7, 3), -4*t/3 + 3*t**2),
         "Y": (F(1), F(0)), "Z": (F(0), F(0))}, 744, first_bits=18)
    full = {v: tuple(map(F, eq)) for v, eq in lifted["rebuild"].items()}
    require(all(side.crossing(full, *name) == point for name, point in kept.items()),
            "the four-port step moved a preceding contact")
    _, _, evidence = literal_replay(rows, full, old, contacts, retained, anchors)
    shift = max(abs(point - target) for edge, index in contacts.items()
                if set(edge) & old.keys()
                for point, target in zip(side.crossing(full, *edge), anchors[index]))
    require(shift < F(1, 1024), "an outer mark left its prescribed small window")
    return {**evidence, "max_boundary_shift": str(shift), "returned_group": sorted(group),
            "unchanged_middle_marks": sorted(kept)}


def auxiliary_four(axis_marks, successor, cycle):
    order = {i: j for j, i in enumerate(sorted(range(4), key=axis_marks.__getitem__))}
    step = min(abs(a-b) for a, b in combinations(axis_marks, 2)) / 16
    source, target = next((i, successor[i]) for i in cycle
                          if abs(order[i] - order[successor[i]]) == 1)
    previous_color = {successor[i]: i for i in cycle}
    x = {i: axis_marks[i] + step for i in cycle if i != target}
    x[source] = axis_marks[source] + (step if axis_marks[source] > axis_marks[target]
                                     else -step)
    free = next(i for i in cycle if i not in {source, target})
    product = F(1)
    for i in cycle:
        if i not in {target, free}:
            product *= (x[i] - axis_marks[previous_color[i]]) / (x[i] - axis_marks[i])
    d_i = (x[free] - axis_marks[previous_color[free]]) / (x[free] - axis_marks[free])
    if d_i * product > 0:
        x[free] = axis_marks[free] - step
        d_i = (x[free] - axis_marks[previous_color[free]]) / (x[free] - axis_marks[free])
    product *= d_i
    require(product < 0, "one cycle factor must make the other factors negative")
    x[target] = (product*axis_marks[source] - axis_marks[target]) / (product - 1)
    height = {cycle[0]: F(1)}
    for i in cycle[:-1]:
        v = successor[i]
        height[v] = height[i] * (x[v] - axis_marks[i]) / (x[i] - axis_marks[i])
    off_cycle = set(range(4)) - set(cycle)
    # The leaf ranges on a line distinct from all three cycle-edge lines.
    triple_test = previous["geometry"]["det_side"]
    for i in off_cycle:
        v = successor[i]
        for divider in (2, 3):
            x[i] = axis_marks[i] + step / divider
            height[i] = height[v] * (x[i] - axis_marks[i]) / (x[v] - axis_marks[i])
            if all(triple_test((x[a], height[a]), (x[b], height[b]), (x[c], height[c]))
                   for a, b, c in combinations(range(4), 3)):
                break
        else:
            raise ValueError("off-cycle point could not avoid the cycle edges")
    require(all(height.values()), "an auxiliary height is zero")
    ordered = sorted(range(4), key=axis_marks.__getitem__)
    require(all(max(axis_marks[a], x[a]) < min(axis_marks[b], x[b])
                for a, b in zip(ordered, ordered[1:])), "color intervals overlap")
    require(all(triple_test((x[a], height[a]), (x[b], height[b]), (x[c], height[c]))
                for a, b, c in combinations(range(4), 3)), "three auxiliary points collinear")
    return {i: (x[i], height[i]) for i in range(4)}


def four_color_controls():
    types = dict(zip(combinations(range(4), 2), "UVWXYZ"))
    cases = []
    for cycle, successor in (((0, 1, 2, 3), (1, 2, 3, 0)), ((0, 1, 2), (1, 2, 0, 0))):
        walks = []
        for i, receiver in enumerate("BCDE"):
            first = types[tuple(sorted((i, successor[i])))]
            rest = "".join(name for pair, name in types.items() if i in pair and name != first)
            walks.append("A" + first + rest + receiver)
        rows = path_rows(walks, ("BC", "CD", "DE"))
        for v in "ABCDE":
            rows[v] = [tuple(w for block in rows[v] for w in block)]
        for index, axis_marks in enumerate(permutations(map(F, (-2, 0, 1, 4)))):
            for slopes in ((2, 5, 11, 29), (1, -3, 17, 37)):
                old = {"A": (F(0), F(-1), F(0))}
                old |= {v: (F(m), F(-1), -m*x)
                        for v, m, x in zip("BCDE", slopes, axis_marks)}
                try:
                    intersections(old)
                except ValueError:
                    continue
                break
            else:
                raise ValueError("failed to supply a generic retained control")
            _, contacts, retained, anchors = prepare(rows, set(types.values()), old)
            points = auxiliary_four(axis_marks, successor, cycle)
            lines = {}
            for (i, j), v in types.items():
                xi, hi = points[i]
                xj, hj = points[j]
                slope = (hj - hi) / (xj - xi)
                lines[v] = [(slope, hi - slope*xi)]
            require(all(m*axis_marks[i] + b == 0
                        for i, j in enumerate(successor)
                        for m, b in lines[types[tuple(sorted((i, j)))]]),
                    "a first type does not have its designated root")
            witness = flatten_boundary(rows, old, contacts, retained, anchors, lines,
                                       1, F(1, 1024), 2904 + index, axis_marks)
            evidence = {key: witness[key] for key in
                        ("anchors_on_A", "max_boundary_shift", "literal_pairs_checked")}
            evidence["directed_cycle_size"] = len(cycle)
            if index == 0:
                evidence["representative_full_witness"] = witness
            cases.append(evidence)
    return cases


def four_auxiliary_scope():
    counts = {3: 0, 4: 0}
    spacings = ((-2, 0, 1, 4), (0, 1, F(1001, 1000), 25), (-50, F(-1, 9), 0, 1))
    choices = [sorted(set(range(4)) - {i}) for i in range(4)]
    for successor in product(*choices):
        pairs = {tuple(sorted((i, j))) for i, j in enumerate(successor)}
        if len(pairs) != 4:
            continue
        walk = [0]
        while successor[walk[-1]] not in walk:
            walk.append(successor[walk[-1]])
        cycle = tuple(walk[walk.index(successor[walk[-1]]):])
        for spacing in spacings:
            for marks in permutations(map(F, spacing)):
                points = auxiliary_four(marks, successor, cycle)
                for i, j in enumerate(successor):
                    xi, hi = points[i]
                    xj, hj = points[j]
                    require(hi * (xj - marks[i]) == hj * (xi - marks[i]),
                            "the directed first type missed its prescribed zero")
                counts[len(cycle)] += 1
    require(counts == {3: 1728, 4: 432}, "incorrect functional-map coverage")
    return {"spacing_sets": [list(map(str, group)) for group in spacings],
            "three_cycle_with_leaf": counts[3], "four_cycle": counts[4]}


def partial_first_control():
    rows = path_rows(("AWXYZJB", "AYWZXKC", "AKJD"), ("BC", "CD"))
    for v in "ABCD":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    old = {"A": (F(0), F(-1), F(0)), "B": (F(1), F(-1), F(0)),
           "C": (F(-2), F(-1), F(2)), "D": (F(5), F(-1), F(-15))}
    paths, contacts, retained, anchors = prepare(rows, set("JKWXYZ"), old)
    group = set("WXYZ")
    p, q = paths["W"]
    require(all(paths[v] == (p, q) for v in group)
            and {contacts[("A", v)] for v in "WY"} == {p, q},
            "the removed same-pair group must contain both first supports")
    for color in (p, q):
        require(len(previous["components"](
            group, [edge for edge, label in contacts.items() if label == color])) == 1,
            "the removed group lacks a spanning path of one color")
    auxiliary = ((F(1, 16), F(1)), (F(17, 16), F(2)), (F(49, 16), F(-2, 31)))
    t = F(1, 2**16)
    placed, window = {}, {}
    for i, support in enumerate("JK"):
        x, h = auxiliary[i]
        target_x, target_h = auxiliary[2]
        slope = (target_h - h) / (target_x - x)
        placed[support] = (t*slope, F(-1), t*(h - slope*x) + t**2)
        window[support] = (x, t*h + t**2)
    middle = old | placed
    middle_edges = (("A", "K"), ("J", "K"), ("B", "J"), ("C", "K"), ("D", "J"))
    kept = point_contacts(middle, middle_edges)
    result = previous["four_port_return"](
        rows, middle, {"W": "A", "X": "K", "Y": "A", "Z": "J"},
        {"W": (F(0), F(0)), "X": window["K"], "Y": (F(1), F(0)), "Z": window["J"]},
        78203, first_bits=18)
    full = {v: tuple(map(F, eq)) for v, eq in result["rebuild"].items()}
    require(kept == point_contacts(full, middle_edges), "the base contacts did not stay fixed")
    _, _, evidence = literal_replay(rows, full, old, contacts, retained, anchors)
    shift = max(abs(point - target) for edge, index in contacts.items()
                if set(edge) & old.keys()
                for point, target in zip(side.crossing(full, *edge), anchors[index]))
    require(shift < F(1, 1024), "a boundary contact escaped its small window")
    return {**evidence, "max_boundary_shift": str(shift),
            "removed_first_marks": ["AW", "AY"], "unchanged_middle_marks": sorted(kept)}


def main():
    result = {"pinned_triangle": certify_sharp_triangle(),
              "two_perturbation_layers": multi_layer_control(),
              "unpinned_two_colors": two_colored_blockage(),
              "shared_receiver_marked_shortcut": shared_receiver_marked_shortcut(),
              "cyclic_three_path_returns": cyclic_three_path_controls(),
              "cyclic_doubly_connected_return": cyclic_doubly_connected_control(),
              "repeated_first_returns": repeated_first_controls(),
              "four_path_returns": four_color_controls(),
              "four_auxiliary_geometry": four_auxiliary_scope(),
              "partial_first_return": partial_first_control()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
